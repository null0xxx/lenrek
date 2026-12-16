use crate::fs::{
    BlobSource, LEASE_CREATING_HEADER, SafeDir, lease_file_name, materialize_tree_nosync,
    reap_dead_leased_dirs_in, remove_tree_force_in, write_all_fd,
};
use crate::kernel::{
    AuthorizedLaw, CONFIG_FILE, LawConfig, LenrekError, Metrics, Result, STORE_DIR, Tree,
    compute_energy, matches_prefix, normalize_rel_path,
};
use landlock::{
    ABI, Access, AccessFs, CompatLevel, Compatible, PathBeneath, PathFd, Ruleset, RulesetAttr,
    RulesetCreated, RulesetCreatedAttr, RulesetStatus,
};
use rustix::event::{PollFd, PollFlags, Timespec};
use rustix::fd::{AsFd, AsRawFd, BorrowedFd, OwnedFd};
use rustix::fs::{
    AtFlags, FileType, FlockOperation, Mode, OFlags, ResolveFlags, StatVfsMountFlags, fcntl_getfl,
    fcntl_setfl, flock, fstat, mkdirat, open, openat, openat2, statat, statvfs, unlinkat,
};
use rustix::io::{Errno, FdFlags, fcntl_setfd};
use rustix::mount::{MountFlags, MountPropagationFlags, mount_bind, mount_change, mount_remount};
use rustix::process::{
    Pid, PidfdFlags, Signal, getegid, geteuid, getgid, getppid, getuid, kill_process_group,
    pidfd_open, set_parent_process_death_signal, setsid,
};
use rustix::thread::{UnshareFlags, set_no_new_privs};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static SEQ: AtomicU64 = AtomicU64::new(1);
const MAX_TAIL_BYTES: usize = 4096;
const MAX_STATUS_ERR_BYTES: usize = 2048;
const MAX_STATUS_READ_BYTES: u64 = 4096;
const MAX_PIPE_READS_PER_TURN: usize = 8;
const ALIVE_PROBE_BUF_BYTES: usize = 4096;
const MAX_ALIVE_DRAIN_READS: usize = 256;
pub const CAPTURE_HEAD_BYTES: usize = 16 * 1024;
pub const CAPTURE_TAIL_BYTES: usize = 16 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Profile {
    Probe,
    Actor,
    ActorHost,
}

impl Profile {
    fn as_str(self) -> &'static str {
        match self {
            Self::Probe => "probe",
            Self::Actor => "actor",
            Self::ActorHost => "actor-host",
        }
    }
    fn from_str(s: &str) -> Option<Self> {
        match s {
            "probe" => Some(Self::Probe),
            "actor" => Some(Self::Actor),
            "actor-host" => Some(Self::ActorHost),
            _ => None,
        }
    }
}

const MAX_TEMP_CREATE_ATTEMPTS: usize = 64;

pub struct TempDirGuard {
    pub path: PathBuf,
    parent_fd: OwnedFd,
    name: String,
    lease_name: String,
    lease_fd: OwnedFd,
    root_dev: u64,
    root_ino: u64,
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        if remove_tree_force_in(
            &self.parent_fd,
            &self.name,
            Some((self.root_dev, self.root_ino)),
        )
        .is_ok()
        {
            let _ = unlinkat(&self.parent_fd, &self.lease_name, AtFlags::empty());
        }
        // `self.lease_fd` drops here, atomically releasing the kernel `flock(LOCK_EX)`.
        let _ = &self.lease_fd;
    }
}

fn verify_private_0700_dir_fd(dir: &Path) -> Result<(OwnedFd, PathBuf)> {
    let fd = open(
        dir,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|e| LenrekError::Invalid(format!("unsafe temp dir {}: {e}", dir.display())))?;
    let st = fstat(&fd)
        .map_err(|e| LenrekError::Invalid(format!("unsafe temp dir {}: {e}", dir.display())))?;
    let uid = getuid().as_raw();
    if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory
        || st.st_uid != uid
        || (st.st_mode & 0o077) != 0
    {
        return Err(LenrekError::Invalid(format!(
            "unsafe temp dir {}",
            dir.display()
        )));
    }
    let canon = fs::canonicalize(dir)?;
    let cmeta = fs::symlink_metadata(&canon)?;
    if cmeta.dev() != st.st_dev || cmeta.ino() != st.st_ino {
        return Err(LenrekError::Invalid(format!(
            "unsafe temp dir {}",
            dir.display()
        )));
    }
    Ok((fd, canon))
}

fn open_private_0700_dir(dir: &Path) -> Result<(OwnedFd, PathBuf)> {
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)?;
    verify_private_0700_dir_fd(dir)
}

fn external_base_path() -> PathBuf {
    let uid = getuid().as_raw();
    if let Some(rt) = std::env::var_os("XDG_RUNTIME_DIR").filter(|v| !v.is_empty()) {
        PathBuf::from(rt).join("lenrek")
    } else if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(xdg).join("lenrek")
    } else {
        std::env::temp_dir().join(format!("lenrek-{uid}"))
    }
}

fn validate_external_base_root(root: &Path) -> Result<PathBuf> {
    if !root.is_absolute() {
        return Err(LenrekError::Invalid(
            "external sandbox base must be an absolute path".into(),
        ));
    }
    let mut normalized = PathBuf::new();
    for comp in root.components() {
        match comp {
            Component::RootDir => normalized.push(Path::new("/")),
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(LenrekError::Invalid(
                    "external sandbox base must not contain `..` segments".into(),
                ));
            }
            Component::Normal(seg) => normalized.push(seg),
            Component::Prefix(_) => {
                return Err(LenrekError::Invalid(
                    "external sandbox base must be an absolute path".into(),
                ));
            }
        }
    }
    Ok(normalized)
}

fn resolve_pre_mkdir_path(normalized: &Path) -> Result<PathBuf> {
    let mut probe = normalized.to_path_buf();
    let mut missing: Vec<OsString> = Vec::new();
    loop {
        match fs::canonicalize(&probe) {
            Ok(mut canon) => {
                for seg in missing.into_iter().rev() {
                    canon.push(seg);
                }
                return Ok(canon);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let Some(name) = probe.file_name().map(OsStr::to_os_string) else {
                    return Err(LenrekError::Io(e.to_string()));
                };
                missing.push(name);
                if !probe.pop() {
                    return Err(LenrekError::Io(e.to_string()));
                }
            }
            Err(e) => return Err(LenrekError::Io(e.to_string())),
        }
    }
}

fn external_base_dir_for(ws: &Path, root: &Path) -> Result<(OwnedFd, PathBuf)> {
    let normalized = validate_external_base_root(root)?;
    let canon_ws = fs::canonicalize(ws)?;
    let pre_root = resolve_pre_mkdir_path(&normalized)?;
    if pre_root.starts_with(&canon_ws) || canon_ws.starts_with(&pre_root) {
        return Err(LenrekError::Invalid(
            "external sandbox base overlaps workspace".into(),
        ));
    }
    let (fd, canon_root) = open_private_0700_dir(&normalized)?;
    if canon_root.starts_with(&canon_ws) || canon_ws.starts_with(&canon_root) {
        return Err(LenrekError::Invalid(
            "external sandbox base overlaps workspace".into(),
        ));
    }
    Ok((fd, canon_root))
}

fn external_base_dir(ws: &Path) -> Result<(OwnedFd, PathBuf)> {
    let root = external_base_path();
    external_base_dir_for(ws, &root)
}

/// Reap crashed leased `work-*`/`tmp-*` directories in an already-existing verified external base
/// without creating the base directory or touching `.lenrek/`.
pub fn reap_external_base_if_exists(ws: &Path) {
    let root = external_base_path();
    let Ok(normalized) = validate_external_base_root(&root) else {
        return;
    };
    let Ok((fd, canon_root)) = verify_private_0700_dir_fd(&normalized) else {
        return;
    };
    let Ok(canon_ws) = fs::canonicalize(ws) else {
        return;
    };
    if canon_root.starts_with(&canon_ws) || canon_ws.starts_with(&canon_root) {
        return;
    }
    reap_dead_leased_dirs_in(&fd);
}

fn create_temp_dir_in_with<F>(
    parent_fd: OwnedFd,
    canon_parent: PathBuf,
    prefix: &str,
    mut write_lease: F,
) -> Result<TempDirGuard>
where
    F: FnMut(&OwnedFd, &[u8]) -> Result<()>,
{
    reap_dead_leased_dirs_in(&parent_fd);
    let pid = std::process::id();
    let uid = getuid().as_raw();
    for _ in 0..MAX_TEMP_CREATE_ATTEMPTS {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("{prefix}-{pid}-{n}");
        let lease_name = lease_file_name(&name);

        // 1. Atomically create the sibling lease file OUTSIDE the sandboxed child directory.
        let lease_fd = match openat(
            &parent_fd,
            &lease_name,
            OFlags::RDWR | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_bits_truncate(0o600),
        ) {
            Ok(fd) => fd,
            Err(Errno::EXIST) => continue,
            Err(e) => return Err(LenrekError::Io(format!("create lease `{lease_name}`: {e}"))),
        };
        // 2. Acquire kernel `flock(LOCK_EX | LOCK_NB)` BEFORE creating the directory.
        if flock(&lease_fd, FlockOperation::NonBlockingLockExclusive).is_err() {
            continue;
        }
        // Re-verify our lease entry was not unlinked by a concurrent reaper before we locked it.
        let Ok(lst) = fstat(&lease_fd) else {
            continue;
        };
        let Ok(cur_st) = statat(&parent_fd, &lease_name, AtFlags::SYMLINK_NOFOLLOW) else {
            continue;
        };
        if cur_st.st_dev != lst.st_dev || cur_st.st_ino != lst.st_ino {
            continue;
        }
        // 3. Record `creating` phase BEFORE `mkdirat` (append-only lease, no truncate gap).
        if let Err(e) = write_lease(&lease_fd, LEASE_CREATING_HEADER.as_bytes()) {
            let _ = unlinkat(&parent_fd, &lease_name, AtFlags::empty());
            return Err(e);
        }

        // 4. Create the owned temp directory while holding `LOCK_EX` on the sibling lease.
        match mkdirat(&parent_fd, &name, Mode::from_bits_truncate(0o700)) {
            Ok(()) => {
                let post_mkdir = (|| -> Result<(u64, u64)> {
                    let child_fd = openat2(
                        &parent_fd,
                        &name,
                        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                        Mode::empty(),
                        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
                    )
                    .map_err(|e| LenrekError::Io(format!("open temp dir `{name}`: {e}")))?;
                    let st = fstat(&child_fd)
                        .map_err(|e| LenrekError::Io(format!("fstat temp dir `{name}`: {e}")))?;
                    if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory
                        || st.st_uid != uid
                        || (st.st_mode & 0o077) != 0
                    {
                        return Err(LenrekError::Invalid(format!(
                            "unsafe temp dir {}",
                            canon_parent.join(&name).display()
                        )));
                    }
                    let root_dev = st.st_dev;
                    let root_ino = st.st_ino;
                    drop(child_fd);
                    // 5. Append exact `(name, dev, ino)` identity to the locked lease.
                    let active_line = format!("active {name} {root_dev} {root_ino}\n");
                    write_lease(&lease_fd, active_line.as_bytes())?;
                    Ok((root_dev, root_ino))
                })();
                match post_mkdir {
                    Ok((root_dev, root_ino)) => {
                        return Ok(TempDirGuard {
                            path: canon_parent.join(&name),
                            parent_fd,
                            name,
                            lease_name,
                            lease_fd,
                            root_dev,
                            root_ino,
                        });
                    }
                    Err(e) => {
                        let _ = unlinkat(&parent_fd, &name, AtFlags::REMOVEDIR);
                        let _ = unlinkat(&parent_fd, &lease_name, AtFlags::empty());
                        return Err(e);
                    }
                }
            }
            Err(Errno::EXIST) => {
                let _ = unlinkat(&parent_fd, &lease_name, AtFlags::empty());
                continue;
            }
            Err(e) => {
                let _ = unlinkat(&parent_fd, &lease_name, AtFlags::empty());
                return Err(LenrekError::Io(format!("mkdirat `{name}`: {e}")));
            }
        }
    }
    Err(LenrekError::Io(format!(
        "exhausted `{prefix}-*` temp directory names"
    )))
}

fn create_temp_dir_in(
    parent_fd: OwnedFd,
    canon_parent: PathBuf,
    prefix: &str,
) -> Result<TempDirGuard> {
    create_temp_dir_in_with(parent_fd, canon_parent, prefix, |fd, data| {
        write_all_fd(fd, data)
    })
}

pub fn new_work_shadow(ws: &Path, has_store: bool) -> Result<TempDirGuard> {
    let (parent_fd, canon_parent) = if has_store {
        let ws_dir = SafeDir::open_root(ws)?;
        let store_dir = ws_dir.open_subdir(STORE_DIR)?;
        let tmp_dir = store_dir.ensure_subdir("tmp", 0o700)?;
        let st = fstat(&tmp_dir.fd)
            .map_err(|e| LenrekError::Invalid(format!("unsafe .lenrek/tmp: {e}")))?;
        let uid = getuid().as_raw();
        if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory
            || st.st_uid != uid
            || (st.st_mode & 0o077) != 0
        {
            return Err(LenrekError::Invalid("unsafe .lenrek/tmp".into()));
        }
        let canon = fs::canonicalize(ws.join(STORE_DIR).join("tmp"))?;
        let cmeta = fs::symlink_metadata(&canon)?;
        if cmeta.dev() != st.st_dev || cmeta.ino() != st.st_ino {
            return Err(LenrekError::Invalid("unsafe .lenrek/tmp".into()));
        }
        (tmp_dir.fd, canon)
    } else {
        external_base_dir(ws)?
    };
    create_temp_dir_in(parent_fd, canon_parent, "work")
}

pub fn new_run_tmp(ws: &Path) -> Result<TempDirGuard> {
    let (parent_fd, canon_parent) = external_base_dir(ws)?;
    create_temp_dir_in(parent_fd, canon_parent, "tmp")
}

fn scrubbed_env(law: &LawConfig, include_law_env: bool) -> Vec<(String, String)> {
    const SAFE_VARS: &[&str] = &["PATH", "HOME", "USER", "LOGNAME", "LANG", "TERM", "TZ"];
    std::env::vars()
        .filter(|(k, _)| {
            SAFE_VARS.contains(&k.as_str())
                || k.starts_with("LC_")
                || (include_law_env && law.env_allow.iter().any(|a| a == k))
        })
        .collect()
}

struct OpenedAllowEntry {
    fd: OwnedFd,
    is_dir: bool,
}

struct OpenedAllowlist {
    read: Vec<OpenedAllowEntry>,
    rw: Vec<OpenedAllowEntry>,
}

fn is_blank_allow(s: &str) -> bool {
    s.chars()
        .all(|c| c.is_whitespace() || matches!(c, '\u{001c}'..='\u{001f}'))
}

fn validate_allow_suffix(rest: &str, kind: &str, raw: &str) -> Result<()> {
    if rest.is_empty() {
        return Err(LenrekError::Invalid(format!(
            "invalid {kind} path `{raw}`: empty path suffix"
        )));
    }
    for seg in rest.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(LenrekError::Invalid(format!(
                "invalid {kind} path `{raw}`: must not contain empty, `.`, or `..` segments"
            )));
        }
    }
    Ok(())
}

fn resolve_home_dir(home: Option<&OsStr>, kind: &str, raw: &str) -> Result<PathBuf> {
    let Some(h) = home else {
        return Err(LenrekError::Invalid(format!(
            "cannot resolve {kind} path `{raw}`: HOME is not set"
        )));
    };
    let bytes = h.as_bytes();
    if bytes.is_empty() {
        return Err(LenrekError::Invalid(format!(
            "cannot resolve {kind} path `{raw}`: HOME is empty"
        )));
    }
    if !bytes.starts_with(b"/") {
        return Err(LenrekError::Invalid(format!(
            "cannot resolve {kind} path `{raw}`: HOME must be an absolute path"
        )));
    }
    if bytes.contains(&b'\0') {
        return Err(LenrekError::Invalid(format!(
            "cannot resolve {kind} path `{raw}`: HOME contains NUL byte"
        )));
    }
    let mut normalized = Vec::with_capacity(bytes.len());
    let mut has_segment = false;
    for seg in bytes.split(|&b| b == b'/') {
        if seg.is_empty() {
            continue;
        }
        if seg == b"." || seg == b".." {
            return Err(LenrekError::Invalid(format!(
                "cannot resolve {kind} path `{raw}`: HOME must not contain `.` or `..` segments"
            )));
        }
        has_segment = true;
        normalized.push(b'/');
        normalized.extend_from_slice(seg);
    }
    if !has_segment {
        return Err(LenrekError::Invalid(format!(
            "cannot resolve {kind} path `{raw}`: HOME must not be `/`"
        )));
    }
    Ok(PathBuf::from(OsString::from_vec(normalized)))
}

fn open_allow_entries(
    root_fd: &OwnedFd,
    canon_w_live: &Path,
    w_live_id: (u64, u64),
    entries: &[String],
    kind: &str,
    home: Option<&OsStr>,
) -> Result<Vec<OpenedAllowEntry>> {
    let mut opened = Vec::new();
    for raw in entries {
        if raw.contains('\0') || is_blank_allow(raw) {
            return Err(LenrekError::Invalid(format!(
                "invalid {kind} path `{raw}`: must be non-blank and contain no NUL"
            )));
        }
        let must_be_dir = raw.ends_with('/');
        let expanded = if raw == "~" || raw == "~/" {
            return Err(LenrekError::Invalid(format!(
                "invalid {kind} path `{raw}`: bare `~` or `~/` is forbidden; specify a subpath such as `~/.cargo`"
            )));
        } else if let Some(rest) = raw.strip_prefix("~/") {
            if rest.is_empty() || rest.starts_with('/') {
                return Err(LenrekError::Invalid(format!(
                    "invalid {kind} path `{raw}`: invalid `~/` subpath"
                )));
            }
            let rest = rest.strip_suffix('/').unwrap_or(rest);
            validate_allow_suffix(rest, kind, raw)?;
            let home_path = resolve_home_dir(home, kind, raw)?;
            home_path.join(rest)
        } else if let Some(rest) = raw.strip_prefix('/') {
            let rest = rest.strip_suffix('/').unwrap_or(rest);
            if rest.is_empty() {
                return Err(LenrekError::Invalid(format!(
                    "invalid {kind} path `{raw}`: blanket root `/` is forbidden"
                )));
            }
            validate_allow_suffix(rest, kind, raw)?;
            PathBuf::from("/").join(rest)
        } else {
            return Err(LenrekError::Invalid(format!(
                "invalid {kind} path `{raw}`: relative paths are forbidden; use an explicit absolute path or `~/...`"
            )));
        };

        if expanded == canon_w_live || expanded.starts_with(canon_w_live) {
            return Err(LenrekError::Invalid(format!(
                "invalid {kind} path `{raw}` (resolved `{}`): must lie outside workspace `{}`",
                expanded.display(),
                canon_w_live.display()
            )));
        }

        let rel = expanded.strip_prefix("/").map_err(|_| {
            LenrekError::Invalid(format!(
                "invalid {kind} path `{raw}`: resolved path is not absolute"
            ))
        })?;
        match openat2(
            root_fd,
            rel,
            OFlags::PATH | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
        ) {
            Ok(fd) => {
                let st = fstat(&fd).map_err(|e| {
                    LenrekError::Invalid(format!(
                        "invalid {kind} path `{raw}` (resolved `{}`): fstat failed: {e}",
                        expanded.display()
                    ))
                })?;
                let ft = FileType::from_raw_mode(st.st_mode as _);
                if ft == FileType::Symlink {
                    return Err(LenrekError::Invalid(format!(
                        "invalid {kind} path `{raw}` (resolved `{}`): symlinks are not allowed in {kind}; declare the real target path instead",
                        expanded.display()
                    )));
                }
                if (st.st_dev, st.st_ino) == w_live_id {
                    return Err(LenrekError::Invalid(format!(
                        "invalid {kind} path `{raw}` (resolved `{}`): must not alias workspace `{}`",
                        expanded.display(),
                        canon_w_live.display()
                    )));
                }
                let is_dir = ft == FileType::Directory;
                if must_be_dir && !is_dir {
                    return Err(LenrekError::Invalid(format!(
                        "invalid {kind} path `{raw}` (resolved `{}`): trailing `/` requires a directory",
                        expanded.display()
                    )));
                }
                opened.push(OpenedAllowEntry { fd, is_dir });
            }
            Err(Errno::NOENT) => {
                // Absent path under verified non-symlink prefix: grant zero Landlock access.
            }
            Err(Errno::LOOP) => {
                return Err(LenrekError::Invalid(format!(
                    "invalid {kind} path `{raw}` (resolved `{}`): symlinks are not allowed in {kind}; declare the real target path instead",
                    expanded.display()
                )));
            }
            Err(e) => {
                return Err(LenrekError::Invalid(format!(
                    "invalid {kind} path `{raw}` (resolved `{}`): {e}",
                    expanded.display()
                )));
            }
        }
    }
    Ok(opened)
}

fn open_allowlist_with_home(
    w_live: &Path,
    read_allow: &[String],
    read_kind: &str,
    rw_allow: &[String],
    rw_kind: &str,
    home: Option<&OsStr>,
) -> Result<OpenedAllowlist> {
    let canon_w_live = fs::canonicalize(w_live)?;
    let w_live_fd = open(
        &canon_w_live,
        OFlags::PATH | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|e| LenrekError::Io(format!("open workspace `{}`: {e}", canon_w_live.display())))?;
    let w_live_st = fstat(&w_live_fd).map_err(|e| {
        LenrekError::Io(format!("fstat workspace `{}`: {e}", canon_w_live.display()))
    })?;
    let w_live_id = (w_live_st.st_dev, w_live_st.st_ino);
    let root_fd = open(
        "/",
        OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|e| LenrekError::Io(format!("open `/`: {e}")))?;

    let read = open_allow_entries(
        &root_fd,
        &canon_w_live,
        w_live_id,
        read_allow,
        read_kind,
        home,
    )?;
    let rw = open_allow_entries(&root_fd, &canon_w_live, w_live_id, rw_allow, rw_kind, home)?;
    Ok(OpenedAllowlist { read, rw })
}

fn open_allowlist_labeled(
    w_live: &Path,
    read_allow: &[String],
    read_kind: &str,
    rw_allow: &[String],
    rw_kind: &str,
) -> Result<OpenedAllowlist> {
    let home = std::env::var_os("HOME");
    open_allowlist_with_home(
        w_live,
        read_allow,
        read_kind,
        rw_allow,
        rw_kind,
        home.as_deref(),
    )
}

#[cfg(test)]
fn open_probe_allowlist_with_home(
    w_live: &Path,
    read_allow: &[String],
    rw_allow: &[String],
    home: Option<&OsStr>,
) -> Result<OpenedAllowlist> {
    open_allowlist_with_home(w_live, read_allow, "read_allow", rw_allow, "rw_allow", home)
}

// Strictly for hardcoded OS runtime `sys_ro` / `NET_DNS_RO` paths (which legitimately traverse distro symlinks).
// User `read_allow` / `rw_allow` MUST NEVER be passed here.
fn add_landlock_opt(
    rs: RulesetCreated,
    p: &Path,
    dir_acc: landlock::BitFlags<AccessFs>,
    file_acc: landlock::BitFlags<AccessFs>,
) -> std::io::Result<RulesetCreated> {
    if let Ok(fd) = PathFd::new(p)
        && let Ok(st) = fstat(&fd)
    {
        let acc = if FileType::from_raw_mode(st.st_mode as _) == FileType::Directory {
            dir_acc
        } else {
            file_acc
        };
        return rs
            .add_rule(PathBeneath::new(fd, acc))
            .map_err(std::io::Error::other);
    }
    Ok(rs)
}

const NET_DNS_RO: &[&str] = &[
    "/etc/hosts",
    "/etc/resolv.conf",
    "/etc/host.conf",
    "/etc/gai.conf",
    "/etc/services",
    "/etc/protocols",
    "/run/systemd/resolve",
    "/run/NetworkManager/resolv.conf",
    "/run/resolvconf",
];

fn apply_landlock(
    w_live: &Path,
    run_tmp: &Path,
    read_allow: &[String],
    read_kind: &str,
    rw_allow: &[String],
    rw_kind: &str,
    allow_network_dns: bool,
) -> std::io::Result<()> {
    let abi = ABI::V3;
    let ro_dir = AccessFs::from_read(abi);
    let ro_file = AccessFs::ReadFile | AccessFs::Execute;
    let rw_dir = AccessFs::from_all(abi);
    let rw_file = AccessFs::ReadFile | AccessFs::WriteFile | AccessFs::Truncate | AccessFs::Execute;
    let mut rs = Ruleset::default()
        .set_compatibility(CompatLevel::HardRequirement)
        .handle_access(rw_dir)
        .map_err(std::io::Error::other)?
        .create()
        .map_err(std::io::Error::other)?;

    let sys_ro = [
        "/usr",
        "/lib",
        "/lib64",
        "/bin",
        "/sbin",
        "/etc/ld.so.cache",
        "/etc/ld.so.conf",
        "/etc/ld.so.conf.d",
        "/etc/alternatives",
        "/etc/localtime",
        "/etc/nsswitch.conf",
        "/etc/passwd",
        "/etc/group",
        "/etc/ssl",
        "/etc/ca-certificates",
        "/etc/pki",
        "/proc/self",
        "/dev/zero",
        "/dev/urandom",
        "/dev/fd",
    ];
    for p in sys_ro {
        rs = add_landlock_opt(rs, Path::new(p), ro_dir, ro_file)?;
    }
    if allow_network_dns {
        for p in NET_DNS_RO {
            rs = add_landlock_opt(rs, Path::new(p), ro_dir, ro_file)?;
        }
    }
    let allow = open_allowlist_labeled(w_live, read_allow, read_kind, rw_allow, rw_kind)
        .map_err(|e| std::io::Error::other(e.to_string()))?;
    for entry in allow.read {
        let acc = if entry.is_dir { ro_dir } else { ro_file };
        rs = rs
            .add_rule(PathBeneath::new(entry.fd, acc))
            .map_err(std::io::Error::other)?;
    }
    for entry in allow.rw {
        let acc = if entry.is_dir { rw_dir } else { rw_file };
        rs = rs
            .add_rule(PathBeneath::new(entry.fd, acc))
            .map_err(std::io::Error::other)?;
    }
    for (p, acc) in [
        (
            Path::new("/dev/null"),
            AccessFs::ReadFile | AccessFs::WriteFile,
        ),
        (w_live, rw_dir),
        (run_tmp, rw_dir),
    ] {
        let fd = PathFd::new(p).map_err(std::io::Error::other)?;
        rs = rs
            .add_rule(PathBeneath::new(fd, acc))
            .map_err(std::io::Error::other)?;
    }

    let st = rs.restrict_self().map_err(std::io::Error::other)?;
    if !matches!(st.ruleset, RulesetStatus::FullyEnforced) {
        return Err(std::io::Error::other(format!(
            "Landlock expected FullyEnforced, got {:?}",
            st.ruleset
        )));
    }
    Ok(())
}

struct ExecArgs<'a> {
    prof: Profile,
    w_live: PathBuf,
    w_prime: Option<PathBuf>,
    run_tmp: PathBuf,
    timeout_secs: u64,
    ppid: Option<u32>,
    init_arg: String,
    alive_fd: Option<i32>,
    status_stdin: bool,
    read_allow: Vec<String>,
    rw_allow: Vec<String>,
    ro_bind: Vec<String>,
    ro_live: Vec<String>,
    actor_read_allow: Vec<String>,
    actor_rw_allow: Vec<String>,
    actor_allow_network: bool,
    prog: &'a String,
    argv: &'a [String],
}

fn parse_exec_args(args: &[String]) -> Option<ExecArgs<'_>> {
    let (mut prof, mut w_live, mut w_prime, mut run_tmp, mut timeout_secs, mut ppid) =
        (None, None, None, None, 120u64, None);
    let mut init_arg = "__exec-init".to_string();
    let mut alive_fd = None;
    let (mut status_stdin, mut read_allow, mut rw_allow, mut ro_bind, mut ro_live) =
        (false, Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut actor_read_allow, mut actor_rw_allow, mut actor_allow_network, mut i) =
        (Vec::new(), Vec::new(), false, 0);
    while i < args.len() {
        match args[i].as_str() {
            "--profile" => {
                i += 1;
                prof = Some(Profile::from_str(args.get(i)?)?);
            }
            "--w-live" => {
                i += 1;
                w_live = Some(PathBuf::from(args.get(i)?));
            }
            "--w-prime" => {
                i += 1;
                w_prime = Some(PathBuf::from(args.get(i)?));
            }
            "--run-tmp" => {
                i += 1;
                run_tmp = Some(PathBuf::from(args.get(i)?));
            }
            "--timeout" => {
                i += 1;
                timeout_secs = args.get(i)?.parse().ok()?;
            }
            "--ppid" => {
                i += 1;
                ppid = Some(args.get(i)?.parse().ok()?);
            }
            "--init-arg" => {
                i += 1;
                let v = args.get(i)?;
                validate_exec_arg(v, "init_arg").ok()?;
                init_arg = v.clone();
            }
            "--alive-fd" => {
                i += 1;
                let fd: i32 = args.get(i)?.parse().ok()?;
                if fd < 0 {
                    return None;
                }
                alive_fd = Some(fd);
            }
            "--status-stdin" => {
                status_stdin = true;
            }
            "--read" => {
                i += 1;
                read_allow.push(args.get(i)?.clone());
            }
            "--rw" => {
                i += 1;
                rw_allow.push(args.get(i)?.clone());
            }
            "--ro-bind" => {
                i += 1;
                ro_bind.push(args.get(i)?.clone());
            }
            "--ro-live" => {
                i += 1;
                ro_live.push(args.get(i)?.clone());
            }
            "--actor-read" => {
                i += 1;
                actor_read_allow.push(args.get(i)?.clone());
            }
            "--actor-rw" => {
                i += 1;
                actor_rw_allow.push(args.get(i)?.clone());
            }
            "--actor-net" => {
                actor_allow_network = true;
            }
            "--" => {
                i += 1;
                break;
            }
            _ => break,
        }
        i += 1;
    }
    let prof = prof?;
    if prof != Profile::Probe && (!read_allow.is_empty() || !rw_allow.is_empty()) {
        return None;
    }
    if prof != Profile::Actor
        && (!actor_read_allow.is_empty() || !actor_rw_allow.is_empty() || actor_allow_network)
    {
        return None;
    }
    if prof == Profile::Probe && (!ro_bind.is_empty() || !ro_live.is_empty()) {
        return None;
    }
    let ro_bind = deduplicate_rel_paths(&ro_bind).ok()?;
    let ro_live = validate_ro_live_paths(&ro_live, &ro_bind).ok()?;
    Some(ExecArgs {
        prof,
        w_live: w_live?,
        w_prime,
        run_tmp: run_tmp?,
        timeout_secs,
        ppid,
        init_arg,
        alive_fd,
        status_stdin,
        read_allow,
        rw_allow,
        ro_bind,
        ro_live,
        actor_read_allow,
        actor_rw_allow,
        actor_allow_network,
        prog: args.get(i)?,
        argv: &args[i + 1..],
    })
}

fn write_status_error(status_w: Option<OwnedFd>, msg: &str) {
    let Some(fd) = status_w else {
        return;
    };
    let mut end = msg.len().min(MAX_STATUS_ERR_BYTES);
    while end > 0 && !msg.is_char_boundary(end) {
        end -= 1;
    }
    let mut payload = Vec::with_capacity(1 + end);
    payload.push(b'E');
    payload.extend_from_slice(&msg.as_bytes()[..end]);
    let _ = write_all_fd(&fd, &payload);
    drop(fd);
}

fn statvfs_to_mount_flags(f: StatVfsMountFlags) -> MountFlags {
    let mut m = MountFlags::empty();
    if f.contains(StatVfsMountFlags::RDONLY) {
        m |= MountFlags::RDONLY;
    }
    if f.contains(StatVfsMountFlags::NOSUID) {
        m |= MountFlags::NOSUID;
    }
    if f.contains(StatVfsMountFlags::NODEV) {
        m |= MountFlags::NODEV;
    }
    if f.contains(StatVfsMountFlags::NOEXEC) {
        m |= MountFlags::NOEXEC;
    }
    if f.contains(StatVfsMountFlags::SYNCHRONOUS) {
        m |= MountFlags::SYNCHRONOUS;
    }
    if f.contains(StatVfsMountFlags::MANDLOCK) {
        m |= MountFlags::PERMIT_MANDATORY_FILE_LOCKING;
    }
    if f.contains(StatVfsMountFlags::NOATIME) {
        m |= MountFlags::NOATIME;
    }
    if f.contains(StatVfsMountFlags::NODIRATIME) {
        m |= MountFlags::NODIRATIME;
    }
    if f.contains(StatVfsMountFlags::RELATIME) {
        m |= MountFlags::RELATIME;
    }
    m
}

fn deduplicate_rel_paths(paths: &[String]) -> Result<Vec<String>> {
    let mut sorted = BTreeSet::new();
    for raw in paths {
        sorted.insert(normalize_rel_path(raw)?);
    }
    let mut minimal: Vec<String> = Vec::with_capacity(sorted.len());
    for p in sorted {
        if minimal.iter().any(|anc| matches_prefix(&p, anc)) {
            continue;
        }
        minimal.push(p);
    }
    Ok(minimal)
}

fn collect_ro_bind_paths(law: &LawConfig) -> Result<Vec<String>> {
    let mut raw = Vec::with_capacity(1 + law.protect.len());
    raw.push(CONFIG_FILE.to_string());
    raw.extend(law.protect.iter().cloned());
    deduplicate_rel_paths(&raw)
}

fn validate_ro_live_paths(ro_live: &[String], protected: &[String]) -> Result<Vec<String>> {
    if ro_live.is_empty() {
        return Ok(Vec::new());
    }
    let dedup = deduplicate_rel_paths(ro_live)?;
    for rel in &dedup {
        if matches_prefix(rel, STORE_DIR) || matches_prefix(rel, CONFIG_FILE) {
            return Err(LenrekError::Invalid(format!(
                "invalid ro_bind_from_live `{rel}`: cannot mount `{STORE_DIR}` or `{CONFIG_FILE}`"
            )));
        }
        for prot in protected {
            if matches_prefix(rel, prot) || matches_prefix(prot, rel) {
                return Err(LenrekError::Invalid(format!(
                    "invalid ro_bind_from_live `{rel}`: overlaps protected path `{prot}`"
                )));
            }
        }
    }
    Ok(dedup)
}

fn resolve_mount_base<'a>(
    path: &'a str,
    w_live_fd: &'a OwnedFd,
    mounted: &'a BTreeMap<String, OwnedFd>,
) -> (&'a OwnedFd, &'a str) {
    for (idx, byte) in path.bytes().enumerate().rev() {
        if byte == b'/' {
            let prefix = &path[..idx];
            if let Some(fd) = mounted.get(prefix) {
                return (fd, &path[idx + 1..]);
            }
        }
    }
    (w_live_fd, path)
}

fn map_ro_open_err(e: Errno, kind: &str, full_rel: &str) -> std::io::Error {
    match e {
        Errno::LOOP => std::io::Error::other(format!("symlink refused in {kind} `{full_rel}`")),
        Errno::XDEV => std::io::Error::other(format!("cross-mount refused in {kind} `{full_rel}`")),
        other => std::io::Error::other(format!("open {kind} `{full_rel}`: {other}")),
    }
}

fn mount_bind_verified(
    src_fd: &OwnedFd,
    dst_fd: &OwnedFd,
    base_fd: &OwnedFd,
    sub_rel: &str,
    expected_id: (u64, u64),
    kind: &str,
    full_rel: &str,
) -> std::io::Result<OwnedFd> {
    // Bind the exact verified dentry via `/proc/self/fd`, then re-open the newly stacked
    // mountpoint under `BENEATH | NO_SYMLINKS` and confirm `(st_dev, st_ino)` matches.
    let src_proc = format!("/proc/self/fd/{}", src_fd.as_raw_fd());
    let dst_proc = format!("/proc/self/fd/{}", dst_fd.as_raw_fd());
    mount_bind(&src_proc, &dst_proc).map_err(std::io::Error::from)?;
    let mp_fd = openat2(
        base_fd,
        sub_rel,
        OFlags::PATH | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS,
    )
    .map_err(|e| map_ro_open_err(e, kind, full_rel))?;
    let mp_st = fstat(&mp_fd).map_err(std::io::Error::from)?;
    if (mp_st.st_dev, mp_st.st_ino) != expected_id {
        return Err(std::io::Error::other(format!(
            "mount identity mismatch on {kind} `{full_rel}`"
        )));
    }
    Ok(mp_fd)
}

fn self_bind_verified_entry(
    base_fd: &OwnedFd,
    sub_rel: &str,
    w_live_dev: u64,
    full_rel: &str,
    only_if_dir: bool,
) -> std::io::Result<Option<OwnedFd>> {
    let fd = match openat2(
        base_fd,
        sub_rel,
        OFlags::PATH | OFlags::CLOEXEC,
        Mode::empty(),
        ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
    ) {
        Ok(fd) => fd,
        Err(Errno::NOENT | Errno::NOTDIR) => return Ok(None),
        Err(e) => return Err(map_ro_open_err(e, "protected ro-bind", full_rel)),
    };
    let st = fstat(&fd).map_err(std::io::Error::from)?;
    let ft = FileType::from_raw_mode(st.st_mode as _);
    if ft == FileType::Symlink {
        return Err(std::io::Error::other(format!(
            "symlink refused in protected ro-bind `{full_rel}`"
        )));
    }
    if st.st_dev != w_live_dev {
        return Err(std::io::Error::other(format!(
            "cross-device protected ro-bind `{full_rel}`"
        )));
    }
    if only_if_dir && ft != FileType::Directory {
        return Ok(None);
    }

    let mp_fd = mount_bind_verified(
        &fd,
        &fd,
        base_fd,
        sub_rel,
        (st.st_dev, st.st_ino),
        "protected ro-bind",
        full_rel,
    )?;
    Ok(Some(mp_fd))
}

fn remount_fd_readonly(mp_fd: &OwnedFd) -> std::io::Result<()> {
    let mp_proc = format!("/proc/self/fd/{}", mp_fd.as_raw_fd());
    let vfs = statvfs(&mp_proc).map_err(std::io::Error::from)?;
    let inherited = statvfs_to_mount_flags(vfs.f_flag);
    mount_remount(
        &mp_proc,
        inherited | MountFlags::BIND | MountFlags::RDONLY,
        "",
    )
    .map_err(std::io::Error::from)
}

fn open_dir_path_stat(dir: &Path) -> std::io::Result<(OwnedFd, rustix::fs::Stat)> {
    let fd = open(
        dir,
        OFlags::PATH | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(std::io::Error::from)?;
    let st = fstat(&fd).map_err(std::io::Error::from)?;
    Ok((fd, st))
}

fn apply_ro_bind_mounts(
    w_live: &Path,
    raw_paths: &[String],
) -> std::io::Result<BTreeMap<String, OwnedFd>> {
    let rels = deduplicate_rel_paths(raw_paths)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidInput, e.to_string()))?;
    if rels.is_empty() {
        return Ok(BTreeMap::new());
    }
    let (w_live_fd, w_live_st) = open_dir_path_stat(w_live)?;

    // Collect existing unprotected intermediate ancestors shallowest-first so setting
    // `d_mountpoint` on every ancestor blocks `mv`/`rmdir` rename-bypass attacks while keeping
    // unprotected siblings writable and stacking child mounts cleanly on top of parent mounts.
    let rel_set: BTreeSet<&str> = rels.iter().map(String::as_str).collect();
    let mut ancestors: BTreeSet<(usize, &str)> = BTreeSet::new();
    for rel in &rels {
        for (idx, byte) in rel.bytes().enumerate() {
            if byte == b'/' {
                let anc = &rel[..idx];
                if !rel_set.contains(anc) {
                    let depth = anc.bytes().filter(|&b| b == b'/').count();
                    ancestors.insert((depth, anc));
                }
            }
        }
    }

    let mut mounted_ancestors: BTreeMap<String, OwnedFd> = BTreeMap::new();
    for (_, anc) in ancestors {
        let (base_fd, sub_rel) = resolve_mount_base(anc, &w_live_fd, &mounted_ancestors);
        if let Some(mp_fd) =
            self_bind_verified_entry(base_fd, sub_rel, w_live_st.st_dev, anc, true)?
        {
            mounted_ancestors.insert(anc.to_string(), mp_fd);
        }
    }

    for rel in &rels {
        let (base_fd, sub_rel) = resolve_mount_base(rel, &w_live_fd, &mounted_ancestors);
        let Some(mp_fd) = self_bind_verified_entry(base_fd, sub_rel, w_live_st.st_dev, rel, false)?
        else {
            continue;
        };
        remount_fd_readonly(&mp_fd)?;
    }
    Ok(mounted_ancestors)
}

struct PreparedRoLive {
    rel: String,
    src_fd: OwnedFd,
    src_st: rustix::fs::Stat,
    is_dir: bool,
}

fn matches_entry_type(ft: FileType, is_dir: bool) -> bool {
    if is_dir {
        ft == FileType::Directory
    } else {
        ft == FileType::RegularFile
    }
}

fn ensure_w_prime_parent_dir(
    w_prime_fd: &OwnedFd,
    w_prime_dev: u64,
    parent_rel: &str,
    rel: &str,
) -> std::io::Result<Option<OwnedFd>> {
    if parent_rel.is_empty() {
        return Ok(None);
    }
    let mut cur_owner: Option<OwnedFd> = None;
    for seg in parent_rel.split('/') {
        let parent = cur_owner.as_ref().unwrap_or(w_prime_fd);
        let open_seg = || {
            openat2(
                parent,
                seg,
                OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
            )
        };
        let next = match open_seg() {
            Ok(fd) => fd,
            Err(Errno::NOENT) => {
                match mkdirat(parent, seg, Mode::from_bits_truncate(0o700)) {
                    Ok(()) | Err(Errno::EXIST) => {}
                    Err(e) => {
                        return Err(std::io::Error::other(format!(
                            "create parent dir `{seg}` for ro_bind_from_live `{rel}`: {e}"
                        )));
                    }
                }
                open_seg().map_err(|e| map_ro_open_err(e, "w_prime ro_bind_from_live", rel))?
            }
            Err(e) => return Err(map_ro_open_err(e, "w_prime ro_bind_from_live", rel)),
        };
        let st = fstat(&next).map_err(std::io::Error::from)?;
        if FileType::from_raw_mode(st.st_mode as _) != FileType::Directory {
            return Err(std::io::Error::other(format!(
                "non-directory parent `{seg}` in w_prime for ro_bind_from_live `{rel}`"
            )));
        }
        if st.st_dev != w_prime_dev {
            return Err(std::io::Error::other(format!(
                "cross-device parent `{seg}` in w_prime for ro_bind_from_live `{rel}`"
            )));
        }
        cur_owner = Some(next);
    }
    Ok(cur_owner)
}

fn ensure_w_prime_leaf_stub(
    parent_fd: &OwnedFd,
    w_prime_dev: u64,
    leaf: &str,
    rel: &str,
    is_dir: bool,
) -> std::io::Result<()> {
    match statat(parent_fd, leaf, AtFlags::SYMLINK_NOFOLLOW) {
        Ok(leaf_st) => {
            let ft = FileType::from_raw_mode(leaf_st.st_mode as _);
            if ft == FileType::Symlink {
                return Err(std::io::Error::other(format!(
                    "symlink refused in w_prime ro_bind_from_live `{rel}`"
                )));
            }
            if leaf_st.st_dev != w_prime_dev {
                return Err(std::io::Error::other(format!(
                    "cross-device w_prime ro_bind_from_live `{rel}`"
                )));
            }
            if !matches_entry_type(ft, is_dir) {
                return Err(std::io::Error::other(format!(
                    "type mismatch in w_prime for ro_bind_from_live `{rel}`"
                )));
            }
        }
        Err(Errno::NOENT) => {
            if is_dir {
                mkdirat(parent_fd, leaf, Mode::from_bits_truncate(0o700)).map_err(|e| {
                    std::io::Error::other(format!(
                        "create dir stub for ro_bind_from_live `{rel}`: {e}"
                    ))
                })?;
            } else {
                let stub = openat(
                    parent_fd,
                    leaf,
                    OFlags::WRONLY
                        | OFlags::CREATE
                        | OFlags::EXCL
                        | OFlags::NOFOLLOW
                        | OFlags::CLOEXEC,
                    Mode::from_bits_truncate(0o600),
                )
                .map_err(|e| {
                    std::io::Error::other(format!(
                        "create file stub for ro_bind_from_live `{rel}`: {e}"
                    ))
                })?;
                drop(stub);
            }
            let verify_fd = openat2(
                parent_fd,
                leaf,
                OFlags::PATH | OFlags::CLOEXEC,
                Mode::empty(),
                ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
            )
            .map_err(|e| map_ro_open_err(e, "w_prime ro_bind_from_live", rel))?;
            let vst = fstat(&verify_fd).map_err(std::io::Error::from)?;
            let vft = FileType::from_raw_mode(vst.st_mode as _);
            if vst.st_dev != w_prime_dev || !matches_entry_type(vft, is_dir) {
                return Err(std::io::Error::other(format!(
                    "invalid stub in w_prime for ro_bind_from_live `{rel}`"
                )));
            }
        }
        Err(e) => {
            return Err(std::io::Error::other(format!(
                "stat w_prime ro_bind_from_live `{rel}`: {e}"
            )));
        }
    }
    Ok(())
}

fn ensure_w_prime_stub(
    w_prime_fd: &OwnedFd,
    w_prime_dev: u64,
    rel: &str,
    is_dir: bool,
) -> std::io::Result<()> {
    let (parent_owner, leaf) = match rel.rsplit_once('/') {
        Some((parent_rel, leaf)) => (
            ensure_w_prime_parent_dir(w_prime_fd, w_prime_dev, parent_rel, rel)?,
            leaf,
        ),
        None => (None, rel),
    };
    let parent_fd = parent_owner.as_ref().unwrap_or(w_prime_fd);
    ensure_w_prime_leaf_stub(parent_fd, w_prime_dev, leaf, rel, is_dir)
}

fn prepare_ro_live_entries(
    w_live: &Path,
    w_prime: &Path,
    ro_live: &[String],
) -> std::io::Result<Vec<PreparedRoLive>> {
    if ro_live.is_empty() {
        return Ok(Vec::new());
    }
    let (live_root_fd, live_st) = open_dir_path_stat(w_live)?;

    let mut prepared = Vec::new();
    for rel in ro_live {
        let src_fd = match openat2(
            &live_root_fd,
            rel.as_str(),
            OFlags::PATH | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
        ) {
            Ok(fd) => fd,
            Err(Errno::NOENT | Errno::NOTDIR) => continue,
            Err(e) => return Err(map_ro_open_err(e, "ro_bind_from_live", rel)),
        };
        let src_st = fstat(&src_fd).map_err(std::io::Error::from)?;
        if src_st.st_dev != live_st.st_dev {
            return Err(std::io::Error::other(format!(
                "cross-device ro_bind_from_live `{rel}`"
            )));
        }
        let is_dir = match FileType::from_raw_mode(src_st.st_mode as _) {
            FileType::Directory => true,
            FileType::RegularFile => false,
            FileType::Symlink => {
                return Err(std::io::Error::other(format!(
                    "symlink refused in ro_bind_from_live `{rel}`"
                )));
            }
            _ => {
                return Err(std::io::Error::other(format!(
                    "unsupported file type in ro_bind_from_live `{rel}`"
                )));
            }
        };
        prepared.push(PreparedRoLive {
            rel: rel.clone(),
            src_fd,
            src_st,
            is_dir,
        });
    }
    drop(live_root_fd);

    if !prepared.is_empty() {
        let (w_prime_fd, w_prime_st) = open_dir_path_stat(w_prime)?;
        for entry in &prepared {
            ensure_w_prime_stub(&w_prime_fd, w_prime_st.st_dev, &entry.rel, entry.is_dir)?;
        }
    }
    Ok(prepared)
}

fn apply_ro_live_mounts(
    w_live: &Path,
    prepared: Vec<PreparedRoLive>,
    mounted_ancestors: &BTreeMap<String, OwnedFd>,
) -> std::io::Result<()> {
    if prepared.is_empty() {
        return Ok(());
    }
    let (eclipsed_w_live_fd, eclipsed_st) = open_dir_path_stat(w_live)?;

    for entry in prepared {
        let (base_fd, sub_rel) =
            resolve_mount_base(&entry.rel, &eclipsed_w_live_fd, mounted_ancestors);
        let dst_fd = openat2(
            base_fd,
            sub_rel,
            OFlags::PATH | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_SYMLINKS | ResolveFlags::NO_XDEV,
        )
        .map_err(|e| map_ro_open_err(e, "eclipsed ro_bind_from_live", &entry.rel))?;
        let dst_st = fstat(&dst_fd).map_err(std::io::Error::from)?;
        let dst_ft = FileType::from_raw_mode(dst_st.st_mode as _);
        if dst_ft == FileType::Symlink
            || dst_st.st_dev != eclipsed_st.st_dev
            || !matches_entry_type(dst_ft, entry.is_dir)
        {
            return Err(std::io::Error::other(format!(
                "invalid eclipsed mountpoint for ro_bind_from_live `{}`",
                entry.rel
            )));
        }

        let mp_fd = mount_bind_verified(
            &entry.src_fd,
            &dst_fd,
            base_fd,
            sub_rel,
            (entry.src_st.st_dev, entry.src_st.st_ino),
            "ro_bind_from_live",
            &entry.rel,
        )?;
        remount_fd_readonly(&mp_fd)?;
    }
    Ok(())
}

fn check_fd_alive(fd: impl AsFd, label: &str, nonblock_read: bool) -> std::io::Result<()> {
    let mut pfd = [PollFd::new(&fd, PollFlags::IN)];
    let n = loop {
        match rustix::event::poll(
            &mut pfd,
            Some(&Timespec {
                tv_sec: 0,
                tv_nsec: 0,
            }),
        ) {
            Ok(n) => break n,
            Err(Errno::INTR) => continue,
            Err(e) => return Err(std::io::Error::from(e)),
        }
    };
    if n > 0 {
        let rev = pfd[0].revents();
        if rev.intersects(PollFlags::HUP | PollFlags::ERR | PollFlags::NVAL) {
            return Err(std::io::Error::other(format!(
                "parent exited before exec-init ({label})"
            )));
        }
    }
    // Directly probe `read()` on `O_NONBLOCK` FDs (such as reopened `/proc/self/fd/{alive_fd}`)
    // because Linux `fifo_open` sets `f_version = pipe->w_counter` when `!pipe->writers`,
    // suppressing `POLLHUP` in `poll(..., 0)` even when the write-end already closed.
    if nonblock_read || (n > 0 && pfd[0].revents().contains(PollFlags::IN)) {
        let mut buf = [0u8; ALIVE_PROBE_BUF_BYTES];
        let mut reads = 0usize;
        loop {
            let chunk = if nonblock_read {
                &mut buf[..]
            } else {
                &mut buf[..1]
            };
            match rustix::io::read(&fd, chunk) {
                Ok(0) => {
                    return Err(std::io::Error::other(format!(
                        "parent exited before exec-init ({label} eof)"
                    )));
                }
                Ok(_) => {
                    if !nonblock_read {
                        break;
                    }
                    reads += 1;
                    if reads >= MAX_ALIVE_DRAIN_READS {
                        return Err(std::io::Error::other(format!(
                            "unexpected data flood on {label}"
                        )));
                    }
                }
                Err(Errno::INTR) => continue,
                Err(Errno::AGAIN) => break,
                Err(e) => return Err(std::io::Error::from(e)),
            }
        }
    }
    Ok(())
}

fn duration_to_timespec(d: Duration) -> Timespec {
    Timespec::try_from(d).unwrap_or(Timespec {
        tv_sec: i64::MAX,
        tv_nsec: 0,
    })
}

struct SpawnedPid1 {
    child: std::process::Child,
    sock_parent: Option<UnixStream>,
    _alive_w: Option<std::io::PipeWriter>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InitRelayStatus {
    Finished,
    TimedOut,
}

fn relay_init_status(
    sock_parent: &UnixStream,
    status_w: &OwnedFd,
    pid1: &mut std::process::Child,
    deadline: Option<Instant>,
) -> InitRelayStatus {
    let mut buf = Vec::with_capacity(64);
    let mut timed_out = false;
    loop {
        let ts = if let Some(d) = deadline {
            let now = Instant::now();
            if now >= d {
                let _ = pid1.kill();
                let _ = pid1.wait();
                timed_out = true;
                break;
            }
            Some(duration_to_timespec(d.saturating_duration_since(now)))
        } else {
            None
        };
        let mut pfd = [PollFd::new(sock_parent, PollFlags::IN)];
        match rustix::event::poll(&mut pfd, ts.as_ref()) {
            Ok(_) => {}
            Err(Errno::INTR) => continue,
            Err(_) => break,
        }
        let mut tmp = [0u8; 512];
        let mut eof = false;
        loop {
            match rustix::io::read(sock_parent, &mut tmp) {
                Ok(0) => {
                    eof = true;
                    break;
                }
                Ok(n) => {
                    let cap = (1 + MAX_STATUS_ERR_BYTES).saturating_sub(buf.len());
                    if cap > 0 {
                        buf.extend_from_slice(&tmp[..n.min(cap)]);
                    }
                }
                Err(Errno::INTR) => continue,
                Err(Errno::AGAIN) => break,
                Err(_) => {
                    eof = true;
                    break;
                }
            }
        }
        if eof {
            break;
        }
    }
    if !buf.is_empty() {
        let _ = write_all_fd(status_w, &buf);
    }
    if timed_out {
        InitRelayStatus::TimedOut
    } else {
        InitRelayStatus::Finished
    }
}

fn write_self_id_maps(uid: u32, gid: u32) -> std::io::Result<()> {
    fs::write("/proc/self/setgroups", "deny")?;
    fs::write("/proc/self/uid_map", format!("{uid} {uid} 1\n"))?;
    fs::write("/proc/self/gid_map", format!("{gid} {gid} 1\n"))?;
    Ok(())
}

fn arm_pdeathsig_and_check_ppid(expected_ppid: Option<u32>) -> std::io::Result<()> {
    set_parent_process_death_signal(Some(Signal::KILL))?;
    if let Some(expected) = expected_ppid
        && getppid().map(|p| p.as_raw_nonzero().get() as u32) != Some(expected)
    {
        return Err(std::io::Error::other("parent exited before sandbox setup"));
    }
    Ok(())
}

fn drop_root_mountns_cap_if_needed(expected_ppid: Option<u32>) -> std::io::Result<()> {
    if getuid().is_root() || geteuid().is_root() {
        // The child mountns was created while `euid == 0`, so the process retains `CAP_SYS_ADMIN`
        // over it across `execve`. Enter a nested userns without `CLONE_NEWNS` before NNP/Landlock
        // so `umount2`/`MS_REMOUNT` fail with `EPERM` even as `uid == 0`.
        let euid = geteuid().as_raw();
        let egid = getegid().as_raw();
        #[allow(deprecated)]
        rustix::thread::unshare(UnshareFlags::NEWUSER)?;
        write_self_id_maps(euid, egid)?;
        arm_pdeathsig_and_check_ppid(expected_ppid)?;
    }
    Ok(())
}

pub fn exec_child(args: &[String]) -> i32 {
    let Some(ea) = parse_exec_args(args) else {
        eprintln!("__exec: missing or invalid arguments");
        return 2;
    };
    let Some(w_prime) = ea.w_prime else {
        eprintln!("__exec: missing --w-prime");
        return 2;
    };
    let mut status_w = if ea.status_stdin {
        match rustix::io::fcntl_dupfd_cloexec(std::io::stdin(), 3) {
            Ok(fd) => Some(fd),
            Err(e) => {
                eprintln!("sandbox __exec error: dup status pipe: {e}");
                return 2;
            }
        }
    } else {
        None
    };

    let setup_and_spawn = |status_w: &mut Option<OwnedFd>| -> std::io::Result<SpawnedPid1> {
        arm_pdeathsig_and_check_ppid(ea.ppid)?;
        let w_live = fs::canonicalize(&ea.w_live)?;
        let w_prime = fs::canonicalize(&w_prime)?;
        let run_tmp = fs::canonicalize(&ea.run_tmp)?;
        // Drop live W dentry ref before bind-mount!
        std::env::set_current_dir("/")?;
        let (uid, gid) = (getuid().as_raw(), getgid().as_raw());
        let mut flags = UnshareFlags::NEWUSER | UnshareFlags::NEWNS;
        if ea.prof != Profile::ActorHost {
            flags |= UnshareFlags::NEWPID | UnshareFlags::NEWIPC;
            if !(ea.prof == Profile::Actor && ea.actor_allow_network) {
                flags |= UnshareFlags::NEWNET;
            }
        }
        #[allow(deprecated)]
        rustix::thread::unshare(flags)?;
        write_self_id_maps(uid, gid)?;
        mount_change(
            "/",
            MountPropagationFlags::REC | MountPropagationFlags::PRIVATE,
        )?;
        let prepared_ro_live = if ea.prof != Profile::Probe && !ea.ro_live.is_empty() {
            prepare_ro_live_entries(&w_live, &w_prime, &ea.ro_live)?
        } else {
            Vec::new()
        };
        mount_bind(&w_prime, &w_live)?;
        let mounted_ancestors = if ea.prof != Profile::Probe && !ea.ro_bind.is_empty() {
            apply_ro_bind_mounts(&w_live, &ea.ro_bind)?
        } else {
            BTreeMap::new()
        };
        if !prepared_ro_live.is_empty() {
            apply_ro_live_mounts(&w_live, prepared_ro_live, &mounted_ancestors)?;
        }
        drop(mounted_ancestors);
        std::env::set_current_dir(&w_live)?;

        if ea.prof == Profile::ActorHost {
            setsid()?;
            drop_root_mountns_cap_if_needed(ea.ppid)?;
            set_no_new_privs(true)?;
            let mut cmd = Command::new(ea.prog);
            cmd.args(ea.argv)
                .current_dir(&w_live)
                .env("TMPDIR", &run_tmp)
                .env("PWD", &w_live);
            if let Some(sw) = status_w.take() {
                write_all_fd(&sw, b"R").map_err(|e| std::io::Error::other(e.to_string()))?;
                drop(sw);
                cmd.stdin(Stdio::null());
            }
            let err = cmd.exec();
            return Err(err);
        }

        // Spawn PID 1 inside the newly unshared PID namespace via /proc/self/exe (survives w_live eclipse).
        let mut cmd = Command::new("/proc/self/exe");
        cmd.arg(&ea.init_arg)
            .arg("--profile")
            .arg(ea.prof.as_str())
            .arg("--w-live")
            .arg(&w_live)
            .arg("--run-tmp")
            .arg(&run_tmp);
        for rp in &ea.read_allow {
            cmd.arg("--read").arg(rp);
        }
        for rw in &ea.rw_allow {
            cmd.arg("--rw").arg(rw);
        }
        if ea.prof == Profile::Actor {
            for arp in &ea.actor_read_allow {
                cmd.arg("--actor-read").arg(arp);
            }
            for arw in &ea.actor_rw_allow {
                cmd.arg("--actor-rw").arg(arw);
            }
            if ea.actor_allow_network {
                cmd.arg("--actor-net");
            }
        }

        let (sock_parent, alive_r_guard, alive_w) = if status_w.is_some() {
            // Multiplex status and parent-alive over fd 0 (UnixStream::pair) so zero extra pipe FDs
            // remain open across `exec_init -> cmd.exec()` under `#![forbid(unsafe_code)]`.
            let (sp, sc) = UnixStream::pair()?;
            set_nonblock(&sp)?;
            cmd.arg("--status-stdin")
                .stdin(Stdio::from(OwnedFd::from(sc)));
            (Some(sp), None, None)
        } else {
            let (alive_r, alive_w) = std::io::pipe()?;
            fcntl_setfd(&alive_r, FdFlags::empty()).map_err(std::io::Error::from)?;
            cmd.arg("--alive-fd").arg(alive_r.as_raw_fd().to_string());
            (None, Some(alive_r), Some(alive_w))
        };
        cmd.arg("--").arg(ea.prog).args(ea.argv);
        let pid1 = cmd.spawn()?;
        drop(alive_r_guard);
        drop(cmd);
        Ok(SpawnedPid1 {
            child: pid1,
            sock_parent,
            _alive_w: alive_w,
        })
    };

    let mut spawned = match setup_and_spawn(&mut status_w) {
        Ok(s) => s,
        Err(e) => {
            let msg = e.to_string();
            write_status_error(status_w.take(), &msg);
            eprintln!("sandbox __exec error: {msg}");
            return 2;
        }
    };

    let deadline = Instant::now().checked_add(Duration::from_secs(ea.timeout_secs.max(1)));
    if let (Some(sw), Some(sp)) = (status_w.take(), spawned.sock_parent.as_ref()) {
        let relay = relay_init_status(sp, &sw, &mut spawned.child, deadline);
        drop(sw);
        if relay == InitRelayStatus::TimedOut {
            return 124;
        }
    }

    let remaining = deadline.map(|d| d.saturating_duration_since(Instant::now()));
    match wait_with_timeout(&mut spawned.child, remaining) {
        Ok((_, true)) => 124,
        Ok((st, false)) => st.code().unwrap_or(1),
        Err(e) => {
            eprintln!("sandbox __exec error: {e}");
            2
        }
    }
}

pub fn exec_init(args: &[String]) -> i32 {
    let Some(ea) = parse_exec_args(args) else {
        eprintln!("__exec-init: missing or invalid arguments");
        return 2;
    };
    let mut status_w = if ea.status_stdin {
        match rustix::io::fcntl_dupfd_cloexec(std::io::stdin(), 3) {
            Ok(fd) => Some(fd),
            Err(e) => {
                eprintln!("sandbox __exec-init error: dup status pipe: {e}");
                return 2;
            }
        }
    } else {
        None
    };

    let setup = |status_ref: Option<&OwnedFd>| -> std::io::Result<()> {
        arm_pdeathsig_and_check_ppid(None)?;
        let alive_owned = if let Some(raw_fd) = ea.alive_fd {
            // `#![forbid(unsafe_code)]` forbids `FromRawFd::from_raw_fd`; inspect via `/proc/self/fd`.
            let proc_fd = format!("/proc/self/fd/{raw_fd}");
            let fd = open(
                proc_fd.as_str(),
                OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(|e| {
                std::io::Error::other(format!("parent exited or invalid --alive-fd {raw_fd}: {e}"))
            })?;
            check_fd_alive(&fd, "alive-fd", true)?;
            Some(fd)
        } else {
            None
        };
        if let Some(sw) = status_ref {
            check_fd_alive(sw, "status-stdin", false)?;
        }
        // New session/pgid inside the PID namespace detaches inherited host PGID so kill(0) cannot signal host processes.
        setsid()?;
        if ea.prof != Profile::ActorHost {
            drop_root_mountns_cap_if_needed(None)?;
            if let Some(ref fd) = alive_owned {
                check_fd_alive(fd, "alive-fd", true)?;
            }
            if let Some(sw) = status_ref {
                check_fd_alive(sw, "status-stdin", false)?;
            }
        }
        drop(alive_owned);
        set_no_new_privs(true)?;
        if ea.prof != Profile::ActorHost {
            let (ro, read_kind, rw, rw_kind, allow_network_dns) = match ea.prof {
                Profile::Probe => (
                    ea.read_allow.as_slice(),
                    "read_allow",
                    ea.rw_allow.as_slice(),
                    "rw_allow",
                    false,
                ),
                Profile::Actor => (
                    ea.actor_read_allow.as_slice(),
                    "actor_read_allow",
                    ea.actor_rw_allow.as_slice(),
                    "actor_rw_allow",
                    ea.actor_allow_network,
                ),
                Profile::ActorHost => (&[][..], "read_allow", &[][..], "rw_allow", false),
            };
            apply_landlock(
                &ea.w_live,
                &ea.run_tmp,
                ro,
                read_kind,
                rw,
                rw_kind,
                allow_network_dns,
            )?;
        }
        Ok(())
    };
    if let Err(e) = setup(status_w.as_ref()) {
        let msg = e.to_string();
        write_status_error(status_w.take(), &msg);
        eprintln!("sandbox __exec-init error: {msg}");
        return 2;
    }

    // Signal readiness ONLY after Landlock is fully enforced, then close status pipe before exec().
    if let Some(sw) = status_w.take() {
        if let Err(e) = write_all_fd(&sw, b"R") {
            drop(sw);
            eprintln!("sandbox __exec-init error: write ready marker: {e}");
            return 2;
        }
        drop(sw);
    }

    let mut cmd = Command::new(ea.prog);
    cmd.args(ea.argv)
        .current_dir(&ea.w_live)
        .env("TMPDIR", &ea.run_tmp)
        .env("PWD", &ea.w_live);
    if ea.status_stdin || ea.prof == Profile::Probe {
        cmd.stdin(Stdio::null());
    }
    let err = cmd.exec();
    eprintln!("sandbox __exec-init exec `{}` error: {err}", ea.prog);
    127
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SandboxExecConfig {
    pub exec_arg: String,
    pub init_arg: String,
    pub ro_bind_protected: bool,
    pub actor_read_allow: Vec<PathBuf>,
    /// Allow host network namespace on `Profile::Actor` (omits ONLY `CLONE_NEWNET`;
    /// retains `NEWPID`, `NEWIPC`, Landlock ABI V3 `FullyEnforced`, and adds OS DNS runtime paths RO).
    /// Forbidden (`Err(LenrekError::Invalid)`) on `Profile::Probe` and `Profile::ActorHost`.
    pub actor_allow_network: bool,
    /// Host RW allowlist strictly for `Profile::Actor` (validated with `open_allow_entries`,
    /// labeled `"actor_rw_allow"`, outside `w_live`, no symlinks, no bare `~` or `/`).
    /// Forbidden on `Profile::Probe` and `Profile::ActorHost`.
    pub actor_rw_allow: Vec<PathBuf>,
    /// Workspace-relative paths (e.g. `.git`, `.venv`, `node_modules`) to bind-mount READ-ONLY
    /// from live `w_live` onto `w_prime` inside `CLONE_NEWNS` (never mutating live `w_live`).
    /// Permitted on `Profile::Actor` and `Profile::ActorHost`; forbidden on `Profile::Probe`.
    pub ro_bind_from_live: Vec<String>,
}

impl Default for SandboxExecConfig {
    fn default() -> Self {
        Self {
            exec_arg: "__exec".to_string(),
            init_arg: "__exec-init".to_string(),
            ro_bind_protected: false,
            actor_read_allow: Vec::new(),
            actor_allow_network: false,
            actor_rw_allow: Vec::new(),
            ro_bind_from_live: Vec::new(),
        }
    }
}

fn validate_exec_arg(arg: &str, label: &str) -> Result<()> {
    if arg.is_empty() || arg == "--" || arg.contains('\0') {
        return Err(LenrekError::Invalid(format!(
            "invalid {label} `{arg}`: must be non-empty, not `--`, and NUL-free"
        )));
    }
    Ok(())
}

fn allow_paths_to_strings(paths: &[PathBuf], label: &str) -> Result<Vec<String>> {
    paths
        .iter()
        .map(|p| {
            p.to_str()
                .map(ToOwned::to_owned)
                .ok_or_else(|| LenrekError::Invalid(format!("non-UTF-8 path in {label}")))
        })
        .collect()
}

struct ValidatedSpecArgs {
    ro_bind: Vec<String>,
    ro_live: Vec<String>,
    actor_read_allow: Vec<String>,
    actor_rw_allow: Vec<String>,
}

fn validate_confined_spec(spec: &ConfinedSpec<'_>) -> Result<ValidatedSpecArgs> {
    validate_exec_arg(&spec.exec_cfg.exec_arg, "exec_arg")?;
    validate_exec_arg(&spec.exec_cfg.init_arg, "init_arg")?;
    if spec.profile == Profile::Probe {
        if spec.exec_cfg.ro_bind_protected
            || !spec.exec_cfg.actor_read_allow.is_empty()
            || spec.exec_cfg.actor_allow_network
            || !spec.exec_cfg.actor_rw_allow.is_empty()
            || !spec.exec_cfg.ro_bind_from_live.is_empty()
        {
            return Err(LenrekError::Invalid(
                "actor-only SandboxExecConfig fields are forbidden on Profile::Probe".into(),
            ));
        }
        return Ok(ValidatedSpecArgs {
            ro_bind: Vec::new(),
            ro_live: Vec::new(),
            actor_read_allow: Vec::new(),
            actor_rw_allow: Vec::new(),
        });
    }
    if spec.profile == Profile::ActorHost
        && (!spec.exec_cfg.actor_read_allow.is_empty()
            || !spec.exec_cfg.actor_rw_allow.is_empty()
            || spec.exec_cfg.actor_allow_network)
    {
        return Err(LenrekError::Invalid(
            "actor_read_allow, actor_rw_allow, and actor_allow_network are forbidden on Profile::ActorHost"
                .into(),
        ));
    }

    let ro_bind = if spec.exec_cfg.ro_bind_protected {
        collect_ro_bind_paths(spec.law)?
    } else {
        Vec::new()
    };
    let ro_live = validate_ro_live_paths(&spec.exec_cfg.ro_bind_from_live, &ro_bind)?;
    let (actor_read_allow, actor_rw_allow) = if spec.profile == Profile::Actor {
        (
            allow_paths_to_strings(&spec.exec_cfg.actor_read_allow, "actor_read_allow")?,
            allow_paths_to_strings(&spec.exec_cfg.actor_rw_allow, "actor_rw_allow")?,
        )
    } else {
        (Vec::new(), Vec::new())
    };
    Ok(ValidatedSpecArgs {
        ro_bind,
        ro_live,
        actor_read_allow,
        actor_rw_allow,
    })
}

enum ConfinedIo<'a> {
    Inherit,
    LogFile(&'a File, std::io::PipeWriter),
    Captured {
        status_w: std::io::PipeWriter,
        stdout_w: std::io::PipeWriter,
        stderr_w: std::io::PipeWriter,
    },
}

fn build_confined(spec: &ConfinedSpec<'_>, io_mode: ConfinedIo<'_>) -> Result<Command> {
    let validated = validate_confined_spec(spec)?;
    let timeout_secs = spec.timeout_secs.unwrap_or(spec.law.timeout_secs).max(1);

    let mut cmd = Command::new("/proc/self/exe");
    cmd.arg(&spec.exec_cfg.exec_arg)
        .arg("--profile")
        .arg(spec.profile.as_str())
        .arg("--w-live")
        .arg(spec.ws_path)
        .arg("--w-prime")
        .arg(spec.w_prime)
        .arg("--run-tmp")
        .arg(spec.run_tmp)
        .arg("--timeout")
        .arg(timeout_secs.to_string())
        .arg("--ppid")
        .arg(std::process::id().to_string())
        .arg("--init-arg")
        .arg(&spec.exec_cfg.init_arg);
    if spec.profile == Profile::Probe {
        for rp in &spec.law.read_allow {
            cmd.arg("--read").arg(rp);
        }
        for rw in &spec.law.rw_allow {
            cmd.arg("--rw").arg(rw);
        }
    } else {
        for rel in &validated.ro_bind {
            cmd.arg("--ro-bind").arg(rel);
        }
        for rel in &validated.ro_live {
            cmd.arg("--ro-live").arg(rel);
        }
        if spec.profile == Profile::Actor {
            for arp in &validated.actor_read_allow {
                cmd.arg("--actor-read").arg(arp);
            }
            for arw in &validated.actor_rw_allow {
                cmd.arg("--actor-rw").arg(arw);
            }
            if spec.exec_cfg.actor_allow_network {
                cmd.arg("--actor-net");
            }
        }
    }
    if !matches!(io_mode, ConfinedIo::Inherit) {
        cmd.arg("--status-stdin");
    }
    cmd.arg("--").args(spec.argv);
    if spec.profile != Profile::ActorHost {
        cmd.env_clear()
            .envs(scrubbed_env(spec.law, spec.profile == Profile::Probe));
    }
    match io_mode {
        ConfinedIo::Inherit => {}
        ConfinedIo::LogFile(f, sw) => {
            cmd.stdin(Stdio::from(sw))
                .stdout(Stdio::from(f.try_clone()?))
                .stderr(Stdio::from(f.try_clone()?));
        }
        ConfinedIo::Captured {
            status_w,
            stdout_w,
            stderr_w,
        } => {
            cmd.stdin(Stdio::from(status_w))
                .stdout(Stdio::from(stdout_w))
                .stderr(Stdio::from(stderr_w));
        }
    }
    Ok(cmd)
}

fn wait_with_timeout(
    child: &mut std::process::Child,
    timeout: Option<Duration>,
) -> std::io::Result<(ExitStatus, bool)> {
    let pidfd = pidfd_open(Pid::from_child(child), PidfdFlags::empty()).ok();
    let deadline = timeout.and_then(|t| Instant::now().checked_add(t));
    loop {
        if let Some(st) = child.try_wait()? {
            return Ok((st, false));
        }
        let rem = if let Some(d) = deadline {
            let now = Instant::now();
            if now >= d {
                // Child is PID 1 in its CLONE_NEWPID namespace: killing PID 1 atomically SIGKILLs all descendants.
                let _ = child.kill();
                return Ok((child.wait()?, true));
            }
            Some(d.saturating_duration_since(now))
        } else {
            None
        };
        if let Some(ref pfd) = pidfd {
            let ts = rem.map(duration_to_timespec);
            let mut pfds = [PollFd::new(pfd, PollFlags::IN)];
            match rustix::event::poll(&mut pfds, ts.as_ref()) {
                Ok(_) | Err(Errno::INTR) => {}
                Err(e) => return Err(std::io::Error::from(e)),
            }
        } else {
            let sleep_dur = rem.map_or(Duration::from_millis(15), |r| {
                r.min(Duration::from_millis(15))
            });
            std::thread::sleep(sleep_dur);
        }
    }
}

pub fn run_actor(
    ws_path: &Path,
    w_prime: &Path,
    law: &LawConfig,
    host_access: bool,
    argv: &[String],
) -> Result<()> {
    if argv.is_empty() {
        return Err(LenrekError::Usage("missing command after `--`".into()));
    }
    let w_live = fs::canonicalize(ws_path)?;
    let run_tmp = new_run_tmp(ws_path)?;
    let prof = if host_access {
        Profile::ActorHost
    } else {
        Profile::Actor
    };
    let cfg = SandboxExecConfig::default();
    let spec = ConfinedSpec {
        ws_path: &w_live,
        w_prime,
        run_tmp: &run_tmp.path,
        profile: prof,
        law,
        argv,
        exec_cfg: &cfg,
        timeout_secs: None,
    };
    let st = build_confined(&spec, ConfinedIo::Inherit)?.status()?;
    if !host_access && st.code() == Some(124) {
        return Err(LenrekError::Rejected(format!("`{}` timed out", argv[0])));
    }
    if !st.success() {
        return Err(LenrekError::Rejected(format!(
            "`{}` exited with {}",
            argv[0],
            st.code().unwrap_or(1)
        )));
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CapturedStream {
    pub head: Vec<u8>,
    pub tail: Vec<u8>,
    pub total_bytes: u64,
    pub truncated: bool,
}

impl CapturedStream {
    pub fn combined_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.head.len() + self.tail.len());
        out.extend_from_slice(&self.head);
        out.extend_from_slice(&self.tail);
        out
    }

    pub fn to_lossy_string(&self) -> String {
        if !self.truncated {
            return String::from_utf8_lossy(&self.combined_bytes()).into_owned();
        }
        let omitted = self
            .total_bytes
            .saturating_sub((self.head.len() + self.tail.len()) as u64);
        let head_s = String::from_utf8_lossy(&self.head);
        let tail_s = String::from_utf8_lossy(&self.tail);
        format!("{head_s}\n... ({omitted} bytes omitted) ...\n{tail_s}")
    }
}

struct StreamAccumulator {
    head: Vec<u8>,
    tail: VecDeque<u8>,
    total_bytes: u64,
    truncated: bool,
}

impl StreamAccumulator {
    fn new() -> Self {
        Self {
            head: Vec::new(),
            tail: VecDeque::new(),
            total_bytes: 0,
            truncated: false,
        }
    }

    fn push(&mut self, mut chunk: &[u8]) {
        if chunk.is_empty() {
            return;
        }
        self.total_bytes = self.total_bytes.saturating_add(chunk.len() as u64);
        if self.head.len() < CAPTURE_HEAD_BYTES {
            let take = (CAPTURE_HEAD_BYTES - self.head.len()).min(chunk.len());
            self.head.extend_from_slice(&chunk[..take]);
            chunk = &chunk[take..];
        }
        if chunk.is_empty() {
            return;
        }
        if chunk.len() >= CAPTURE_TAIL_BYTES {
            if !self.tail.is_empty() || chunk.len() > CAPTURE_TAIL_BYTES {
                self.truncated = true;
            }
            self.tail.clear();
            self.tail.extend(&chunk[chunk.len() - CAPTURE_TAIL_BYTES..]);
        } else {
            let excess = (self.tail.len() + chunk.len()).saturating_sub(CAPTURE_TAIL_BYTES);
            if excess > 0 {
                self.truncated = true;
                self.tail.drain(..excess);
            }
            self.tail.extend(chunk);
        }
    }

    fn finish(self) -> CapturedStream {
        CapturedStream {
            head: self.head,
            tail: self.tail.into_iter().collect(),
            total_bytes: self.total_bytes,
            truncated: self.truncated,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ConfinedSpec<'a> {
    pub ws_path: &'a Path,
    pub w_prime: &'a Path,
    pub run_tmp: &'a Path,
    pub profile: Profile,
    pub law: &'a LawConfig,
    pub argv: &'a [String],
    pub exec_cfg: &'a SandboxExecConfig,
    pub timeout_secs: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfinedOutput {
    pub exit_code: i32,
    pub timed_out: bool,
    pub cancelled: bool,
    pub stdout: CapturedStream,
    pub stderr: CapturedStream,
}

fn set_nonblock(fd: &impl AsFd) -> std::io::Result<()> {
    let flags = fcntl_getfl(fd).map_err(std::io::Error::from)?;
    fcntl_setfl(fd, flags | OFlags::NONBLOCK).map_err(std::io::Error::from)?;
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DrainStatus {
    Open,
    Eof,
}

fn drain_pipe_into<F: FnMut(&[u8])>(
    fd: &impl AsFd,
    max_reads: usize,
    mut on_bytes: F,
) -> Result<DrainStatus> {
    let mut buf = [0u8; 8192];
    let mut reads = 0usize;
    while reads < max_reads {
        match rustix::io::read(fd, &mut buf) {
            Ok(0) => return Ok(DrainStatus::Eof),
            Ok(n) => {
                reads += 1;
                on_bytes(&buf[..n]);
            }
            Err(Errno::INTR) => continue,
            Err(Errno::AGAIN) => return Ok(DrainStatus::Open),
            Err(e) => return Err(LenrekError::Io(format!("read sandbox pipe: {e}"))),
        }
    }
    Ok(DrainStatus::Open)
}

fn drain_if_open<F: FnMut(&[u8])>(
    fd: &impl AsFd,
    open_flag: &mut bool,
    max_reads: usize,
    on_bytes: F,
) -> Result<()> {
    if !*open_flag {
        return Ok(());
    }
    if drain_pipe_into(fd, max_reads, on_bytes)? == DrainStatus::Eof {
        *open_flag = false;
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum PollTag {
    Status,
    Stdout,
    Stderr,
    Pidfd,
    Cancel,
}

#[derive(Default, Clone, Copy)]
struct ReadyPipes {
    status: bool,
    stdout: bool,
    stderr: bool,
    pidfd: bool,
    cancel: bool,
}

impl ReadyPipes {
    const ALL_PIPES: Self = Self {
        status: true,
        stdout: true,
        stderr: true,
        pidfd: false,
        cancel: false,
    };

    fn from_poll(pfds: &[PollFd<'_>], tags: &[PollTag]) -> Self {
        let mut ready = Self::default();
        for (pfd, tag) in pfds.iter().zip(tags.iter()) {
            let rev = pfd.revents();
            if rev.is_empty() {
                continue;
            }
            match tag {
                PollTag::Status => ready.status = true,
                PollTag::Stdout => ready.stdout = true,
                PollTag::Stderr => ready.stderr = true,
                PollTag::Pidfd => ready.pidfd = true,
                PollTag::Cancel => {
                    if rev.intersects(
                        PollFlags::IN | PollFlags::HUP | PollFlags::ERR | PollFlags::NVAL,
                    ) {
                        ready.cancel = true;
                    }
                }
            }
        }
        ready
    }
}

struct CapturePipes {
    status_r: std::io::PipeReader,
    stdout_r: std::io::PipeReader,
    stderr_r: std::io::PipeReader,
    status_buf: Vec<u8>,
    stdout_acc: StreamAccumulator,
    stderr_acc: StreamAccumulator,
    status_open: bool,
    stdout_open: bool,
    stderr_open: bool,
}

impl CapturePipes {
    fn new(
        status_r: std::io::PipeReader,
        stdout_r: std::io::PipeReader,
        stderr_r: std::io::PipeReader,
    ) -> Self {
        Self {
            status_r,
            stdout_r,
            stderr_r,
            status_buf: Vec::new(),
            stdout_acc: StreamAccumulator::new(),
            stderr_acc: StreamAccumulator::new(),
            status_open: true,
            stdout_open: true,
            stderr_open: true,
        }
    }

    fn any_open(&self) -> bool {
        self.status_open || self.stdout_open || self.stderr_open
    }

    fn push_poll_fds<'a>(&'a self, pfds: &mut Vec<PollFd<'a>>, tags: &mut Vec<PollTag>) {
        if self.status_open {
            pfds.push(PollFd::new(&self.status_r, PollFlags::IN));
            tags.push(PollTag::Status);
        }
        if self.stdout_open {
            pfds.push(PollFd::new(&self.stdout_r, PollFlags::IN));
            tags.push(PollTag::Stdout);
        }
        if self.stderr_open {
            pfds.push(PollFd::new(&self.stderr_r, PollFlags::IN));
            tags.push(PollTag::Stderr);
        }
    }

    fn drain_ready(&mut self, ready: ReadyPipes) -> Result<()> {
        let mut first_err: Option<LenrekError> = None;
        if ready.status
            && let Err(e) = self.drain_status()
        {
            first_err.get_or_insert(e);
        }
        if ready.stdout
            && let Err(e) = self.drain_stdout()
        {
            first_err.get_or_insert(e);
        }
        if ready.stderr
            && let Err(e) = self.drain_stderr()
        {
            first_err.get_or_insert(e);
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    fn drain_status(&mut self) -> Result<()> {
        let status_buf = &mut self.status_buf;
        drain_if_open(
            &self.status_r,
            &mut self.status_open,
            MAX_PIPE_READS_PER_TURN,
            |chunk| {
                let rem = (MAX_STATUS_READ_BYTES as usize).saturating_sub(status_buf.len());
                if rem > 0 {
                    status_buf.extend_from_slice(&chunk[..chunk.len().min(rem)]);
                }
            },
        )
    }

    fn drain_stdout(&mut self) -> Result<()> {
        let acc = &mut self.stdout_acc;
        drain_if_open(
            &self.stdout_r,
            &mut self.stdout_open,
            MAX_PIPE_READS_PER_TURN,
            |chunk| acc.push(chunk),
        )
    }

    fn drain_stderr(&mut self) -> Result<()> {
        let acc = &mut self.stderr_acc;
        drain_if_open(
            &self.stderr_r,
            &mut self.stderr_open,
            MAX_PIPE_READS_PER_TURN,
            |chunk| acc.push(chunk),
        )
    }
}

fn drain_after_kill(pipes: &mut CapturePipes, profile: Profile) {
    let _ = pipes.drain_ready(ReadyPipes::ALL_PIPES);
    // Wait briefly for process teardown (`CLONE_NEWPID` atomic zap or `ActorHost` process-group
    // `SIGKILL`) to close child pipe write-ends so killed descendants exit before returning.
    let grace = if profile == Profile::ActorHost {
        Duration::from_millis(100)
    } else {
        Duration::from_millis(500)
    };
    let Some(grace_deadline) = Instant::now().checked_add(grace) else {
        return;
    };
    while pipes.any_open() {
        let now = Instant::now();
        if now >= grace_deadline {
            break;
        }
        let mut pfds = Vec::with_capacity(3);
        let mut tags = Vec::with_capacity(3);
        pipes.push_poll_fds(&mut pfds, &mut tags);
        let ts = duration_to_timespec(grace_deadline.saturating_duration_since(now));
        match rustix::event::poll(&mut pfds, Some(&ts)) {
            Ok(0) => break,
            Ok(_) => {
                let ready = ReadyPipes::from_poll(&pfds, &tags);
                drop(pfds);
                let _ = pipes.drain_ready(ready);
            }
            Err(Errno::INTR) => continue,
            Err(_) => break,
        }
    }
}

fn kill_child_for_profile(child: &mut std::process::Child, profile: Profile) {
    if profile == Profile::ActorHost {
        // Ignore `ESRCH` if `setsid()` in `exec_child` has not executed yet.
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
    }
    let _ = child.kill();
    if profile == Profile::ActorHost {
        // Second sweep closes the window where `exec_child` called `setsid()` between the
        // first `kill_process_group` (`ESRCH`) and `child.kill()` before `child.wait()`.
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
    }
}

fn kill_and_reap_if_running(
    child: &mut std::process::Child,
    child_status: Option<ExitStatus>,
    profile: Profile,
) {
    if child_status.is_none() {
        kill_child_for_profile(child, profile);
        let _ = child.wait();
    }
}

fn kill_and_drain(
    child: &mut std::process::Child,
    child_status: &mut Option<ExitStatus>,
    pipes: &mut CapturePipes,
    profile: Profile,
) -> Result<()> {
    if child_status.is_none() {
        kill_child_for_profile(child, profile);
        *child_status = Some(child.wait()?);
    }
    drain_after_kill(pipes, profile);
    Ok(())
}

fn is_fd_cancelled(cancel_fd: Option<BorrowedFd<'_>>) -> Result<bool> {
    let Some(fd) = cancel_fd else {
        return Ok(false);
    };
    let mut pfd = [PollFd::from_borrowed_fd(fd, PollFlags::IN)];
    loop {
        match rustix::event::poll(
            &mut pfd,
            Some(&Timespec {
                tv_sec: 0,
                tv_nsec: 0,
            }),
        ) {
            Ok(_) => {
                let rev = pfd[0].revents();
                return Ok(rev.intersects(
                    PollFlags::IN | PollFlags::HUP | PollFlags::ERR | PollFlags::NVAL,
                ));
            }
            Err(Errno::INTR) => continue,
            Err(e) => return Err(LenrekError::Io(format!("poll cancel_fd: {e}"))),
        }
    }
}

fn check_status_buf(status_buf: &[u8], st: ExitStatus) -> Result<()> {
    if status_buf == b"R" {
        return Ok(());
    }
    let detail = if let Some(msg) = status_buf.strip_prefix(b"E") {
        String::from_utf8_lossy(msg).trim().to_string()
    } else if status_buf.is_empty() {
        format!("sandbox child terminated before exec ({st})")
    } else {
        format!(
            "unexpected sandbox status ({:?}, {st})",
            String::from_utf8_lossy(status_buf)
        )
    };
    Err(LenrekError::Io(format!("sandbox setup failed: {detail}")))
}

pub fn run_confined_captured(
    spec: &ConfinedSpec<'_>,
    cancel_fd: Option<BorrowedFd<'_>>,
) -> Result<ConfinedOutput> {
    if spec.argv.is_empty() {
        return Err(LenrekError::Usage("missing command after `--`".into()));
    }
    let validated = validate_confined_spec(spec)?;
    let w_live = fs::canonicalize(spec.ws_path)?;
    match spec.profile {
        Profile::Probe => {
            let _ = open_allowlist_labeled(
                &w_live,
                &spec.law.read_allow,
                "read_allow",
                &spec.law.rw_allow,
                "rw_allow",
            )?;
        }
        Profile::Actor => {
            let _ = open_allowlist_labeled(
                &w_live,
                &validated.actor_read_allow,
                "actor_read_allow",
                &validated.actor_rw_allow,
                "actor_rw_allow",
            )?;
        }
        Profile::ActorHost => {}
    }

    if is_fd_cancelled(cancel_fd)? {
        return Ok(ConfinedOutput {
            exit_code: 1,
            timed_out: false,
            cancelled: true,
            stdout: CapturedStream::default(),
            stderr: CapturedStream::default(),
        });
    }

    let timeout_secs = spec.timeout_secs.unwrap_or(spec.law.timeout_secs).max(1);
    let (status_r, status_w) = std::io::pipe()?;
    let (stdout_r, stdout_w) = std::io::pipe()?;
    let (stderr_r, stderr_w) = std::io::pipe()?;
    set_nonblock(&status_r)?;
    set_nonblock(&stdout_r)?;
    set_nonblock(&stderr_r)?;

    let mut cmd = build_confined(
        &ConfinedSpec {
            ws_path: &w_live,
            timeout_secs: Some(timeout_secs),
            ..*spec
        },
        ConfinedIo::Captured {
            status_w,
            stdout_w,
            stderr_w,
        },
    )?;
    let mut child = cmd.spawn()?;
    // Drop `Command` immediately so parent's write-ends close before polling read-ends.
    drop(cmd);

    let pidfd = pidfd_open(Pid::from_child(&child), PidfdFlags::empty()).ok();
    let deadline = Instant::now().checked_add(Duration::from_secs(timeout_secs));
    let mut pipes = CapturePipes::new(status_r, stdout_r, stderr_r);
    let mut child_status: Option<ExitStatus> = None;
    let mut actor_host_child_exited = false;
    let mut timed_out = false;
    let mut cancelled = false;

    while pipes.any_open() || child_status.is_none() {
        // For `ActorHost`, keep the exited direct child unreaped while any pipe remains open so
        // its PID/PGID stays pinned and `kill_child_for_profile` can SIGKILL same-PGID descendants
        // on timeout, cancel, or poll error.
        let can_reap = spec.profile != Profile::ActorHost || !pipes.any_open();
        if can_reap
            && child_status.is_none()
            && let Some(st) = child.try_wait()?
        {
            child_status = Some(st);
        }
        if !pipes.any_open() && child_status.is_some() {
            break;
        }
        if let Some(d) = deadline
            && Instant::now() >= d
        {
            timed_out = true;
            kill_and_drain(&mut child, &mut child_status, &mut pipes, spec.profile)?;
            break;
        }

        let mut pollfds = Vec::with_capacity(5);
        let mut tags = Vec::with_capacity(5);
        pipes.push_poll_fds(&mut pollfds, &mut tags);
        if child_status.is_none()
            && !actor_host_child_exited
            && let Some(ref pfd) = pidfd
        {
            pollfds.push(PollFd::new(pfd, PollFlags::IN));
            tags.push(PollTag::Pidfd);
        }
        if let Some(cfd) = cancel_fd {
            pollfds.push(PollFd::from_borrowed_fd(cfd, PollFlags::IN));
            tags.push(PollTag::Cancel);
        }

        let rem = deadline.map(|d| d.saturating_duration_since(Instant::now()));
        let needs_poll_fallback = child_status.is_none()
            && (pidfd.is_none() || actor_host_child_exited)
            && !pipes.any_open();
        let poll_dur = match (rem, needs_poll_fallback) {
            (Some(r), true) => Some(r.min(Duration::from_millis(25))),
            (Some(r), false) => Some(r),
            (None, true) => Some(Duration::from_millis(25)),
            (None, false) => None,
        };
        let ts = poll_dur.map(duration_to_timespec);
        match rustix::event::poll(&mut pollfds, ts.as_ref()) {
            Ok(_) => {}
            Err(Errno::INTR) => continue,
            Err(e) => {
                kill_and_reap_if_running(&mut child, child_status, spec.profile);
                return Err(LenrekError::Io(format!("poll confined child: {e}")));
            }
        }

        let ready = ReadyPipes::from_poll(&pollfds, &tags);
        drop(pollfds);

        if ready.cancel {
            cancelled = true;
            kill_and_drain(&mut child, &mut child_status, &mut pipes, spec.profile)?;
            break;
        }
        if let Err(e) = pipes.drain_ready(ready) {
            kill_and_reap_if_running(&mut child, child_status, spec.profile);
            return Err(e);
        }
        if ready.pidfd && child_status.is_none() {
            if spec.profile == Profile::ActorHost && pipes.any_open() {
                actor_host_child_exited = true;
            } else {
                child_status = child.try_wait()?;
            }
        }
    }

    let st = match child_status {
        Some(st) => st,
        None => child.wait()?,
    };
    if !cancelled && spec.profile != Profile::ActorHost && st.code() == Some(124) {
        timed_out = true;
    }
    if !cancelled && (!timed_out || pipes.status_buf.starts_with(b"E")) {
        check_status_buf(&pipes.status_buf, st)?;
    }

    let exit_code = if timed_out {
        124
    } else {
        st.code().unwrap_or(1)
    };
    Ok(ConfinedOutput {
        exit_code,
        timed_out,
        cancelled,
        stdout: pipes.stdout_acc.finish(),
        stderr: pipes.stderr_acc.finish(),
    })
}

fn read_file_tail(mut f: File) -> String {
    let len = f.metadata().map(|m| m.len()).unwrap_or(0);
    let skip = len.saturating_sub(MAX_TAIL_BYTES as u64);
    let _ = f.seek(SeekFrom::Start(skip));
    let mut buf = Vec::with_capacity(MAX_TAIL_BYTES);
    let _ = f.read_to_end(&mut buf);
    String::from_utf8_lossy(&buf).into_owned()
}

fn format_captured_tail(stdout: &CapturedStream, stderr: &CapturedStream) -> String {
    let out_s = stdout.to_lossy_string();
    let err_s = stderr.to_lossy_string();
    match (out_s.is_empty(), err_s.is_empty()) {
        (true, true) => String::new(),
        (false, true) => out_s,
        (true, false) => err_s,
        (false, false) => {
            if out_s.ends_with('\n') {
                format!("{out_s}{err_s}")
            } else {
                format!("{out_s}\n{err_s}")
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProbeOutcome {
    pub name: String,
    pub weight: u64,
    pub passed: bool,
    pub exit_code: i32,
    pub tail: String,
}

#[derive(Debug, Clone)]
pub struct ProbeReport {
    pub metrics: Metrics,
    pub outcomes: Vec<ProbeOutcome>,
}

enum ProbeMode<'a> {
    LegacyLogFile,
    Captured {
        cfg: &'a SandboxExecConfig,
        cancel_fd: Option<BorrowedFd<'a>>,
        on_probe: &'a mut dyn FnMut(&ProbeOutcome),
    },
}

fn run_probes_inner(
    ws_path: &Path,
    src: &BlobSource<'_>,
    tree: &Tree,
    auth: &AuthorizedLaw,
    has_store: bool,
    mut mode: ProbeMode<'_>,
) -> Result<ProbeReport> {
    if let ProbeMode::Captured { cancel_fd, .. } = &mode
        && is_fd_cancelled(*cancel_fd)?
    {
        return Err(LenrekError::Rejected("probes cancelled".into()));
    }
    let spec = auth.spec();
    let w_live = fs::canonicalize(ws_path)?;
    let _ = open_allowlist_labeled(
        &w_live,
        &spec.law.read_allow,
        "read_allow",
        &spec.law.rw_allow,
        "rw_allow",
    )?;
    let mut passed_set = BTreeSet::new();
    let mut outcomes = Vec::with_capacity(spec.invariant.len());

    for inv in &spec.invariant {
        if let ProbeMode::Captured { cancel_fd, .. } = &mode
            && is_fd_cancelled(*cancel_fd)?
        {
            return Err(LenrekError::Rejected("probes cancelled".into()));
        }
        let shadow = new_work_shadow(ws_path, has_store)?;
        let shadow_dir = SafeDir::open_root(&shadow.path)?;
        materialize_tree_nosync(src, &shadow_dir, tree, true)?;
        if matches!(src, BlobSource::Dir(_)) && shadow_dir.scan_tree(&spec.law)? != *tree {
            return Err(LenrekError::Tampered(
                "workspace modified concurrently during shadow materialization".into(),
            ));
        }
        let run_tmp = new_run_tmp(ws_path)?;
        let (ok, exit_code, tail) = match &mut mode {
            ProbeMode::LegacyLogFile => {
                let log_path = run_tmp.path.join(".probe.log");
                let log_f = OpenOptions::new()
                    .create_new(true)
                    .read(true)
                    .write(true)
                    .mode(0o600)
                    .open(&log_path)?;
                // Unlink before spawning: probe receives anonymous open fd and cannot replace path with FIFO/symlink.
                fs::remove_file(&log_path)?;
                let (mut status_r, status_w) = std::io::pipe()?;
                let cfg = SandboxExecConfig::default();
                let probe_spec = ConfinedSpec {
                    ws_path: &w_live,
                    w_prime: &shadow.path,
                    run_tmp: &run_tmp.path,
                    profile: Profile::Probe,
                    law: &spec.law,
                    argv: &inv.cmd,
                    exec_cfg: &cfg,
                    timeout_secs: None,
                };
                let mut cmd = build_confined(&probe_spec, ConfinedIo::LogFile(&log_f, status_w))?;
                let mut child = cmd.spawn()?;
                // Drop `Command` immediately so parent's copy of `status_w` closes before reading `status_r`.
                drop(cmd);
                let st = child.wait()?;
                let mut status_buf = Vec::new();
                (&mut status_r)
                    .take(MAX_STATUS_READ_BYTES)
                    .read_to_end(&mut status_buf)?;
                check_status_buf(&status_buf, st)?;
                let tail = read_file_tail(log_f);
                (st.success(), st.code().unwrap_or(1), tail)
            }
            ProbeMode::Captured {
                cfg,
                cancel_fd,
                on_probe: _,
            } => {
                let out = run_confined_captured(
                    &ConfinedSpec {
                        ws_path: &w_live,
                        w_prime: &shadow.path,
                        run_tmp: &run_tmp.path,
                        profile: Profile::Probe,
                        law: &spec.law,
                        argv: &inv.cmd,
                        exec_cfg: cfg,
                        timeout_secs: None,
                    },
                    *cancel_fd,
                )?;
                if out.cancelled {
                    return Err(LenrekError::Rejected("probes cancelled".into()));
                }
                let ok = !out.timed_out && out.exit_code == 0;
                let tail = format_captured_tail(&out.stdout, &out.stderr);
                (ok, out.exit_code, tail)
            }
        };
        if ok {
            passed_set.insert(inv.name.clone());
        }
        let outcome = ProbeOutcome {
            name: inv.name.clone(),
            weight: inv.weight,
            passed: ok,
            exit_code,
            tail,
        };
        if let ProbeMode::Captured { on_probe, .. } = &mut mode {
            on_probe(&outcome);
        }
        outcomes.push(outcome);
    }

    let metrics = compute_energy(spec, &passed_set)?;
    Ok(ProbeReport { metrics, outcomes })
}

pub fn run_probes(
    ws_path: &Path,
    src: &BlobSource<'_>,
    tree: &Tree,
    auth: &AuthorizedLaw,
    has_store: bool,
) -> Result<ProbeReport> {
    run_probes_inner(
        ws_path,
        src,
        tree,
        auth,
        has_store,
        ProbeMode::LegacyLogFile,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn run_probes_with<F>(
    ws_path: &Path,
    src: &BlobSource<'_>,
    tree: &Tree,
    auth: &AuthorizedLaw,
    has_store: bool,
    cfg: &SandboxExecConfig,
    cancel_fd: Option<BorrowedFd<'_>>,
    mut on_probe: F,
) -> Result<ProbeReport>
where
    F: FnMut(&ProbeOutcome),
{
    run_probes_inner(
        ws_path,
        src,
        tree,
        auth,
        has_store,
        ProbeMode::Captured {
            cfg,
            cancel_fd,
            on_probe: &mut on_probe,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use tempfile::TempDir;

    struct ChmodGuard {
        path: PathBuf,
        mode: u32,
    }

    impl Drop for ChmodGuard {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.path, fs::Permissions::from_mode(self.mode));
        }
    }

    fn assert_both_rejected(
        w_live: &Path,
        entry: &str,
        home: Option<&OsStr>,
        expected_substr: &str,
        ctx: &str,
    ) {
        let e = vec![entry.to_string()];
        let r_ro = open_probe_allowlist_with_home(w_live, &e, &[], home);
        match r_ro {
            Err(LenrekError::Invalid(msg)) => assert!(
                msg.contains(expected_substr) && msg.contains("read_allow"),
                "read_allow `{entry}` ({ctx}) error `{msg}` did not contain `{expected_substr}`"
            ),
            other => panic!(
                "read_allow should reject `{entry}` ({ctx}), got: {:?}",
                other.map(|a| a.read.len())
            ),
        }
        let r_rw = open_probe_allowlist_with_home(w_live, &[], &e, home);
        match r_rw {
            Err(LenrekError::Invalid(msg)) => assert!(
                msg.contains(expected_substr) && msg.contains("rw_allow"),
                "rw_allow `{entry}` ({ctx}) error `{msg}` did not contain `{expected_substr}`"
            ),
            other => panic!(
                "rw_allow should reject `{entry}` ({ctx}), got: {:?}",
                other.map(|a| a.rw.len())
            ),
        }
    }

    #[test]
    fn h1_allowlist_valid_grants_and_enoent_skip() {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let ws = root.join("ws");
        let ws_sibling = root.join("ws_sibling");
        let home = root.join("home");
        let abs_dir = root.join("abs_dir");
        let abs_file = root.join("abs_file.txt");
        let home_dir = home.join(".cargo");
        let home_file = home.join("tool.conf");
        fs::create_dir_all(&ws).unwrap();
        fs::create_dir_all(&ws_sibling).unwrap();
        fs::create_dir_all(&home_dir).unwrap();
        fs::create_dir_all(&abs_dir).unwrap();
        fs::write(&abs_file, "abs\n").unwrap();
        fs::write(&home_file, "home\n").unwrap();

        let abs_dir_s = abs_dir.to_str().unwrap().to_string();
        let abs_dir_slash = format!("{abs_dir_s}/");
        let abs_file_s = abs_file.to_str().unwrap().to_string();
        let ws_sibling_s = ws_sibling.to_str().unwrap().to_string();
        let absent_abs = root.join("does_not_exist").to_str().unwrap().to_string();
        let absent_abs_slash = format!("{absent_abs}/");

        // Absolute grants succeed even when HOME is None; absent paths under real prefix yield 0 rules.
        let al_abs = open_probe_allowlist_with_home(
            &ws,
            &[
                abs_dir_s.clone(),
                abs_dir_slash.clone(),
                abs_file_s.clone(),
                ws_sibling_s.clone(),
                absent_abs.clone(),
                absent_abs_slash.clone(),
            ],
            &[abs_dir_s.clone(), abs_file_s.clone(), absent_abs],
            None,
        )
        .unwrap();
        assert_eq!(al_abs.read.len(), 4);
        assert!(al_abs.read[0].is_dir);
        assert!(al_abs.read[1].is_dir);
        assert!(!al_abs.read[2].is_dir);
        assert!(al_abs.read[3].is_dir);
        assert_eq!(al_abs.rw.len(), 2);
        assert!(al_abs.rw[0].is_dir);
        assert!(!al_abs.rw[1].is_dir);

        // Verify returned FD identity matches target inode (single-lookup guarantee).
        let dir_st = fstat(&al_abs.read[0].fd).unwrap();
        let dir_meta = fs::symlink_metadata(&abs_dir).unwrap();
        assert_eq!(
            (dir_st.st_dev, dir_st.st_ino),
            (dir_meta.dev(), dir_meta.ino())
        );
        let file_st = fstat(&al_abs.rw[1].fd).unwrap();
        let file_meta = fs::symlink_metadata(&abs_file).unwrap();
        assert_eq!(
            (file_st.st_dev, file_st.st_ino),
            (file_meta.dev(), file_meta.ino())
        );

        // ~/... grants with normalized trailing/duplicate slashes in HOME + ENOENT skip.
        let messy_home = format!("//{}///", home.to_str().unwrap().trim_start_matches('/'));
        let al_home = open_probe_allowlist_with_home(
            &ws,
            &[
                "~/.cargo".into(),
                "~/.cargo/".into(),
                "~/tool.conf".into(),
                "~/.rustup".into(),
                "~/.missing_dir/".into(),
            ],
            &["~/.cargo".into(), "~/tool.conf".into(), "~/.absent".into()],
            Some(OsStr::new(&messy_home)),
        )
        .unwrap();
        assert_eq!(al_home.read.len(), 3);
        assert!(al_home.read[0].is_dir);
        assert!(al_home.read[1].is_dir);
        assert!(!al_home.read[2].is_dir);
        assert_eq!(al_home.rw.len(), 2);
        assert!(al_home.rw[0].is_dir);
        assert!(!al_home.rw[1].is_dir);
    }

    #[test]
    fn h1_allowlist_rejects_bad_syntax_home_workspace_symlinks_and_errors() {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let ws = root.join("ws");
        let ws_sub = ws.join("sub");
        let home = root.join("home");
        let real_dir = root.join("real_dir");
        let real_file = root.join("real_file.txt");
        let home_file = home.join("f.txt");
        fs::create_dir_all(&ws_sub).unwrap();
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&real_dir).unwrap();
        fs::write(&real_file, "x\n").unwrap();
        fs::write(real_dir.join("leaf.txt"), "y\n").unwrap();
        fs::write(&home_file, "z\n").unwrap();

        let home_os = home.as_os_str();

        // Syntax rejections (blank/NUL, relative, bare ~/~, ~//, ./.., //, blanket /)
        for (bad, expected) in [
            ("", "non-blank"),
            ("   ", "non-blank"),
            ("\u{001c}", "non-blank"),
            ("/tmp/a\0b", "non-blank"),
            ("cache", "relative paths are forbidden"),
            ("./a", "relative paths are forbidden"),
            ("../b", "relative paths are forbidden"),
            ("~other/x", "relative paths are forbidden"),
            (" /tmp/a", "relative paths are forbidden"),
            ("~", "bare `~` or `~/` is forbidden"),
            ("~/", "bare `~` or `~/` is forbidden"),
            ("~//etc", "invalid `~/` subpath"),
            ("~//", "invalid `~/` subpath"),
            ("~/.", "must not contain empty, `.`, or `..` segments"),
            ("~/..", "must not contain empty, `.`, or `..` segments"),
            ("~/./", "must not contain empty, `.`, or `..` segments"),
            ("~/a/.", "must not contain empty, `.`, or `..` segments"),
            ("~/a/..", "must not contain empty, `.`, or `..` segments"),
            ("~/a//b", "must not contain empty, `.`, or `..` segments"),
            ("~/a//", "must not contain empty, `.`, or `..` segments"),
            ("/", "blanket root `/` is forbidden"),
            ("//", "blanket root `/` is forbidden"),
            ("///", "must not contain empty, `.`, or `..` segments"),
            ("//etc", "must not contain empty, `.`, or `..` segments"),
            ("/.", "must not contain empty, `.`, or `..` segments"),
            ("/..", "must not contain empty, `.`, or `..` segments"),
            ("/tmp/.", "must not contain empty, `.`, or `..` segments"),
            ("/tmp/..", "must not contain empty, `.`, or `..` segments"),
            ("/tmp/./a", "must not contain empty, `.`, or `..` segments"),
            (
                "/tmp/../etc",
                "must not contain empty, `.`, or `..` segments",
            ),
            ("/tmp//a", "must not contain empty, `.`, or `..` segments"),
            ("/tmp/a//", "must not contain empty, `.`, or `..` segments"),
        ] {
            assert_both_rejected(&ws, bad, Some(home_os), expected, "syntax");
        }

        // Invalid HOME values for ~/...
        assert_both_rejected(&ws, "~/.cargo", None, "HOME is not set", "unset HOME");
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("")),
            "HOME is empty",
            "empty HOME",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("relative/home")),
            "HOME must be an absolute path",
            "relative HOME",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("./home")),
            "HOME must be an absolute path",
            "dot-relative HOME",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("/")),
            "HOME must not be `/`",
            "root HOME",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("///")),
            "HOME must not be `/`",
            "multi-slash root HOME",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("/tmp/a/../b")),
            "HOME must not contain `.` or `..` segments",
            "HOME with ..",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::new("/tmp/./b")),
            "HOME must not contain `.` or `..` segments",
            "HOME with .",
        );
        assert_both_rejected(
            &ws,
            "~/.cargo",
            Some(OsStr::from_bytes(b"/tmp/h\0x")),
            "HOME contains NUL byte",
            "HOME with NUL",
        );

        // Workspace boundary rejections (== w_live, inside w_live, existing or absent, via HOME == w_live)
        assert_both_rejected(
            &ws,
            ws.to_str().unwrap(),
            Some(home_os),
            "must lie outside workspace",
            "eq w_live",
        );
        assert_both_rejected(
            &ws,
            &format!("{}/", ws.to_str().unwrap()),
            Some(home_os),
            "must lie outside workspace",
            "eq w_live trailing slash",
        );
        assert_both_rejected(
            &ws,
            ws_sub.to_str().unwrap(),
            Some(home_os),
            "must lie outside workspace",
            "inside w_live",
        );
        assert_both_rejected(
            &ws,
            ws.join("nonexistent").to_str().unwrap(),
            Some(home_os),
            "must lie outside workspace",
            "absent inside w_live",
        );
        assert_both_rejected(
            &ws,
            "~/sub",
            Some(ws.as_os_str()),
            "must lie outside workspace",
            "HOME == w_live",
        );

        // Symlinked w_live passed directly still canonicalizes and rejects canonical w_live & descendants.
        let ws_link = root.join("ws_link");
        symlink(&ws, &ws_link).unwrap();
        assert_both_rejected(
            &ws_link,
            ws.to_str().unwrap(),
            Some(home_os),
            "must lie outside workspace",
            "symlinked w_live rejects canonical w_live",
        );
        assert_both_rejected(
            &ws_link,
            ws_sub.to_str().unwrap(),
            Some(home_os),
            "must lie outside workspace",
            "symlinked w_live rejects canonical descendant",
        );
        assert_both_rejected(
            &ws_link,
            ws_link.to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "symlinked w_live rejects symlink path itself",
        );

        // Symlink rejections (leaf dir, leaf file, dangling leaf, intermediate with existing/missing leaf, symlinked HOME)
        let sym_dir = root.join("sym_dir");
        let sym_file = root.join("sym_file");
        let sym_dangling = root.join("sym_dangling");
        symlink(&real_dir, &sym_dir).unwrap();
        symlink(&real_file, &sym_file).unwrap();
        symlink(root.join("no_such_target"), &sym_dangling).unwrap();

        assert_both_rejected(
            &ws,
            sym_dir.to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "leaf dir symlink",
        );
        assert_both_rejected(
            &ws,
            &format!("{}/", sym_dir.to_str().unwrap()),
            Some(home_os),
            "symlinks are not allowed",
            "leaf dir symlink with slash",
        );
        assert_both_rejected(
            &ws,
            sym_file.to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "leaf file symlink",
        );
        assert_both_rejected(
            &ws,
            sym_dangling.to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "dangling leaf symlink",
        );
        assert_both_rejected(
            &ws,
            sym_dir.join("leaf.txt").to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "intermediate symlink existing leaf",
        );
        assert_both_rejected(
            &ws,
            sym_dir.join("missing.txt").to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "intermediate symlink missing leaf",
        );
        assert_both_rejected(
            &ws,
            sym_dangling.join("missing.txt").to_str().unwrap(),
            Some(home_os),
            "symlinks are not allowed",
            "intermediate dangling symlink",
        );
        assert_both_rejected(
            &ws,
            "~/leaf.txt",
            Some(sym_dir.as_os_str()),
            "symlinks are not allowed",
            "symlinked HOME",
        );
        assert_both_rejected(
            &ws,
            "~/missing.txt",
            Some(sym_dir.as_os_str()),
            "symlinks are not allowed",
            "symlinked HOME missing leaf",
        );

        // Trailing `/` on regular file (absolute and via ~/)
        assert_both_rejected(
            &ws,
            &format!("{}/", real_file.to_str().unwrap()),
            Some(home_os),
            "trailing `/` requires a directory",
            "trailing slash on regular file",
        );
        assert_both_rejected(
            &ws,
            "~/f.txt/",
            Some(home_os),
            "trailing `/` requires a directory",
            "trailing slash on ~/ regular file",
        );

        // Intermediate regular file (ENOTDIR) must fail closed, never skipped
        let notdir_msg = Errno::NOTDIR.to_string();
        assert_both_rejected(
            &ws,
            real_file.join("child").to_str().unwrap(),
            Some(home_os),
            &notdir_msg,
            "ENOTDIR intermediate regular file",
        );

        // 0000 intermediate dir (EACCES) must fail closed, never skipped
        let locked_dir = root.join("locked_dir");
        fs::create_dir_all(locked_dir.join("child")).unwrap();
        fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o000)).unwrap();
        let _restore = ChmodGuard {
            path: locked_dir.clone(),
            mode: 0o700,
        };
        let access_msg = Errno::ACCESS.to_string();
        assert_both_rejected(
            &ws,
            locked_dir.join("child").to_str().unwrap(),
            Some(home_os),
            &access_msg,
            "EACCES 0000 intermediate dir",
        );
    }

    #[test]
    fn p2_l8_external_base_dir_for_pre_mkdir_rejects_overlap_relative_and_parent_dir() {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let outer = root.join("outer");
        let ws = outer.join("ws");
        let ws_link = root.join("ws_link");
        fs::create_dir_all(&ws).unwrap();
        symlink(&ws, &ws_link).unwrap();

        // 1. `<ws>/sub/lenrek`: rejected BEFORE mkdir; 0 dirs created inside live `ws`.
        let err_sub = external_base_dir_for(&ws, &ws.join("sub/lenrek")).unwrap_err();
        assert!(
            matches!(err_sub, LenrekError::Invalid(ref m) if m == "external sandbox base overlaps workspace"),
            "unexpected err: {err_sub:?}"
        );
        assert!(
            !ws.join("sub").exists(),
            "pre-mkdir overlap check must not create `<ws>/sub`"
        );
        assert_eq!(fs::read_dir(&ws).unwrap().count(), 0);

        // 2. Symlink to `<ws>` (direct & nested nonexistent sub): rejected BEFORE mkdir; 0 dirs created in live `ws`.
        for candidate in [ws_link.join("lenrek"), ws_link.join("sub/lenrek")] {
            let err = external_base_dir_for(&ws, &candidate).unwrap_err();
            assert!(
                matches!(err, LenrekError::Invalid(ref m) if m == "external sandbox base overlaps workspace"),
                "candidate `{}` err: {err:?}",
                candidate.display()
            );
            assert_eq!(
                fs::read_dir(&ws).unwrap().count(),
                0,
                "symlink overlap must not create dirs inside live `ws`"
            );
        }

        // 3. Parent of `<ws>` (`outer`, and `/` itself): rejected BEFORE mkdir.
        let err_parent = external_base_dir_for(&ws, &outer).unwrap_err();
        assert!(
            matches!(err_parent, LenrekError::Invalid(ref m) if m == "external sandbox base overlaps workspace"),
            "parent err: {err_parent:?}"
        );

        // 4. Relative path: rejected BEFORE mkdir.
        for rel in [Path::new("rel_tmp/lenrek"), Path::new("./rel_tmp/lenrek")] {
            let err = external_base_dir_for(&ws, rel).unwrap_err();
            assert!(
                matches!(err, LenrekError::Invalid(ref m) if m == "external sandbox base must be an absolute path"),
                "rel `{}` err: {err:?}",
                rel.display()
            );
        }

        // 5. `..` segment: rejected BEFORE mkdir.
        for dotdot in [
            PathBuf::from("/tmp/../bad/lenrek"),
            ws.join("../sibling/lenrek"),
        ] {
            let err = external_base_dir_for(&ws, &dotdot).unwrap_err();
            assert!(
                matches!(err, LenrekError::Invalid(ref m) if m == "external sandbox base must not contain `..` segments"),
                "dotdot `{}` err: {err:?}",
                dotdot.display()
            );
            assert!(!outer.join("sibling").exists());
        }

        // 6. Valid sibling outside workspace (including intermediate `.` normalized cleanly) succeeds.
        let ok_base = root.join("./valid_cache/lenrek");
        let (_fd, canon) = external_base_dir_for(&ws, &ok_base).unwrap();
        assert_eq!(canon, root.join("valid_cache/lenrek"));
        assert_eq!(fs::read_dir(&ws).unwrap().count(), 0);
    }

    #[test]
    fn p2_l8_create_temp_dir_in_cleans_up_dir_and_lease_on_post_mkdir_error() {
        let tmp = TempDir::new().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap().join("base");
        fs::create_dir(&base).unwrap();
        fs::set_permissions(&base, fs::Permissions::from_mode(0o700)).unwrap();
        let (parent_fd, canon_parent) = verify_private_0700_dir_fd(&base).unwrap();

        let mut calls = 0usize;
        let mut saw_dir_created = false;
        let res = create_temp_dir_in_with(parent_fd, canon_parent.clone(), "tmp", |fd, data| {
            calls += 1;
            if calls == 1 {
                assert_eq!(data, LEASE_CREATING_HEADER.as_bytes());
                write_all_fd(fd, data)
            } else {
                // Verify `mkdirat` actually ran before the failing active-line write.
                saw_dir_created = fs::read_dir(&canon_parent)
                    .unwrap()
                    .flatten()
                    .any(|e| e.file_type().is_ok_and(|t| t.is_dir()));
                Err(LenrekError::Io(
                    "injected post-mkdir lease write failure".into(),
                ))
            }
        });

        assert!(saw_dir_created, "hook must fire strictly after mkdirat");
        assert!(
            matches!(res, Err(LenrekError::Io(ref m)) if m == "injected post-mkdir lease write failure"),
            "unexpected result: {:?}",
            res.err()
        );
        let remnants: Vec<_> = fs::read_dir(&base)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert!(
            remnants.is_empty(),
            "post-mkdir error must leave 0 remnants (dir + lease removed), found: {remnants:?}"
        );
    }

    #[test]
    fn node0b_sandbox_exec_config_defaults_and_build_confined() {
        let def = SandboxExecConfig::default();
        assert_eq!(def.exec_arg, "__exec");
        assert_eq!(def.init_arg, "__exec-init");
        assert!(!def.ro_bind_protected);
        assert!(def.actor_read_allow.is_empty());
        assert!(!def.actor_allow_network);
        assert!(def.actor_rw_allow.is_empty());
        assert!(def.ro_bind_from_live.is_empty());

        let law = LawConfig {
            timeout_secs: 45,
            protect: vec![
                "tests".into(),
                "tests/sub".into(),
                "docs/adr".into(),
                "LAW.md".into(),
            ],
            read_allow: vec!["/probe/ro".into()],
            rw_allow: vec!["/probe/rw".into()],
            env_allow: vec!["PROBE_SECRET".into()],
            ..LawConfig::default()
        };
        let cfg = SandboxExecConfig {
            exec_arg: "--internal-exec".into(),
            init_arg: "--internal-init".into(),
            ro_bind_protected: true,
            actor_read_allow: vec![PathBuf::from("/opt/toolchain")],
            actor_allow_network: true,
            actor_rw_allow: vec![PathBuf::from("/opt/cache")],
            ro_bind_from_live: vec![".git".into(), ".git/hooks".into(), "node_modules".into()],
        };
        let argv = vec!["echo".into(), "hi".into()];
        let actor_spec = ConfinedSpec {
            ws_path: Path::new("/tmp/w"),
            w_prime: Path::new("/tmp/wp"),
            run_tmp: Path::new("/tmp/rt"),
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &cfg,
            timeout_secs: Some(30),
        };
        let cmd = build_confined(&actor_spec, ConfinedIo::Inherit).unwrap();
        assert_eq!(cmd.get_program(), OsStr::new("/proc/self/exe"));
        let args: Vec<&str> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
        assert_eq!(args[0], "--internal-exec");
        assert!(
            args.windows(2)
                .any(|w| w == ["--init-arg", "--internal-init"])
        );
        assert!(args.windows(2).any(|w| w == ["--timeout", "30"]));
        assert!(args.windows(2).any(|w| w == ["--ro-bind", "lenrek.toml"]));
        assert!(args.windows(2).any(|w| w == ["--ro-bind", "LAW.md"]));
        assert!(args.windows(2).any(|w| w == ["--ro-bind", "tests"]));
        assert!(args.windows(2).any(|w| w == ["--ro-bind", "docs/adr"]));
        assert!(
            !args.windows(2).any(|w| w == ["--ro-bind", "tests/sub"]),
            "nested protected descendant should be covered by `tests`"
        );
        assert!(args.windows(2).any(|w| w == ["--ro-live", ".git"]));
        assert!(args.windows(2).any(|w| w == ["--ro-live", "node_modules"]));
        assert!(
            !args.windows(2).any(|w| w == ["--ro-live", ".git/hooks"]),
            "nested ro_bind_from_live descendant should be deduplicated under `.git`"
        );
        assert!(
            args.windows(2)
                .any(|w| w == ["--actor-read", "/opt/toolchain"])
        );
        assert!(args.windows(2).any(|w| w == ["--actor-rw", "/opt/cache"]));
        assert!(args.contains(&"--actor-net"));
        assert!(
            !args.contains(&"--read"),
            "actor must never inherit probe read_allow"
        );
        assert!(
            !args.contains(&"--rw"),
            "actor must never inherit probe rw_allow"
        );

        // Probe builds cleanly with probe-only config and rejects all actor/ro-bind fields fail-closed.
        let probe_cfg = SandboxExecConfig {
            exec_arg: "--internal-exec".into(),
            init_arg: "--internal-init".into(),
            ..SandboxExecConfig::default()
        };
        let pcmd = build_confined(
            &ConfinedSpec {
                profile: Profile::Probe,
                timeout_secs: None,
                exec_cfg: &probe_cfg,
                ..actor_spec
            },
            ConfinedIo::Inherit,
        )
        .unwrap();
        let pargs: Vec<&str> = pcmd.get_args().map(|a| a.to_str().unwrap()).collect();
        assert!(pargs.windows(2).any(|w| w == ["--timeout", "45"]));
        assert!(pargs.windows(2).any(|w| w == ["--read", "/probe/ro"]));
        assert!(pargs.windows(2).any(|w| w == ["--rw", "/probe/rw"]));
        assert!(!pargs.contains(&"--ro-bind"));
        assert!(!pargs.contains(&"--ro-live"));
        assert!(!pargs.contains(&"--actor-read"));
        assert!(!pargs.contains(&"--actor-rw"));
        assert!(!pargs.contains(&"--actor-net"));

        for bad_probe_cfg in [
            SandboxExecConfig {
                ro_bind_protected: true,
                ..SandboxExecConfig::default()
            },
            SandboxExecConfig {
                actor_read_allow: vec![PathBuf::from("/opt/toolchain")],
                ..SandboxExecConfig::default()
            },
            SandboxExecConfig {
                actor_allow_network: true,
                ..SandboxExecConfig::default()
            },
            SandboxExecConfig {
                actor_rw_allow: vec![PathBuf::from("/opt/cache")],
                ..SandboxExecConfig::default()
            },
            SandboxExecConfig {
                ro_bind_from_live: vec![".git".into()],
                ..SandboxExecConfig::default()
            },
        ] {
            let err = build_confined(
                &ConfinedSpec {
                    profile: Profile::Probe,
                    exec_cfg: &bad_probe_cfg,
                    ..actor_spec
                },
                ConfinedIo::Inherit,
            )
            .unwrap_err();
            assert!(
                matches!(err, LenrekError::Invalid(_)),
                "Probe should return Invalid for {bad_probe_cfg:?}, got {err:?}"
            );
        }

        // ActorHost allows ro_bind_protected + ro_bind_from_live, and rejects actor-read/rw/net.
        let host_cfg = SandboxExecConfig {
            ro_bind_protected: true,
            ro_bind_from_live: vec![".git".into()],
            ..SandboxExecConfig::default()
        };
        let hcmd = build_confined(
            &ConfinedSpec {
                profile: Profile::ActorHost,
                exec_cfg: &host_cfg,
                ..actor_spec
            },
            ConfinedIo::Inherit,
        )
        .unwrap();
        let hargs: Vec<&str> = hcmd.get_args().map(|a| a.to_str().unwrap()).collect();
        assert!(hargs.windows(2).any(|w| w == ["--ro-bind", "lenrek.toml"]));
        assert!(hargs.windows(2).any(|w| w == ["--ro-live", ".git"]));
        assert!(!hargs.contains(&"--read"));
        assert!(!hargs.contains(&"--rw"));
        assert!(!hargs.contains(&"--actor-read"));
        assert!(!hargs.contains(&"--actor-rw"));
        assert!(!hargs.contains(&"--actor-net"));

        for bad_host_cfg in [
            SandboxExecConfig {
                actor_read_allow: vec![PathBuf::from("/opt/toolchain")],
                ..SandboxExecConfig::default()
            },
            SandboxExecConfig {
                actor_rw_allow: vec![PathBuf::from("/opt/cache")],
                ..SandboxExecConfig::default()
            },
            SandboxExecConfig {
                actor_allow_network: true,
                ..SandboxExecConfig::default()
            },
        ] {
            let err = build_confined(
                &ConfinedSpec {
                    profile: Profile::ActorHost,
                    exec_cfg: &bad_host_cfg,
                    ..actor_spec
                },
                ConfinedIo::Inherit,
            )
            .unwrap_err();
            assert!(
                matches!(err, LenrekError::Invalid(_)),
                "ActorHost should return Invalid for {bad_host_cfg:?}, got {err:?}"
            );
        }

        // Invalid ro_bind_from_live rejected on Actor and ActorHost.
        for bad_ro_live in [
            ".lenrek",
            ".lenrek/objects",
            "lenrek.toml",
            "lenrek.toml/sub",
            "tests",
            "tests/unit.rs",
            "docs",
            "docs/adr",
            "docs/adr/0001.md",
            "../escape",
            "/etc/passwd",
            "",
        ] {
            let bad_live_cfg = SandboxExecConfig {
                ro_bind_protected: true,
                ro_bind_from_live: vec![bad_ro_live.into()],
                ..SandboxExecConfig::default()
            };
            for prof in [Profile::Actor, Profile::ActorHost] {
                let err = build_confined(
                    &ConfinedSpec {
                        profile: prof,
                        exec_cfg: &bad_live_cfg,
                        ..actor_spec
                    },
                    ConfinedIo::Inherit,
                )
                .unwrap_err();
                assert!(
                    matches!(err, LenrekError::Invalid(_)),
                    "{prof:?} should reject ro_bind_from_live `{bad_ro_live}`, got {err:?}"
                );
            }
        }

        // Invalid exec_arg / init_arg rejected cleanly.
        for bad in ["", "--", "a\0b"] {
            let mut bad_cfg = cfg.clone();
            bad_cfg.exec_arg = bad.into();
            assert!(
                build_confined(
                    &ConfinedSpec {
                        exec_cfg: &bad_cfg,
                        ..actor_spec
                    },
                    ConfinedIo::Inherit,
                )
                .is_err()
            );
            let mut bad_init = cfg.clone();
            bad_init.init_arg = bad.into();
            assert!(
                build_confined(
                    &ConfinedSpec {
                        exec_cfg: &bad_init,
                        ..actor_spec
                    },
                    ConfinedIo::Inherit,
                )
                .is_err()
            );
        }
    }

    #[test]
    fn node0b_wait_with_timeout_extreme_durations_no_panic() {
        for timeout in [
            Some(Duration::from_secs(i64::MAX as u64)),
            Some(Duration::MAX),
            None,
        ] {
            let mut child = Command::new("true").spawn().unwrap();
            let (st, timed_out) = wait_with_timeout(&mut child, timeout).unwrap();
            assert!(!timed_out);
            assert_eq!(st.code(), Some(0));
        }
    }

    #[test]
    fn node0b_open_allowlist_labeled_reports_actor_read_and_rw_allow() {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let ws = root.join("ws");
        fs::create_dir_all(&ws).unwrap();
        let err = open_allowlist_labeled(
            &ws,
            &["relative/path".to_string()],
            "actor_read_allow",
            &[],
            "actor_rw_allow",
        )
        .err()
        .expect("relative actor_read_allow entry must fail");
        assert!(
            matches!(err, LenrekError::Invalid(ref m) if m.contains("actor_read_allow")),
            "expected actor_read_allow label in error, got: {err:?}"
        );

        let err_rw = open_allowlist_labeled(
            &ws,
            &[],
            "actor_read_allow",
            &["relative/path".to_string()],
            "actor_rw_allow",
        )
        .err()
        .expect("relative actor_rw_allow entry must fail");
        assert!(
            matches!(err_rw, LenrekError::Invalid(ref m) if m.contains("actor_rw_allow")),
            "expected actor_rw_allow label in error, got: {err_rw:?}"
        );
    }

    #[test]
    fn node0b_parse_exec_args_backward_compat_and_profile_isolation() {
        let minimal: Vec<String> = [
            "--profile",
            "actor",
            "--w-live",
            "/tmp/w",
            "--run-tmp",
            "/tmp/rt",
            "--",
            "true",
        ]
        .into_iter()
        .map(str::to_string)
        .collect();
        let ea = parse_exec_args(&minimal).unwrap();
        assert_eq!(ea.init_arg, "__exec-init");
        assert_eq!(ea.alive_fd, None);
        assert!(ea.ro_bind.is_empty());
        assert!(ea.ro_live.is_empty());
        assert!(ea.actor_read_allow.is_empty());
        assert!(ea.actor_rw_allow.is_empty());
        assert!(!ea.actor_allow_network);

        // Valid Actor with all actor flags and ActorHost with ro-bind + ro-live.
        let actor_full: Vec<String> = [
            "--profile",
            "actor",
            "--w-live",
            "/tmp/w",
            "--run-tmp",
            "/tmp/rt",
            "--actor-net",
            "--actor-read",
            "/opt/ro",
            "--actor-rw",
            "/opt/rw",
            "--ro-bind",
            "docs/adr",
            "--ro-live",
            ".git",
            "--ro-live",
            ".git/objects",
            "--",
            "true",
        ]
        .into_iter()
        .map(str::to_string)
        .collect();
        let ea_full = parse_exec_args(&actor_full).unwrap();
        assert!(ea_full.actor_allow_network);
        assert_eq!(ea_full.actor_read_allow, vec!["/opt/ro"]);
        assert_eq!(ea_full.actor_rw_allow, vec!["/opt/rw"]);
        assert_eq!(ea_full.ro_bind, vec!["docs/adr"]);
        assert_eq!(ea_full.ro_live, vec![".git"]);

        let host_ro: Vec<String> = [
            "--profile",
            "actor-host",
            "--w-live",
            "/tmp/w",
            "--run-tmp",
            "/tmp/rt",
            "--ro-bind",
            "lenrek.toml",
            "--ro-live",
            ".git",
            "--",
            "true",
        ]
        .into_iter()
        .map(str::to_string)
        .collect();
        let ea_host = parse_exec_args(&host_ro).unwrap();
        assert_eq!(ea_host.prof, Profile::ActorHost);
        assert_eq!(ea_host.ro_bind, vec!["lenrek.toml"]);
        assert_eq!(ea_host.ro_live, vec![".git"]);

        // Reject forbidden flags per profile and invalid/overlapping --ro-live.
        for bad_args in [
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--rw",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--read",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "probe",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--ro-bind",
                "lenrek.toml",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "probe",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--ro-live",
                ".git",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "probe",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--actor-read",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "probe",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--actor-rw",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "probe",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--actor-net",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor-host",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--read",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor-host",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--rw",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor-host",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--actor-read",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor-host",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--actor-rw",
                "/tmp/host",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor-host",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--actor-net",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--ro-live",
                ".lenrek",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--ro-live",
                "lenrek.toml",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--ro-bind",
                "docs/adr",
                "--ro-live",
                "docs",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor-host",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--ro-bind",
                "docs/adr",
                "--ro-live",
                "docs/adr/0001.md",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--alive-fd",
                "-1",
                "--",
                "true",
            ],
            vec![
                "--profile",
                "actor",
                "--w-live",
                "/tmp/w",
                "--run-tmp",
                "/tmp/rt",
                "--alive-fd",
                "notanint",
                "--",
                "true",
            ],
        ] {
            let owned: Vec<String> = bad_args.into_iter().map(str::to_string).collect();
            assert!(
                parse_exec_args(&owned).is_none(),
                "expected rejection for {owned:?}"
            );
        }
    }

    #[test]
    fn node0b_stream_accumulator_16k_head_tail_boundaries() {
        // 0 bytes
        let empty = StreamAccumulator::new().finish();
        assert_eq!(empty.total_bytes, 0);
        assert!(!empty.truncated);
        assert!(empty.combined_bytes().is_empty());

        // Exact 16 KiB
        let exact_head: Vec<u8> = (0..CAPTURE_HEAD_BYTES).map(|i| (i % 251) as u8).collect();
        let mut acc = StreamAccumulator::new();
        acc.push(&exact_head);
        let s16 = acc.finish();
        assert_eq!(s16.total_bytes, CAPTURE_HEAD_BYTES as u64);
        assert!(!s16.truncated);
        assert_eq!(s16.head, exact_head);
        assert!(s16.tail.is_empty());

        // Exact 32 KiB (16 KiB head + 16 KiB tail, zero bytes lost)
        let exact_32k: Vec<u8> = (0..CAPTURE_HEAD_BYTES + CAPTURE_TAIL_BYTES)
            .map(|i| (i % 251) as u8)
            .collect();
        let mut acc = StreamAccumulator::new();
        acc.push(&exact_32k);
        let s32 = acc.finish();
        assert_eq!(
            s32.total_bytes,
            (CAPTURE_HEAD_BYTES + CAPTURE_TAIL_BYTES) as u64
        );
        assert!(!s32.truncated);
        assert_eq!(s32.combined_bytes(), exact_32k);

        // 32 KiB + 1 byte -> truncated == true, head and tail exact
        let mut over_32k = exact_32k.clone();
        over_32k.push(b'Z');
        let mut acc = StreamAccumulator::new();
        acc.push(&over_32k);
        let s_over = acc.finish();
        assert!(s_over.truncated);
        assert_eq!(s_over.total_bytes, over_32k.len() as u64);
        assert_eq!(s_over.head, over_32k[..CAPTURE_HEAD_BYTES]);
        assert_eq!(s_over.tail, over_32k[over_32k.len() - CAPTURE_TAIL_BYTES..]);
        assert!(s_over.to_lossy_string().contains("(1 bytes omitted)"));

        // Multi-chunk 250_000 bytes with irregular chunk sizes
        let big: Vec<u8> = (0..250_000).map(|i| b'A' + (i % 26) as u8).collect();
        let mut acc = StreamAccumulator::new();
        let mut off = 0;
        for step in [1usize, 13, 4096, 40_000, 7, 100_000, 200_000] {
            if off >= big.len() {
                break;
            }
            let end = (off + step).min(big.len());
            acc.push(&big[off..end]);
            off = end;
        }
        let s_big = acc.finish();
        assert!(s_big.truncated);
        assert_eq!(s_big.total_bytes, 250_000);
        assert_eq!(s_big.head, big[..CAPTURE_HEAD_BYTES]);
        assert_eq!(s_big.tail, big[big.len() - CAPTURE_TAIL_BYTES..]);
    }

    #[test]
    fn node0b_statvfs_mount_flags_mapping() {
        let f = StatVfsMountFlags::RDONLY
            | StatVfsMountFlags::NOSUID
            | StatVfsMountFlags::NODEV
            | StatVfsMountFlags::NOEXEC
            | StatVfsMountFlags::NOATIME
            | StatVfsMountFlags::NODIRATIME
            | StatVfsMountFlags::RELATIME;
        let m = statvfs_to_mount_flags(f);
        assert!(m.contains(MountFlags::RDONLY));
        assert!(m.contains(MountFlags::NOSUID));
        assert!(m.contains(MountFlags::NODEV));
        assert!(m.contains(MountFlags::NOEXEC));
        assert!(m.contains(MountFlags::NOATIME));
        assert!(m.contains(MountFlags::NODIRATIME));
        assert!(m.contains(MountFlags::RELATIME));
    }

    #[test]
    fn node0b_scrubbed_env_gates_law_env_allow_by_profile() {
        let mut extra_key = None;
        for (k, _) in std::env::vars() {
            if !["PATH", "HOME", "USER", "LOGNAME", "LANG", "TERM", "TZ"].contains(&k.as_str())
                && !k.starts_with("LC_")
            {
                extra_key = Some(k);
                break;
            }
        }
        if let Some(k) = extra_key {
            let law = LawConfig {
                env_allow: vec![k.clone()],
                ..LawConfig::default()
            };
            let actor_env = scrubbed_env(&law, false);
            assert!(
                !actor_env.iter().any(|(ek, _)| ek == &k),
                "actor env leaked law.env_allow key {k}"
            );
            let probe_env = scrubbed_env(&law, true);
            assert!(
                probe_env.iter().any(|(ek, _)| ek == &k),
                "probe env missing allowed key {k}"
            );
        }
    }
}
