use crate::fs::{
    BlobSource, LEASE_CREATING_HEADER, SafeDir, lease_file_name, materialize_tree,
    reap_dead_leased_dirs_in, remove_tree_force_in, write_all_fd,
};
use crate::kernel::{
    AuthorizedLaw, LawConfig, LenrekError, Metrics, Result, STORE_DIR, Tree, compute_energy,
};
use landlock::{
    ABI, Access, AccessFs, CompatLevel, Compatible, PathBeneath, PathFd, Ruleset, RulesetAttr,
    RulesetCreated, RulesetCreatedAttr, RulesetStatus,
};
use rustix::fd::OwnedFd;
use rustix::fs::{
    AtFlags, FileType, FlockOperation, Mode, OFlags, ResolveFlags, flock, fstat, mkdirat, open,
    openat, openat2, statat, unlinkat,
};
use rustix::io::Errno;
use rustix::mount::{MountPropagationFlags, mount_bind, mount_change};
use rustix::process::{Signal, getgid, getppid, getuid, set_parent_process_death_signal, setsid};
use rustix::thread::{UnshareFlags, set_no_new_privs};
use std::collections::BTreeSet;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static SEQ: AtomicU64 = AtomicU64::new(1);
const MAX_TAIL_BYTES: usize = 4096;
const MAX_STATUS_ERR_BYTES: usize = 2048;
const MAX_STATUS_READ_BYTES: u64 = 4096;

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

fn open_probe_allowlist_with_home(
    w_live: &Path,
    read_allow: &[String],
    rw_allow: &[String],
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
        "read_allow",
        home,
    )?;
    let rw = open_allow_entries(
        &root_fd,
        &canon_w_live,
        w_live_id,
        rw_allow,
        "rw_allow",
        home,
    )?;
    Ok(OpenedAllowlist { read, rw })
}

fn open_probe_allowlist(
    w_live: &Path,
    read_allow: &[String],
    rw_allow: &[String],
) -> Result<OpenedAllowlist> {
    let home = std::env::var_os("HOME");
    open_probe_allowlist_with_home(w_live, read_allow, rw_allow, home.as_deref())
}

// Strictly for hardcoded OS runtime `sys_ro` paths (which legitimately traverse distro symlinks).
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

fn apply_landlock(
    w_live: &Path,
    run_tmp: &Path,
    read_allow: &[String],
    rw_allow: &[String],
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
    let allow = open_probe_allowlist(w_live, read_allow, rw_allow)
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
    status_stdin: bool,
    read_allow: Vec<String>,
    rw_allow: Vec<String>,
    prog: &'a String,
    argv: &'a [String],
}

fn parse_exec_args(args: &[String]) -> Option<ExecArgs<'_>> {
    let (mut prof, mut w_live, mut w_prime, mut run_tmp, mut timeout_secs, mut ppid) =
        (None, None, None, None, 120u64, None);
    let (mut status_stdin, mut read_allow, mut rw_allow, mut i) =
        (false, Vec::new(), Vec::new(), 0);
    while i < args.len() {
        match args[i].as_str() {
            "--profile" => {
                i += 1;
                prof = args.get(i).and_then(|s| Profile::from_str(s));
            }
            "--w-live" => {
                i += 1;
                w_live = args.get(i).map(PathBuf::from);
            }
            "--w-prime" => {
                i += 1;
                w_prime = args.get(i).map(PathBuf::from);
            }
            "--run-tmp" => {
                i += 1;
                run_tmp = args.get(i).map(PathBuf::from);
            }
            "--timeout" => {
                i += 1;
                timeout_secs = args.get(i).and_then(|s| s.parse().ok()).unwrap_or(120);
            }
            "--ppid" => {
                i += 1;
                ppid = args.get(i).and_then(|s| s.parse().ok());
            }
            "--status-stdin" => {
                status_stdin = true;
            }
            "--read" => {
                i += 1;
                if let Some(s) = args.get(i) {
                    read_allow.push(s.clone());
                }
            }
            "--rw" => {
                i += 1;
                if let Some(s) = args.get(i) {
                    rw_allow.push(s.clone());
                }
            }
            "--" => {
                i += 1;
                break;
            }
            _ => break,
        }
        i += 1;
    }
    Some(ExecArgs {
        prof: prof?,
        w_live: w_live?,
        w_prime,
        run_tmp: run_tmp?,
        timeout_secs,
        ppid,
        status_stdin,
        read_allow,
        rw_allow,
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

pub fn exec_child(args: &[String]) -> i32 {
    let Some(ea) = parse_exec_args(args) else {
        eprintln!("__exec: missing required arguments");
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

    let setup_and_spawn = |status_w: &mut Option<OwnedFd>| -> std::io::Result<std::process::Child> {
        set_parent_process_death_signal(Some(Signal::KILL))?;
        if let Some(expected) = ea.ppid
            && getppid().map(|p| p.as_raw_nonzero().get() as u32) != Some(expected)
        {
            return Err(std::io::Error::other("parent exited before sandbox setup"));
        }
        let w_live = fs::canonicalize(&ea.w_live)?;
        let w_prime = fs::canonicalize(&w_prime)?;
        let run_tmp = fs::canonicalize(&ea.run_tmp)?;
        // Drop live W dentry ref before bind-mount!
        std::env::set_current_dir("/")?;
        let (uid, gid) = (getuid().as_raw(), getgid().as_raw());
        let mut flags = UnshareFlags::NEWUSER | UnshareFlags::NEWNS;
        if ea.prof != Profile::ActorHost {
            flags |= UnshareFlags::NEWNET | UnshareFlags::NEWPID | UnshareFlags::NEWIPC;
        }
        #[allow(deprecated)]
        rustix::thread::unshare(flags)?;
        fs::write("/proc/self/setgroups", "deny")?;
        fs::write("/proc/self/uid_map", format!("{uid} {uid} 1\n"))?;
        fs::write("/proc/self/gid_map", format!("{gid} {gid} 1\n"))?;
        mount_change(
            "/",
            MountPropagationFlags::REC | MountPropagationFlags::PRIVATE,
        )?;
        mount_bind(&w_prime, &w_live)?;
        std::env::set_current_dir(&w_live)?;

        if ea.prof == Profile::ActorHost {
            set_no_new_privs(true)?;
            let err = Command::new(ea.prog)
                .args(ea.argv)
                .current_dir(&w_live)
                .env("TMPDIR", &run_tmp)
                .env("PWD", &w_live)
                .exec();
            return Err(err);
        }

        // Spawn PID 1 inside the newly unshared PID namespace via /proc/self/exe (survives w_live eclipse).
        let mut cmd = Command::new("/proc/self/exe");
        cmd.arg("__exec-init")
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
        if let Some(sw) = status_w.as_ref() {
            cmd.arg("--status-stdin")
                .stdin(Stdio::from(sw.try_clone()?));
        }
        cmd.arg("--").arg(ea.prog).args(ea.argv);
        let pid1 = cmd.spawn()?;
        drop(cmd);
        // Spawn succeeded: __exec-init now exclusively owns status reporting.
        *status_w = None;
        Ok(pid1)
    };

    let mut pid1 = match setup_and_spawn(&mut status_w) {
        Ok(child) => child,
        Err(e) => {
            let msg = e.to_string();
            write_status_error(status_w.take(), &msg);
            eprintln!("sandbox __exec error: {msg}");
            return 2;
        }
    };
    drop(status_w);

    match wait_with_timeout(&mut pid1, Duration::from_secs(ea.timeout_secs.max(1))) {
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
        eprintln!("__exec-init: missing required arguments");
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

    let setup = || -> std::io::Result<()> {
        set_parent_process_death_signal(Some(Signal::KILL))?;
        // New session/pgid inside the PID namespace detaches inherited host PGID so kill(0) cannot signal host processes.
        setsid()?;
        set_no_new_privs(true)?;
        if ea.prof != Profile::ActorHost {
            apply_landlock(&ea.w_live, &ea.run_tmp, &ea.read_allow, &ea.rw_allow)?;
        }
        Ok(())
    };
    if let Err(e) = setup() {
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

fn build_confined(
    w_live: &Path,
    w_prime: &Path,
    run_tmp: &Path,
    prof: Profile,
    law: &LawConfig,
    argv: &[String],
    probe_io: Option<(&File, std::io::PipeWriter)>,
) -> Result<Command> {
    let exe = std::env::current_exe()?;
    let mut cmd = Command::new(exe);
    cmd.arg("__exec")
        .arg("--profile")
        .arg(prof.as_str())
        .arg("--w-live")
        .arg(w_live)
        .arg("--w-prime")
        .arg(w_prime)
        .arg("--run-tmp")
        .arg(run_tmp)
        .arg("--timeout")
        .arg(law.timeout_secs.max(1).to_string())
        .arg("--ppid")
        .arg(std::process::id().to_string());
    if prof == Profile::Probe {
        for rp in &law.read_allow {
            cmd.arg("--read").arg(rp);
        }
        for rw in &law.rw_allow {
            cmd.arg("--rw").arg(rw);
        }
    }
    if probe_io.is_some() {
        cmd.arg("--status-stdin");
    }
    cmd.arg("--").args(argv);
    if prof != Profile::ActorHost {
        cmd.env_clear()
            .envs(scrubbed_env(law, prof == Profile::Probe));
    }
    if let Some((f, sw)) = probe_io {
        cmd.stdin(Stdio::from(sw))
            .stdout(Stdio::from(f.try_clone()?))
            .stderr(Stdio::from(f.try_clone()?));
    }
    Ok(cmd)
}

fn wait_with_timeout(
    child: &mut std::process::Child,
    timeout: Duration,
) -> std::io::Result<(ExitStatus, bool)> {
    let start = Instant::now();
    loop {
        if let Some(st) = child.try_wait()? {
            return Ok((st, false));
        }
        if start.elapsed() >= timeout {
            // Child is PID 1 in its CLONE_NEWPID namespace: killing PID 1 atomically SIGKILLs all descendants.
            let _ = child.kill();
            return Ok((child.wait()?, true));
        }
        std::thread::sleep(Duration::from_millis(15));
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
    let st = build_confined(&w_live, w_prime, &run_tmp.path, prof, law, argv, None)?.status()?;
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

fn read_file_tail(mut f: File) -> String {
    let len = f.metadata().map(|m| m.len()).unwrap_or(0);
    let skip = len.saturating_sub(MAX_TAIL_BYTES as u64);
    let _ = f.seek(SeekFrom::Start(skip));
    let mut buf = Vec::with_capacity(MAX_TAIL_BYTES);
    let _ = f.read_to_end(&mut buf);
    String::from_utf8_lossy(&buf).into_owned()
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

pub fn run_probes(
    ws_path: &Path,
    src: &BlobSource<'_>,
    tree: &Tree,
    auth: &AuthorizedLaw,
    has_store: bool,
) -> Result<ProbeReport> {
    let spec = auth.spec();
    let w_live = fs::canonicalize(ws_path)?;
    let _ = open_probe_allowlist(&w_live, &spec.law.read_allow, &spec.law.rw_allow)?;
    let mut passed_set = BTreeSet::new();
    let mut outcomes = Vec::with_capacity(spec.invariant.len());

    for inv in &spec.invariant {
        let shadow = new_work_shadow(ws_path, has_store)?;
        let shadow_dir = SafeDir::open_root(&shadow.path)?;
        materialize_tree(src, tree, &shadow_dir)?;
        if matches!(src, BlobSource::Dir(_)) && shadow_dir.scan_tree(&spec.law)? != *tree {
            return Err(LenrekError::Tampered(
                "workspace modified concurrently during shadow materialization".into(),
            ));
        }
        let run_tmp = new_run_tmp(ws_path)?;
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
        let mut cmd = build_confined(
            &w_live,
            &shadow.path,
            &run_tmp.path,
            Profile::Probe,
            &spec.law,
            &inv.cmd,
            Some((&log_f, status_w)),
        )?;
        let mut child = cmd.spawn()?;
        // Drop `Command` immediately so parent's copy of `status_w` closes before reading `status_r`.
        drop(cmd);
        let st = child.wait()?;
        let mut status_buf = Vec::new();
        (&mut status_r)
            .take(MAX_STATUS_READ_BYTES)
            .read_to_end(&mut status_buf)?;
        if status_buf != b"R" {
            let detail = if let Some(msg) = status_buf.strip_prefix(b"E") {
                String::from_utf8_lossy(msg).trim().to_string()
            } else if status_buf.is_empty() {
                format!("sandbox child terminated before exec ({st})")
            } else {
                format!(
                    "unexpected sandbox status ({:?}, {st})",
                    String::from_utf8_lossy(&status_buf)
                )
            };
            return Err(LenrekError::Io(format!("sandbox setup failed: {detail}")));
        }
        let tail = read_file_tail(log_f);
        let ok = st.success();
        if ok {
            passed_set.insert(inv.name.clone());
        }
        outcomes.push(ProbeOutcome {
            name: inv.name.clone(),
            weight: inv.weight,
            passed: ok,
            exit_code: st.code().unwrap_or(1),
            tail,
        });
    }

    let metrics = compute_energy(spec, &passed_set)?;
    Ok(ProbeReport { metrics, outcomes })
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
}
