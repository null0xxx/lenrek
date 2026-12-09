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
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static SEQ: AtomicU64 = AtomicU64::new(1);
const MAX_TAIL_BYTES: usize = 4096;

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

fn external_base_dir(ws: &Path) -> Result<(OwnedFd, PathBuf)> {
    let root = external_base_path();
    let (fd, canon_root) = open_private_0700_dir(&root)?;
    let canon_ws = fs::canonicalize(ws)?;
    if canon_root.starts_with(&canon_ws) || canon_ws.starts_with(&canon_root) {
        return Err(LenrekError::Invalid(
            "external sandbox base overlaps workspace".into(),
        ));
    }
    Ok((fd, canon_root))
}

/// Reap crashed leased `work-*`/`tmp-*` directories in an already-existing verified external base
/// without creating the base directory or touching `.lenrek/`.
pub fn reap_external_base_if_exists(ws: &Path) {
    let root = external_base_path();
    let Ok((fd, canon_root)) = verify_private_0700_dir_fd(&root) else {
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

fn create_temp_dir_in(
    parent_fd: OwnedFd,
    canon_parent: PathBuf,
    prefix: &str,
) -> Result<TempDirGuard> {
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
        if let Err(e) = write_all_fd(&lease_fd, LEASE_CREATING_HEADER.as_bytes()) {
            let _ = unlinkat(&parent_fd, &lease_name, AtFlags::empty());
            return Err(e);
        }

        // 4. Create the owned temp directory while holding `LOCK_EX` on the sibling lease.
        match mkdirat(&parent_fd, &name, Mode::from_bits_truncate(0o700)) {
            Ok(()) => {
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
                write_all_fd(&lease_fd, active_line.as_bytes())?;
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

fn expand_tilde(raw: &str) -> PathBuf {
    if let Some(rest) = raw.strip_prefix("~/")
        && let Some(home) = std::env::var_os("HOME")
    {
        return PathBuf::from(home).join(rest);
    }
    PathBuf::from(raw)
}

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
    for p in sys_ro
        .into_iter()
        .map(PathBuf::from)
        .chain(read_allow.iter().map(|s| expand_tilde(s)))
    {
        rs = add_landlock_opt(rs, &p, ro_dir, ro_file)?;
    }
    for p in rw_allow.iter().map(|s| expand_tilde(s)) {
        rs = add_landlock_opt(rs, &p, rw_dir, rw_file)?;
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
    read_allow: Vec<String>,
    rw_allow: Vec<String>,
    prog: &'a String,
    argv: &'a [String],
}

fn parse_exec_args(args: &[String]) -> Option<ExecArgs<'_>> {
    let (mut prof, mut w_live, mut w_prime, mut run_tmp, mut timeout_secs, mut ppid) =
        (None, None, None, None, 120u64, None);
    let (mut read_allow, mut rw_allow, mut i) = (Vec::new(), Vec::new(), 0);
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
        read_allow,
        rw_allow,
        prog: args.get(i)?,
        argv: &args[i + 1..],
    })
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

    let step = || -> std::io::Result<i32> {
        set_parent_process_death_signal(Some(Signal::KILL))?;
        if let Some(expected) = ea.ppid
            && getppid().map(|p| p.as_raw_nonzero().get() as u32) != Some(expected)
        {
            return Ok(128 + 9);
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
        cmd.arg("--").arg(ea.prog).args(ea.argv);
        let mut pid1 = cmd.spawn()?;
        let (st, timed_out) =
            wait_with_timeout(&mut pid1, Duration::from_secs(ea.timeout_secs.max(1)))?;
        if timed_out {
            return Ok(124);
        }
        Ok(st.code().unwrap_or(1))
    };

    match step() {
        Ok(code) => code,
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
    let step = || -> std::io::Result<()> {
        set_parent_process_death_signal(Some(Signal::KILL))?;
        // New session/pgid inside the PID namespace detaches inherited host PGID so kill(0) cannot signal host processes.
        let _ = setsid();
        set_no_new_privs(true)?;
        if ea.prof != Profile::ActorHost {
            apply_landlock(&ea.w_live, &ea.run_tmp, &ea.read_allow, &ea.rw_allow)?;
        }
        let err = Command::new(ea.prog)
            .args(ea.argv)
            .current_dir(&ea.w_live)
            .env("TMPDIR", &ea.run_tmp)
            .env("PWD", &ea.w_live)
            .exec();
        Err(err)
    };
    if let Err(e) = step() {
        eprintln!("sandbox __exec-init error: {e}");
        return 2;
    }
    127
}

fn build_confined(
    w_live: &Path,
    w_prime: &Path,
    run_tmp: &Path,
    prof: Profile,
    law: &LawConfig,
    argv: &[String],
    probe_log: Option<&File>,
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
    cmd.arg("--").args(argv);
    if prof != Profile::ActorHost {
        cmd.env_clear()
            .envs(scrubbed_env(law, prof == Profile::Probe));
    }
    if let Some(f) = probe_log {
        cmd.stdin(Stdio::null())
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
        let st = build_confined(
            &w_live,
            &shadow.path,
            &run_tmp.path,
            Profile::Probe,
            &spec.law,
            &inv.cmd,
            Some(&log_f),
        )?
        .status()?;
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
