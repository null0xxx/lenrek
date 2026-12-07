use crate::fs::{BlobSource, SafeDir, materialize_tree};
use crate::kernel::{AuthorizedLaw, LenrekError, Metrics, Result, STORE_DIR, Tree, compute_energy};
use landlock::{
    ABI, Access, AccessFs, CompatLevel, Compatible, PathBeneath, PathFd, Ruleset, RulesetAttr,
    RulesetCreatedAttr, RulesetStatus,
};
use rustix::mount::{MountPropagationFlags, mount_bind, mount_change};
use rustix::process::{Signal, getgid, getuid, kill_process_group, setsid};
use rustix::thread::{UnshareFlags, set_no_new_privs};
use std::collections::{BTreeSet, VecDeque};
use std::fs;
use std::io::{ErrorKind, Read};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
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

pub struct TempDirGuard {
    pub path: PathBuf,
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn ensure_private_0700(dir: &Path) -> Result<()> {
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)?;
    let meta = fs::symlink_metadata(dir)?;
    let uid = getuid().as_raw();
    if meta.file_type().is_symlink()
        || !meta.is_dir()
        || meta.uid() != uid
        || (meta.permissions().mode() & 0o077) != 0
    {
        return Err(LenrekError::Invalid(format!(
            "unsafe temp dir {}",
            dir.display()
        )));
    }
    Ok(())
}

fn external_base(ws: &Path) -> Result<PathBuf> {
    let uid = getuid().as_raw();
    let root = if let Some(rt) = std::env::var_os("XDG_RUNTIME_DIR").filter(|v| !v.is_empty()) {
        PathBuf::from(rt).join("lenrek")
    } else if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        PathBuf::from(xdg).join("lenrek")
    } else {
        std::env::temp_dir().join(format!("lenrek-{uid}"))
    };
    ensure_private_0700(&root)?;
    let canon_root = fs::canonicalize(&root)?;
    let canon_ws = fs::canonicalize(ws)?;
    if canon_root.starts_with(&canon_ws) || canon_ws.starts_with(&canon_root) {
        return Err(LenrekError::Invalid(
            "external sandbox base overlaps workspace".into(),
        ));
    }
    Ok(canon_root)
}

pub fn new_work_shadow(ws: &Path, has_store: bool) -> Result<TempDirGuard> {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = if has_store {
        let base = ws.join(STORE_DIR).join("tmp");
        ensure_private_0700(&base)?;
        base.join(format!("work-{pid}-{n}"))
    } else {
        external_base(ws)?.join(format!("work-{pid}-{n}"))
    };
    ensure_private_0700(&dir)?;
    Ok(TempDirGuard {
        path: fs::canonicalize(dir)?,
    })
}

pub fn new_run_tmp(ws: &Path) -> Result<TempDirGuard> {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = external_base(ws)?.join(format!("tmp-{}-{n}", std::process::id()));
    ensure_private_0700(&dir)?;
    Ok(TempDirGuard {
        path: fs::canonicalize(dir)?,
    })
}

fn is_sensitive_env(key: &str) -> bool {
    let k = key.to_ascii_uppercase();
    k == "DATABASE_URL"
        || k.contains("CREDENTIAL")
        || ["_KEY", "_SECRET", "_TOKEN", "_PASSWORD"]
            .iter()
            .any(|s| k.ends_with(s))
        || ["AWS_", "GITHUB_", "GH_", "ANTHROPIC_", "OPENAI_", "GEMINI_"]
            .iter()
            .any(|p| k.starts_with(p))
}

fn scrubbed_env() -> Vec<(String, String)> {
    std::env::vars()
        .filter(|(k, _)| !is_sensitive_env(k) && k != "TMPDIR")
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

fn apply_landlock(
    w_live: &Path,
    run_tmp: &Path,
    read_allow: &[String],
    rw_allow: &[String],
) -> std::io::Result<()> {
    let abi = ABI::V3;
    let ro = AccessFs::from_read(abi);
    let rw = AccessFs::from_all(abi);
    let mut rs = Ruleset::default()
        .set_compatibility(CompatLevel::HardRequirement)
        .handle_access(rw)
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
        if let (Ok(meta), Ok(fd)) = (fs::metadata(&p), PathFd::new(&p)) {
            let acc = if meta.is_dir() {
                ro
            } else {
                AccessFs::ReadFile | AccessFs::Execute
            };
            rs = rs
                .add_rule(PathBeneath::new(fd, acc))
                .map_err(std::io::Error::other)?;
        }
    }
    for p in rw_allow.iter().map(|s| expand_tilde(s)) {
        if let Ok(fd) = PathFd::new(&p) {
            rs = rs
                .add_rule(PathBeneath::new(fd, rw))
                .map_err(std::io::Error::other)?;
        }
    }
    for (p, acc) in [
        (
            Path::new("/dev/null"),
            AccessFs::ReadFile | AccessFs::WriteFile,
        ),
        (w_live, rw),
        (run_tmp, rw),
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

pub fn exec_child(args: &[String]) -> i32 {
    let (mut prof, mut w_live, mut w_prime, mut run_tmp) = (None, None, None, None);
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
    let (Some(prof), Some(w_live), Some(w_prime), Some(run_tmp), Some(prog)) =
        (prof, w_live, w_prime, run_tmp, args.get(i))
    else {
        eprintln!("__exec: missing required arguments");
        return 2;
    };
    let argv = &args[i + 1..];

    let step = || -> std::io::Result<()> {
        let w_live = fs::canonicalize(&w_live)?;
        let w_prime = fs::canonicalize(&w_prime)?;
        let run_tmp = fs::canonicalize(&run_tmp)?;
        // Drop live W dentry ref before bind-mount!
        std::env::set_current_dir("/")?;
        let _ = setsid();
        let (uid, gid) = (getuid().as_raw(), getgid().as_raw());
        let mut flags = UnshareFlags::NEWUSER | UnshareFlags::NEWNS;
        if prof != Profile::ActorHost {
            flags |= UnshareFlags::NEWNET;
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
        // Re-resolve cwd onto w_prime BEFORE Landlock binds inode rules!
        std::env::set_current_dir(&w_live)?;
        set_no_new_privs(true)?;
        if prof != Profile::ActorHost {
            apply_landlock(&w_live, &run_tmp, &read_allow, &rw_allow)?;
        }
        let err = Command::new(prog)
            .args(argv)
            .current_dir(&w_live)
            .env("TMPDIR", &run_tmp)
            .env("PWD", &w_live)
            .exec();
        Err(err)
    };

    if let Err(e) = step() {
        eprintln!("sandbox __exec error: {e}");
        return 2;
    }
    127
}

fn spawn_confined(
    w_live: &Path,
    w_prime: &Path,
    run_tmp: &Path,
    prof: Profile,
    law: &crate::kernel::LawConfig,
    argv: &[String],
    inherit_io: bool,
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
        .arg(run_tmp);
    for rp in &law.read_allow {
        cmd.arg("--read").arg(rp);
    }
    for rw in &law.rw_allow {
        cmd.arg("--rw").arg(rw);
    }
    cmd.arg("--").args(argv);
    if prof != Profile::ActorHost {
        cmd.env_clear().envs(scrubbed_env());
    }
    if !inherit_io {
        cmd.stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
    }
    Ok(cmd)
}

pub fn run_actor(
    ws_path: &Path,
    w_prime: &Path,
    law: &crate::kernel::LawConfig,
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
    let st = spawn_confined(&w_live, w_prime, &run_tmp.path, prof, law, argv, true)?.status()?;
    if !st.success() {
        return Err(LenrekError::Rejected(format!(
            "`{}` exited with {}",
            argv[0],
            st.code().unwrap_or(1)
        )));
    }
    Ok(())
}

fn read_tail(mut r: impl Read) -> String {
    let (mut ring, mut buf) = (VecDeque::with_capacity(MAX_TAIL_BYTES), [0u8; 2048]);
    loop {
        match r.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                for &b in &buf[..n] {
                    if ring.len() == MAX_TAIL_BYTES {
                        ring.pop_front();
                    }
                    ring.push_back(b);
                }
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    String::from_utf8_lossy(&ring.into_iter().collect::<Vec<_>>()).into_owned()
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
    let timeout = Duration::from_secs(spec.law.timeout_secs.max(1));
    let mut passed_set = BTreeSet::new();
    let mut outcomes = Vec::with_capacity(spec.invariant.len());

    for inv in &spec.invariant {
        // Fresh isolated shadow per invariant prevents inter-invariant side-effect contamination.
        let shadow = new_work_shadow(ws_path, has_store)?;
        let shadow_dir = SafeDir::open_root(&shadow.path)?;
        materialize_tree(src, tree, &shadow_dir)?;
        if matches!(src, BlobSource::Dir(_)) && shadow_dir.scan_tree(&spec.law)? != *tree {
            return Err(LenrekError::Tampered(
                "workspace modified concurrently during shadow materialization".into(),
            ));
        }
        let run_tmp = new_run_tmp(ws_path)?;
        let mut child = spawn_confined(
            &w_live,
            &shadow.path,
            &run_tmp.path,
            Profile::Probe,
            &spec.law,
            &inv.cmd,
            false,
        )?
        .spawn()?;
        let pid = child.id();
        let out_h = child
            .stdout
            .take()
            .map(|s| std::thread::spawn(move || read_tail(s)));
        let err_h = child
            .stderr
            .take()
            .map(|s| std::thread::spawn(move || read_tail(s)));
        let start = Instant::now();
        let mut timed_out = false;
        let st = loop {
            if let Some(s) = child.try_wait()? {
                break s;
            }
            if start.elapsed() >= timeout {
                timed_out = true;
                if let Some(p) = rustix::process::Pid::from_raw(pid as i32) {
                    let _ = kill_process_group(p, Signal::KILL);
                }
                let _ = child.kill();
                break child.wait()?;
            }
            std::thread::sleep(Duration::from_millis(15));
        };
        let out_s = out_h.and_then(|h| h.join().ok()).unwrap_or_default();
        let err_s = err_h.and_then(|h| h.join().ok()).unwrap_or_default();
        let tail = [out_s, err_s]
            .into_iter()
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join("\n");
        let ok = !timed_out && st.success();
        if ok {
            passed_set.insert(inv.name.clone());
        }
        outcomes.push(ProbeOutcome {
            name: inv.name.clone(),
            weight: inv.weight,
            passed: ok,
            exit_code: if timed_out {
                124
            } else {
                st.code().unwrap_or(1)
            },
            tail,
        });
    }

    let metrics = compute_energy(spec, &passed_set)?;
    Ok(ProbeReport { metrics, outcomes })
}
