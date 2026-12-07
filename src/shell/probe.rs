use crate::kernel::{InvariantSpec, LawConfig, Result};
use std::collections::VecDeque;
use std::fs;
use std::io::{ErrorKind, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const MAX_TAIL_BYTES: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvariantOutcome {
    pub name: String,
    pub run: String,
    pub weight: u64,
    pub passed: bool,
    pub exit_code: i32,
    pub timed_out: bool,
    pub tail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnergyReport {
    pub energy: u64,
    pub outcomes: Vec<InvariantOutcome>,
}

impl EnergyReport {
    pub fn failing_pairs(&self) -> Vec<(String, String)> {
        let mut out: Vec<_> = self
            .outcomes
            .iter()
            .filter(|o| !o.passed)
            .map(|o| (o.name.clone(), o.run.clone()))
            .collect();
        out.sort();
        out
    }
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

fn expand_read_path(raw: &str) -> PathBuf {
    if let Some(rest) = raw.strip_prefix("~/")
        && let Some(home) = std::env::var_os("HOME")
    {
        return PathBuf::from(home).join(rest);
    }
    PathBuf::from(raw)
}

#[cfg(target_os = "linux")]
pub fn apply_landlock(writable_dir: &Path, read_paths: &[String]) -> std::io::Result<()> {
    use landlock::{
        ABI, Access, AccessFs, CompatLevel, Compatible, PathBeneath, PathFd, Ruleset, RulesetAttr,
        RulesetCreatedAttr, RulesetStatus,
    };
    let (abi, ro, rw) = (
        ABI::V3,
        AccessFs::from_read(ABI::V3),
        AccessFs::from_all(ABI::V3),
    );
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
        .chain(read_paths.iter().map(|s| expand_read_path(s)))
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
    for (p, acc) in [
        (
            Path::new("/dev/null"),
            AccessFs::ReadFile | AccessFs::WriteFile,
        ),
        (writable_dir, rw),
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
    let _ = abi;
    Ok(())
}

pub fn exec_child(args: &[String]) -> i32 {
    let (mut sandbox, mut dir, mut reads, mut i) = (false, None, Vec::new(), 0);
    while i < args.len() {
        match args[i].as_str() {
            "--sandbox" => sandbox = true,
            "--dir" => {
                i += 1;
                dir = args.get(i).map(PathBuf::from);
            }
            "--read" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    reads.push(p.clone());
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
    let (Some(dir), Some(cmd_str)) = (dir, args.get(i)) else {
        eprintln!("__exec invalid args");
        return 2;
    };
    #[cfg(unix)]
    let _ = rustix::process::setsid();
    if sandbox {
        #[cfg(target_os = "linux")]
        if let Err(e) = apply_landlock(&dir, &reads) {
            eprintln!("sandbox error: {e}");
            return 2;
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = reads;
            eprintln!("sandbox requires Linux");
            return 2;
        }
    } else {
        let _ = reads;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let err = Command::new("sh")
            .args(["-c", cmd_str])
            .current_dir(&dir)
            .exec();
        eprintln!("exec failed: {err}");
        127
    }
    #[cfg(not(unix))]
    {
        let _ = cmd_str;
        2
    }
}

fn kill_pg(pid: u32) {
    #[cfg(unix)]
    if let Some(p) = rustix::process::Pid::from_raw(pid as i32) {
        let _ = rustix::process::kill_process_group(p, rustix::process::Signal::KILL);
    }
    #[cfg(not(unix))]
    let _ = pid;
}

fn run_one(
    dir: &Path,
    tmp_dir: &Path,
    law: &LawConfig,
    inv: &InvariantSpec,
    env: &[(String, String)],
) -> Result<InvariantOutcome> {
    let exe = std::env::current_exe()?;
    let mut cmd = if law.offline {
        let mut c = Command::new("unshare");
        c.args(["-rn"]).arg(&exe);
        c
    } else {
        Command::new(&exe)
    };
    cmd.arg("__exec");
    if law.sandbox {
        cmd.arg("--sandbox");
    }
    cmd.arg("--dir").arg(dir);
    for rp in &law.read_paths {
        cmd.arg("--read").arg(rp);
    }
    cmd.arg("--")
        .arg(&inv.run)
        .current_dir(dir)
        .env_clear()
        .envs(env.iter().map(|(k, v)| (k, v)))
        .env("TMPDIR", tmp_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd.spawn()?;
    let pid = child.id();
    let out_h = child
        .stdout
        .take()
        .map(|s| std::thread::spawn(move || read_tail(s)));
    let err_h = child
        .stderr
        .take()
        .map(|s| std::thread::spawn(move || read_tail(s)));
    let (timeout, start, mut timed_out) = (
        Duration::from_secs(law.timeout_secs.max(1)),
        Instant::now(),
        false,
    );
    let status = loop {
        if let Some(st) = child.try_wait()? {
            break st;
        }
        if start.elapsed() >= timeout {
            timed_out = true;
            kill_pg(pid);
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
    Ok(InvariantOutcome {
        name: inv.name.clone(),
        run: inv.run.clone(),
        weight: inv.weight,
        passed: !timed_out && status.success(),
        exit_code: if timed_out {
            124
        } else {
            status.code().unwrap_or(1)
        },
        timed_out,
        tail,
    })
}

pub fn evaluate_energy(
    shadow_dir: &Path,
    law: &LawConfig,
    invariants: &[InvariantSpec],
) -> Result<EnergyReport> {
    #[cfg(not(target_os = "linux"))]
    if law.offline || law.sandbox {
        return Err(crate::kernel::LenrekError::Invalid(
            "offline/sandbox isolation requires Linux".into(),
        ));
    }
    let tmp_dir = shadow_dir.join(".lenrek-tmp");
    let created = !tmp_dir.exists();
    if created {
        fs::create_dir(&tmp_dir)?;
    }
    let env: Vec<_> = std::env::vars()
        .filter(|(k, _)| !is_sensitive_env(k) && k != "TMPDIR")
        .collect();
    let (mut outcomes, mut energy) = (Vec::with_capacity(invariants.len()), 0u64);
    for inv in invariants {
        let o = run_one(shadow_dir, &tmp_dir, law, inv, &env)?;
        if !o.passed {
            energy = energy.saturating_add(o.weight);
        }
        outcomes.push(o);
    }
    if created {
        let _ = fs::remove_dir_all(&tmp_dir);
    }
    Ok(EnergyReport { energy, outcomes })
}
