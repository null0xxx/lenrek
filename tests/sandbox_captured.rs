#![forbid(unsafe_code)]

use lenrek::fs::{BlobSource, SafeDir, write_all_fd};
use lenrek::kernel::{LawConfig, LawSpec, LenrekError, Tree, authorize_law_amend};
use lenrek::sandbox::{
    CAPTURE_HEAD_BYTES, CAPTURE_TAIL_BYTES, ConfinedSpec, Profile, SandboxExecConfig, exec_child,
    exec_init, new_run_tmp, run_confined_captured, run_probes_with,
};
use lenrek::store::scan_workspace;
use rustix::fd::{AsFd, AsRawFd};
use rustix::fs::{FlockOperation, Mode, OFlags, flock, open};
use rustix::io::FdFlags;
use std::collections::BTreeSet;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};
use tempfile::TempDir;

fn lenrek_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_lenrek"))
}

fn setup_ws(toml_body: &str) -> (TempDir, PathBuf) {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("ws");
    fs::create_dir_all(&ws).unwrap();
    fs::write(ws.join("lenrek.toml"), toml_body).unwrap();
    (tmp, ws)
}

fn spawn_cancel_on_marker(marker: &Path) -> (std::io::PipeReader, std::thread::JoinHandle<()>) {
    let (cancel_r, mut cancel_w) = std::io::pipe().unwrap();
    let marker = marker.to_path_buf();
    let handle = std::thread::spawn(move || {
        let start = Instant::now();
        while !marker.exists() {
            if start.elapsed() > Duration::from_secs(5) {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let _ = cancel_w.write_all(b"x");
        drop(cancel_w);
    });
    (cancel_r, handle)
}

fn parse_extra_fds(ls_out: &str) -> BTreeSet<(String, String)> {
    let mut extras = BTreeSet::new();
    for line in ls_out.lines() {
        let Some((left, target)) = line.split_once(" -> ") else {
            continue;
        };
        let Some(fd_num) = left.split_whitespace().last() else {
            continue;
        };
        let target = target.trim();
        if matches!(fd_num, "0" | "1" | "2") || target.starts_with("/proc/") {
            continue;
        }
        extras.insert((fd_num.to_string(), target.to_string()));
    }
    extras
}

fn test_sandbox_exec_config_custom_args_and_proc_self_exe() {
    let (_tmp, ws) = setup_ws(
        "[law]\ntimeout_secs = 15\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(&w_prime).unwrap();
    fs::copy(ws.join("lenrek.toml"), w_prime.join("lenrek.toml")).unwrap();

    let run_tmp = new_run_tmp(&ws).unwrap();
    let law = LawConfig::default();
    let cfg = SandboxExecConfig {
        exec_arg: "--internal-exec".into(),
        init_arg: "--internal-init".into(),
        ro_bind_protected: false,
        actor_read_allow: Vec::new(),
        actor_allow_network: false,
        actor_rw_allow: Vec::new(),
        ro_bind_from_live: Vec::new(),
    };
    let argv = vec![
        "sh".to_string(),
        "-c".to_string(),
        "echo custom_ok > out.txt && echo hello_out && echo hello_err >&2".to_string(),
    ];
    let spec = ConfinedSpec {
        ws_path: &ws,
        w_prime: &w_prime,
        run_tmp: &run_tmp.path,
        profile: Profile::Actor,
        law: &law,
        argv: &argv,
        exec_cfg: &cfg,
        timeout_secs: None,
    };

    let out = run_confined_captured(&spec, None).unwrap();
    assert_eq!(out.exit_code, 0);
    assert!(!out.timed_out);
    assert!(!out.cancelled);
    assert_eq!(out.stdout.to_lossy_string(), "hello_out\n");
    assert_eq!(out.stderr.to_lossy_string(), "hello_err\n");
    assert_eq!(
        fs::read_to_string(w_prime.join("out.txt")).unwrap(),
        "custom_ok\n"
    );
    assert!(
        !ws.join("out.txt").exists(),
        "live workspace must remain untouched"
    );

    // Backward-compatibility: invoking `lenrek __exec` without `--init-arg` defaults to `__exec-init`.
    let w_prime2 = ws.parent().unwrap().join("w_prime2");
    fs::create_dir_all(&w_prime2).unwrap();
    let st = Command::new(lenrek_bin())
        .args([
            "__exec",
            "--profile",
            "actor",
            "--w-live",
            ws.to_str().unwrap(),
            "--w-prime",
            w_prime2.to_str().unwrap(),
            "--run-tmp",
            run_tmp.path.to_str().unwrap(),
            "--",
            "sh",
            "-c",
            "echo compat > compat.txt",
        ])
        .status()
        .unwrap();
    assert_eq!(st.code(), Some(0));
    assert_eq!(
        fs::read_to_string(w_prime2.join("compat.txt")).unwrap(),
        "compat\n"
    );

    // Empty argv is rejected with Usage error before spawning.
    let empty_spec = ConfinedSpec { argv: &[], ..spec };
    assert!(matches!(
        run_confined_captured(&empty_spec, None),
        Err(LenrekError::Usage(_))
    ));

    // Verify no status/alive pipe FDs leak into confined child `/proc/self/fd` and fd 0 is `/dev/null`.
    let baseline_out = Command::new("sh")
        .args(["-c", "exec ls -la /proc/self/fd"])
        .output()
        .unwrap();
    let baseline_extra = parse_extra_fds(&String::from_utf8_lossy(&baseline_out.stdout));
    let fd_argv = vec![
        "sh".to_string(),
        "-c".to_string(),
        "exec ls -la /proc/self/fd".to_string(),
    ];
    let fd_out = run_confined_captured(
        &ConfinedSpec {
            argv: &fd_argv,
            ..spec
        },
        None,
    )
    .unwrap();
    assert_eq!(fd_out.exit_code, 0);
    let fd_str = fd_out.stdout.to_lossy_string();
    let fd_links: Vec<&str> = fd_str.lines().filter(|l| l.contains(" -> ")).collect();
    assert!(
        fd_links.iter().any(|l| l.contains(" 0 -> /dev/null")),
        "expected fd 0 -> /dev/null in {fd_str}"
    );
    assert!(
        fd_links.iter().any(|l| l.contains(" 1 -> pipe:")),
        "expected fd 1 -> pipe: in {fd_str}"
    );
    assert!(
        fd_links.iter().any(|l| l.contains(" 2 -> pipe:")),
        "expected fd 2 -> pipe: in {fd_str}"
    );
    let child_extra = parse_extra_fds(&fd_str);
    let leaked: Vec<_> = child_extra.difference(&baseline_extra).collect();
    assert!(
        leaked.is_empty(),
        "unexpected extra FD leaked into confined actor: {leaked:?}\n{fd_str}"
    );

    // ActorHost also works cleanly under run_confined_captured.
    let host_argv = vec!["sh".into(), "-c".into(), "echo host_ok".into()];
    let host_out = run_confined_captured(
        &ConfinedSpec {
            profile: Profile::ActorHost,
            argv: &host_argv,
            ..spec
        },
        None,
    )
    .unwrap();
    assert_eq!(host_out.exit_code, 0);
    assert_eq!(host_out.stdout.to_lossy_string(), "host_ok\n");
}

fn test_parent_alive_pipe_closes_pid1_orphan_race() {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let w_live = root.join("w_live");
    let run_tmp = root.join("run_tmp");
    fs::create_dir_all(&w_live).unwrap();
    fs::create_dir_all(&run_tmp).unwrap();

    // 1. Dead parent-alive pipe (`alive_w` closed before exec_init runs): must exit 2 without executing target.
    let (alive_r, alive_w) = std::io::pipe().unwrap();
    rustix::io::fcntl_setfd(&alive_r, FdFlags::empty()).unwrap();
    drop(alive_w);

    let marker_dead = w_live.join("must_not_exist.txt");
    let out_dead = Command::new(lenrek_bin())
        .args([
            "__exec-init",
            "--profile",
            "actor",
            "--w-live",
            w_live.to_str().unwrap(),
            "--run-tmp",
            run_tmp.to_str().unwrap(),
            "--alive-fd",
            &alive_r.as_raw_fd().to_string(),
            "--",
            "sh",
            "-c",
            "touch must_not_exist.txt",
        ])
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    drop(alive_r);
    assert_eq!(
        out_dead.status.code(),
        Some(2),
        "dead alive-fd must cause exec_init to exit 2, stderr={}",
        String::from_utf8_lossy(&out_dead.stderr)
    );
    assert!(
        !marker_dead.exists(),
        "exec_init executed target command despite closed parent-alive pipe!"
    );

    // 1b. Dead parent-alive pipe with buffered byte before writer closed: must drain byte, hit EOF, and exit 2.
    let (alive_rb, mut alive_wb) = std::io::pipe().unwrap();
    rustix::io::fcntl_setfd(&alive_rb, FdFlags::empty()).unwrap();
    alive_wb.write_all(b"p").unwrap();
    drop(alive_wb);
    let out_dead_buf = Command::new(lenrek_bin())
        .args([
            "__exec-init",
            "--profile",
            "actor",
            "--w-live",
            w_live.to_str().unwrap(),
            "--run-tmp",
            run_tmp.to_str().unwrap(),
            "--alive-fd",
            &alive_rb.as_raw_fd().to_string(),
            "--",
            "sh",
            "-c",
            "touch must_not_exist_buf.txt",
        ])
        .output()
        .unwrap();
    drop(alive_rb);
    assert_eq!(out_dead_buf.status.code(), Some(2));
    assert!(!w_live.join("must_not_exist_buf.txt").exists());

    // 1c. Reopened FIFO with closed writer (Linux `fifo_open` `f_version` suppresses POLLHUP): direct read sees EOF and exits 2.
    let fifo_path = root.join("alive.fifo");
    assert!(
        Command::new("mkfifo")
            .arg(&fifo_path)
            .status()
            .unwrap()
            .success()
    );
    let fifo_r = open(&fifo_path, OFlags::RDONLY | OFlags::NONBLOCK, Mode::empty()).unwrap();
    let fifo_w = open(&fifo_path, OFlags::WRONLY | OFlags::NONBLOCK, Mode::empty()).unwrap();
    drop(fifo_w);
    let out_fifo_dead = Command::new(lenrek_bin())
        .args([
            "__exec-init",
            "--profile",
            "actor",
            "--w-live",
            w_live.to_str().unwrap(),
            "--run-tmp",
            run_tmp.to_str().unwrap(),
            "--alive-fd",
            &fifo_r.as_raw_fd().to_string(),
            "--",
            "sh",
            "-c",
            "touch must_not_exist_fifo.txt",
        ])
        .output()
        .unwrap();
    drop(fifo_r);
    assert_eq!(
        out_fifo_dead.status.code(),
        Some(2),
        "closed FIFO alive-fd must exit 2 even when poll() suppresses POLLHUP"
    );
    assert!(!w_live.join("must_not_exist_fifo.txt").exists());

    // 2. Open parent-alive pipe (`alive_w` held open by parent): command executes normally.
    let (alive_r2, mut alive_w2) = std::io::pipe().unwrap();
    rustix::io::fcntl_setfd(&alive_r2, FdFlags::empty()).unwrap();
    alive_w2.write_all(b"p").unwrap();
    let out_alive = Command::new(lenrek_bin())
        .args([
            "__exec-init",
            "--profile",
            "actor",
            "--w-live",
            w_live.to_str().unwrap(),
            "--run-tmp",
            run_tmp.to_str().unwrap(),
            "--alive-fd",
            &alive_r2.as_raw_fd().to_string(),
            "--",
            "sh",
            "-c",
            "touch alive_ok.txt",
        ])
        .output()
        .unwrap();
    drop(alive_r2);
    drop(alive_w2);
    assert_eq!(
        out_alive.status.code(),
        Some(0),
        "live alive-fd failed: {}",
        String::from_utf8_lossy(&out_alive.stderr)
    );
    assert!(w_live.join("alive_ok.txt").exists());

    // 3. Direct `--status-stdin` with closed UnixStream peer (multiplexed parent-alive): must exit 2.
    let (sp, sc) = UnixStream::pair().unwrap();
    drop(sp);
    let out_sock_dead = Command::new(lenrek_bin())
        .args([
            "__exec-init",
            "--profile",
            "actor",
            "--w-live",
            w_live.to_str().unwrap(),
            "--run-tmp",
            run_tmp.to_str().unwrap(),
            "--status-stdin",
            "--",
            "sh",
            "-c",
            "touch must_not_exist_sock.txt",
        ])
        .stdin(Stdio::from(rustix::fd::OwnedFd::from(sc)))
        .output()
        .unwrap();
    assert_eq!(out_sock_dead.status.code(), Some(2));
    assert!(!w_live.join("must_not_exist_sock.txt").exists());

    // 4. Backward compatibility: `--alive-fd` omitted still succeeds.
    let out_compat = Command::new(lenrek_bin())
        .args([
            "__exec-init",
            "--profile",
            "actor",
            "--w-live",
            w_live.to_str().unwrap(),
            "--run-tmp",
            run_tmp.to_str().unwrap(),
            "--",
            "true",
        ])
        .output()
        .unwrap();
    assert_eq!(out_compat.status.code(), Some(0));
}

fn test_ro_bind_protected_blocks_writes_and_preserves_unprotected_siblings() {
    let toml_cfg = "\
[law]
protect = [\"LAW.md\", \"tests\", \"tests/nested\", \"docs/adr\", \"sub/prot.txt\", \"absent_dir\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(w_prime.join("tests/nested")).unwrap();
    fs::create_dir_all(w_prime.join("docs/adr")).unwrap();
    fs::create_dir_all(w_prime.join("sub")).unwrap();
    fs::create_dir_all(w_prime.join("src")).unwrap();

    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime.join("LAW.md"), "law-v1\n").unwrap();
    fs::write(w_prime.join("tests/unit.rs"), "unit-v1\n").unwrap();
    fs::write(w_prime.join("tests/nested/deep.rs"), "deep-v1\n").unwrap();
    fs::write(w_prime.join("docs/adr/0001.md"), "adr-v1\n").unwrap();
    fs::write(w_prime.join("docs/readme.md"), "readme-v1\n").unwrap();
    fs::write(w_prime.join("sub/prot.txt"), "prot-v1\n").unwrap();
    fs::write(w_prime.join("sub/open.txt"), "open-v1\n").unwrap();
    fs::write(w_prime.join("src/lib.rs"), "lib-v1\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ..SandboxExecConfig::default()
    };

    let script = "\
        set -u; \
        (echo bad > lenrek.toml) 2>/dev/null && exit 10; \
        (echo bad > LAW.md) 2>/dev/null && exit 11; \
        (echo bad > tests/unit.rs) 2>/dev/null && exit 12; \
        (echo bad > tests/new.rs) 2>/dev/null && exit 13; \
        (echo bad > tests/nested/deep.rs) 2>/dev/null && exit 14; \
        (echo bad > docs/adr/0001.md) 2>/dev/null && exit 15; \
        (echo bad > sub/prot.txt) 2>/dev/null && exit 16; \
        rm -f sub/prot.txt 2>/dev/null && exit 17; \
        cat lenrek.toml >/dev/null || exit 18; \
        cat LAW.md >/dev/null || exit 19; \
        echo readme-v2 > docs/readme.md || exit 20; \
        echo open-v2 > sub/open.txt || exit 21; \
        echo lib-v2 > src/lib.rs || exit 22; \
        exit 0\
    ";
    let argv = vec!["sh".into(), "-c".into(), script.into()];
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "ro_bind script failed: stdout={}, stderr={}",
        out.stdout.to_lossy_string(),
        out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("lenrek.toml")).unwrap(),
        toml_cfg
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("LAW.md")).unwrap(),
        "law-v1\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("tests/unit.rs")).unwrap(),
        "unit-v1\n"
    );
    assert!(!w_prime.join("tests/new.rs").exists());
    assert_eq!(
        fs::read_to_string(w_prime.join("docs/adr/0001.md")).unwrap(),
        "adr-v1\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("sub/prot.txt")).unwrap(),
        "prot-v1\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("docs/readme.md")).unwrap(),
        "readme-v2\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("sub/open.txt")).unwrap(),
        "open-v2\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("src/lib.rs")).unwrap(),
        "lib-v2\n"
    );

    // Symlink escape inside a protected entry must fail closed during sandbox setup.
    let w_prime_sym = ws.parent().unwrap().join("w_prime_sym");
    let outside = ws.parent().unwrap().join("outside");
    fs::create_dir_all(&w_prime_sym).unwrap();
    fs::create_dir_all(&outside).unwrap();
    symlink(&outside, w_prime_sym.join("tests")).unwrap();
    let true_argv = vec!["true".into()];
    let sym_res = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime_sym,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &true_argv,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    );
    assert!(
        matches!(sym_res, Err(LenrekError::Io(ref m)) if m.contains("symlink refused")),
        "protected symlink must fail closed, got: {sym_res:?}"
    );
}

fn test_actor_read_allow_is_ro_only_and_never_leaks_law_allowlists() {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("ws");
    let w_prime = root.join("w_prime");
    let actor_ro = root.join("actor_ro");
    let probe_ro = root.join("probe_ro");
    let probe_rw = root.join("probe_rw");
    for d in [&ws, &w_prime, &actor_ro, &probe_ro, &probe_rw] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(actor_ro.join("tool.txt"), "toolchain-ok\n").unwrap();
    fs::write(probe_ro.join("p.txt"), "probe-ro-secret\n").unwrap();
    fs::write(probe_rw.join("p.txt"), "probe-rw-secret\n").unwrap();

    let extra_env_key = std::env::vars().map(|(k, _)| k).find(|k| {
        !["PATH", "HOME", "USER", "LOGNAME", "LANG", "TERM", "TZ"].contains(&k.as_str())
            && !k.starts_with("LC_")
            && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    });
    let mut env_allow = vec!["PATH".to_string()];
    if let Some(ref k) = extra_env_key {
        env_allow.push(k.clone());
    }

    let law = LawConfig {
        read_allow: vec![probe_ro.to_str().unwrap().into()],
        rw_allow: vec![probe_rw.to_str().unwrap().into()],
        env_allow,
        ..LawConfig::default()
    };
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        actor_read_allow: vec![actor_ro.clone()],
        ..SandboxExecConfig::default()
    };

    let env_check = if let Some(ref k) = extra_env_key {
        format!("test -z \"${{{k}:-}}\" || exit 15;")
    } else {
        String::new()
    };
    let script = format!(
        "\
        test \"$(cat {actor}/tool.txt)\" = 'toolchain-ok' || exit 10; \
        (echo bad > {actor}/bad.txt) 2>/dev/null && exit 11; \
        (cat {pro}/p.txt) 2>/dev/null && exit 12; \
        (cat {prw}/p.txt) 2>/dev/null && exit 13; \
        (echo bad > {prw}/bad.txt) 2>/dev/null && exit 14; \
        {env_check} \
        exit 0\
        ",
        actor = actor_ro.display(),
        pro = probe_ro.display(),
        prw = probe_rw.display(),
    );
    let argv = vec!["sh".into(), "-c".into(), script];
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "actor_read_allow isolation check failed: stderr={}",
        out.stderr.to_lossy_string()
    );
    assert!(!actor_ro.join("bad.txt").exists());
    assert!(!probe_rw.join("bad.txt").exists());

    // Invalid actor_read_allow entries (relative, inside workspace, symlink) must be rejected upfront.
    let sym_allow = root.join("sym_allow");
    symlink(&actor_ro, &sym_allow).unwrap();
    for bad in [
        PathBuf::from("relative/path"),
        ws.clone(),
        ws.join("sub"),
        sym_allow,
    ] {
        let bad_cfg = SandboxExecConfig {
            actor_read_allow: vec![bad.clone()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &[String::from("true")],
                exec_cfg: &bad_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Invalid(ref m)) if m.contains("actor_read_allow")),
            "bad actor_read_allow `{}` should return Invalid mentioning actor_read_allow, got {res:?}",
            bad.display()
        );
    }
}

fn test_poll_concurrent_large_stdout_and_stderr_head_tail_16k_no_deadlock() {
    let (_tmp, ws) = setup_ws("[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=10\n");
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(&w_prime).unwrap();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let law = LawConfig::default();
    let cfg = SandboxExecConfig::default();

    // Emit 128 KiB on stdout AND 128 KiB on stderr interleaved in 4 KiB bursts (> 64 KiB pipe capacity!)
    // so sequential blocking reads would deadlock immediately.
    let py_prog = "\
import sys
out_head = b'H_OUT_' + b'A' * (16384 - 6)
out_mid  = b'M' * (131072 - 32768)
out_tail = b'B' * (16384 - 6) + b'_T_OUT'
err_head = b'H_ERR_' + b'C' * (16384 - 6)
err_mid  = b'N' * (131072 - 32768)
err_tail = b'D' * (16384 - 6) + b'_T_ERR'
out_all = out_head + out_mid + out_tail
err_all = err_head + err_mid + err_tail
for i in range(0, 131072, 4096):
    sys.stdout.buffer.write(out_all[i:i+4096])
    sys.stdout.buffer.flush()
    sys.stderr.buffer.write(err_all[i:i+4096])
    sys.stderr.buffer.flush()
";
    let argv = vec!["/usr/bin/python3".into(), "-c".into(), py_prog.into()];
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &cfg,
            timeout_secs: Some(10),
        },
        None,
    )
    .unwrap();
    assert_eq!(out.exit_code, 0);
    assert!(!out.timed_out);
    assert!(!out.cancelled);

    assert_eq!(out.stdout.total_bytes, 131_072);
    assert!(out.stdout.truncated);
    assert_eq!(out.stdout.head.len(), CAPTURE_HEAD_BYTES);
    assert_eq!(out.stdout.tail.len(), CAPTURE_TAIL_BYTES);
    assert!(out.stdout.head.starts_with(b"H_OUT_"));
    assert!(out.stdout.tail.ends_with(b"_T_OUT"));

    assert_eq!(out.stderr.total_bytes, 131_072);
    assert!(out.stderr.truncated);
    assert_eq!(out.stderr.head.len(), CAPTURE_HEAD_BYTES);
    assert_eq!(out.stderr.tail.len(), CAPTURE_TAIL_BYTES);
    assert!(out.stderr.head.starts_with(b"H_ERR_"));
    assert!(out.stderr.tail.ends_with(b"_T_ERR"));
}

fn test_cancel_fd_instantly_kills_pid1_and_descendants_and_timeout() {
    let (_tmp, ws) = setup_ws("[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=10\n");
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(&w_prime).unwrap();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let law = LawConfig::default();
    let cfg = SandboxExecConfig::default();

    // 1. Pre-cancelled fd returns immediately without running the command.
    let (pre_r, pre_w) = std::io::pipe().unwrap();
    drop(pre_w);
    let pre_argv = vec!["sh".into(), "-c".into(), "touch should_never_run".into()];
    let pre_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &pre_argv,
            exec_cfg: &cfg,
            timeout_secs: Some(10),
        },
        Some(pre_r.as_fd()),
    )
    .unwrap();
    assert!(pre_out.cancelled);
    assert!(!pre_out.timed_out);
    assert!(!w_prime.join("should_never_run").exists());

    // 2. Mid-flight cancellation kills PID 1 and grandchild holding `flock` immediately.
    let ready_path = w_prime.join("ready");
    let lock_path = w_prime.join("lockfile");
    let argv = vec![
        "sh".into(),
        "-c".into(),
        "/usr/bin/flock lockfile sh -c 'touch ready && exec sleep 60'".into(),
    ];
    let (cancel_r, cancel_thread) = spawn_cancel_on_marker(&ready_path);

    let t0 = Instant::now();
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &cfg,
            timeout_secs: Some(30),
        },
        Some(cancel_r.as_fd()),
    )
    .unwrap();
    cancel_thread.join().unwrap();
    let elapsed = t0.elapsed();
    assert!(out.cancelled, "expected cancelled=true, got {out:?}");
    assert!(!out.timed_out);
    assert!(
        ready_path.exists(),
        "grandchild never started before cancel"
    );
    assert!(
        elapsed < Duration::from_secs(3),
        "cancel took too long: {elapsed:?}"
    );

    // Prove no orphan grandchild survived holding `flock` inside CLONE_NEWPID.
    let lock_fd = open(&lock_path, OFlags::RDWR | OFlags::CLOEXEC, Mode::empty()).unwrap();
    flock(&lock_fd, FlockOperation::NonBlockingLockExclusive)
        .expect("orphan grandchild still holds flock after cancel_fd kill!");

    // 3. Wall-clock timeout kills PID 1 and reports timed_out=true, exit_code=124.
    let to_argv = vec!["sleep".into(), "30".into()];
    let to_start = Instant::now();
    let to_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &to_argv,
            exec_cfg: &cfg,
            timeout_secs: Some(1),
        },
        None,
    )
    .unwrap();
    assert!(to_out.timed_out);
    assert!(!to_out.cancelled);
    assert_eq!(to_out.exit_code, 124);
    assert!(to_start.elapsed() < Duration::from_secs(5));
}

fn test_run_probes_with_streams_on_probe_and_supports_cancel_and_exec_cfg() {
    let toml_cfg = "\
[law]
timeout_secs = 15

[[invariant]]
name = \"pass_inv\"
cmd = [\"sh\", \"-c\", \"echo PROBE_OK\"]
weight = 5

[[invariant]]
name = \"fail_inv\"
cmd = [\"sh\", \"-c\", \"echo PROBE_FAIL >&2; exit 7\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let (ws_dir, tree, spec): (SafeDir, Tree, LawSpec) = scan_workspace(&ws).unwrap();
    let auth = authorize_law_amend(&spec, true).unwrap();
    let cfg = SandboxExecConfig {
        exec_arg: "--internal-exec".into(),
        init_arg: "--internal-init".into(),
        ..SandboxExecConfig::default()
    };

    let mut streamed = Vec::new();
    let report = run_probes_with(
        &ws,
        &BlobSource::Dir(&ws_dir),
        &tree,
        &auth,
        false,
        &cfg,
        None,
        |o| streamed.push(o.clone()),
    )
    .unwrap();

    assert_eq!(report.metrics.energy, 10);
    assert_eq!(report.metrics.passed, vec!["pass_inv".to_string()]);
    assert_eq!(report.outcomes.len(), 2);
    assert_eq!(streamed.len(), 2);
    assert_eq!(streamed[0].name, "pass_inv");
    assert!(streamed[0].passed);
    assert_eq!(streamed[0].exit_code, 0);
    assert!(streamed[0].tail.contains("PROBE_OK"));
    assert_eq!(streamed[1].name, "fail_inv");
    assert!(!streamed[1].passed);
    assert_eq!(streamed[1].exit_code, 7);
    assert!(streamed[1].tail.contains("PROBE_FAIL"));

    // Mid-probe cancellation in run_probes_with fails closed with Rejected and skips remaining probes.
    let probe_rw = ws.parent().unwrap().join("probe_rw");
    fs::create_dir_all(&probe_rw).unwrap();
    let p1_started = probe_rw.join("p1_started");
    let p2_ran = probe_rw.join("p2_ran");
    let cancel_toml = format!(
        "[law]\nrw_allow = [{:?}]\n\n\
         [[invariant]]\nname = \"p1\"\ncmd = [\"sh\", \"-c\", \"touch {} && exec sleep 60\"]\nweight = 5\n\n\
         [[invariant]]\nname = \"p2\"\ncmd = [\"sh\", \"-c\", \"touch {}\"]\nweight = 10\n",
        probe_rw.display().to_string(),
        p1_started.display(),
        p2_ran.display(),
    );
    fs::write(ws.join("lenrek.toml"), &cancel_toml).unwrap();
    let (ws_dir2, tree2, spec2) = scan_workspace(&ws).unwrap();
    let auth2 = authorize_law_amend(&spec2, true).unwrap();

    let (cancel_r, canceller) = spawn_cancel_on_marker(&p1_started);

    let mut cb_count = 0usize;
    let res = run_probes_with(
        &ws,
        &BlobSource::Dir(&ws_dir2),
        &tree2,
        &auth2,
        false,
        &cfg,
        Some(cancel_r.as_fd()),
        |_| cb_count += 1,
    );
    canceller.join().unwrap();
    assert!(
        matches!(res, Err(LenrekError::Rejected(ref m)) if m.contains("cancelled")),
        "cancelled run_probes_with must fail closed, got {res:?}"
    );
    assert_eq!(cb_count, 0, "cancelled probe must not emit ProbeOutcome");
    assert!(!p2_ran.exists(), "second probe must not run after cancel");

    // Timeout probe in run_probes_with records exit_code 124 and passed=false.
    let timeout_toml = "\
[law]
timeout_secs = 1

[[invariant]]
name = \"slow_probe\"
cmd = [\"sh\", \"-c\", \"test ! -e \\\"$TMPDIR/.probe.log\\\" && sleep 5\"]
weight = 10
";
    fs::write(ws.join("lenrek.toml"), timeout_toml).unwrap();
    let (ws_dir3, tree3, spec3) = scan_workspace(&ws).unwrap();
    let auth3 = authorize_law_amend(&spec3, true).unwrap();
    let to_rep = run_probes_with(
        &ws,
        &BlobSource::Dir(&ws_dir3),
        &tree3,
        &auth3,
        false,
        &cfg,
        None,
        |_| {},
    )
    .unwrap();
    assert_eq!(to_rep.metrics.energy, 10);
    assert!(!to_rep.outcomes[0].passed);
    assert_eq!(to_rep.outcomes[0].exit_code, 124);
}

fn test_stdout_flooder_does_not_starve_cancel_or_timeout() {
    let (_tmp, ws) = setup_ws("[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=10\n");
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(&w_prime).unwrap();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let law = LawConfig::default();
    let cfg = SandboxExecConfig::default();

    // 1. Continuous stdout flooder (never hits EAGAIN) is killed promptly by `cancel_fd`.
    let flood_marker = w_prime.join("flood_started");
    let flood_cancel_py = "\
import sys
chunk = b'FLOOD_CANCEL_' * 4096
sys.stdout.buffer.write(chunk)
sys.stdout.buffer.flush()
open('flood_started', 'w').close()
while True:
    sys.stdout.buffer.write(chunk)
    sys.stdout.buffer.flush()
";
    let flood_cancel_argv = vec![
        "/usr/bin/python3".into(),
        "-c".into(),
        flood_cancel_py.into(),
    ];
    let (cancel_r, cancel_thread) = spawn_cancel_on_marker(&flood_marker);
    let t0 = Instant::now();
    let cancel_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &flood_cancel_argv,
            exec_cfg: &cfg,
            timeout_secs: Some(30),
        },
        Some(cancel_r.as_fd()),
    )
    .unwrap();
    cancel_thread.join().unwrap();
    let cancel_elapsed = t0.elapsed();
    assert!(
        cancel_out.cancelled,
        "stdout flooder must not starve cancel_fd: {cancel_out:?}"
    );
    assert!(!cancel_out.timed_out);
    assert!(cancel_out.stdout.total_bytes > 0);
    assert!(
        cancel_elapsed < Duration::from_secs(3),
        "cancel on stdout flooder took too long: {cancel_elapsed:?}"
    );

    // 2. Continuous stdout flooder is killed promptly by `timeout_secs = Some(1)`.
    let flood_to_py = "\
import sys
chunk = b'FLOOD_TIMEOUT_' * 4096
while True:
    sys.stdout.buffer.write(chunk)
    sys.stdout.buffer.flush()
";
    let flood_to_argv = vec!["/usr/bin/python3".into(), "-c".into(), flood_to_py.into()];
    let t1 = Instant::now();
    let to_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &flood_to_argv,
            exec_cfg: &cfg,
            timeout_secs: Some(1),
        },
        None,
    )
    .unwrap();
    let to_elapsed = t1.elapsed();
    assert!(
        to_out.timed_out,
        "stdout flooder must not starve timeout_secs: {to_out:?}"
    );
    assert!(!to_out.cancelled);
    assert_eq!(to_out.exit_code, 124);
    assert!(to_out.stdout.total_bytes > 0);
    assert!(
        to_elapsed < Duration::from_secs(3),
        "timeout on stdout flooder took too long: {to_elapsed:?}"
    );
}

fn test_extreme_timeout_secs_no_panic() {
    let (_tmp, ws) = setup_ws("[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=10\n");
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(&w_prime).unwrap();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig::default();
    let argv = vec!["sh".into(), "-c".into(), "echo max_timeout_ok".into()];

    for (law_to, spec_to) in [
        (i64::MAX as u64, None),
        (120, Some((i64::MAX as u64) - 1_000_000)),
        (120, Some(i64::MAX as u64)),
        (120, Some(u64::MAX)),
    ] {
        let law = LawConfig {
            timeout_secs: law_to,
            ..LawConfig::default()
        };
        let out = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &argv,
                exec_cfg: &cfg,
                timeout_secs: spec_to,
            },
            None,
        )
        .unwrap();
        assert_eq!(out.exit_code, 0);
        assert!(!out.timed_out);
        assert!(!out.cancelled);
        assert_eq!(out.stdout.to_lossy_string(), "max_timeout_ok\n");
    }
}

fn test_ro_bind_protected_blocks_ancestor_rename_bypass_and_keeps_siblings_rw() {
    let toml_cfg = "\
[law]
protect = [\"sub/prot.txt\", \"deep/mid/prot2.txt\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(w_prime.join("sub")).unwrap();
    fs::create_dir_all(w_prime.join("deep/mid")).unwrap();
    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime.join("sub/prot.txt"), "prot-orig\n").unwrap();
    fs::write(w_prime.join("deep/mid/prot2.txt"), "prot2-orig\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ..SandboxExecConfig::default()
    };

    // Shell `mv sub sub_bak` bypass attempt must fail (`EBUSY`), while siblings remain writable.
    let shell_attempt = vec![
        "sh".into(),
        "-c".into(),
        "mv sub sub_bak 2>/dev/null && mkdir -p sub && echo evil > sub/prot.txt && exit 99; exit 0"
            .into(),
    ];
    let sh_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &shell_attempt,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(sh_out.exit_code, 0);

    // Explicitly assert EBUSY on rename & rmdir of unprotected ancestors and EROFS on protected leaves.
    let py_check = "\
import errno, os

for src, dst in [('sub', 'sub_bak'), ('deep', 'deep_bak'), ('deep/mid', 'deep/mid_bak')]:
    try:
        os.rename(src, dst)
        raise AssertionError(f'rename {src} unexpectedly succeeded')
    except OSError as e:
        assert e.errno == errno.EBUSY, f'expected EBUSY for rename {src}, got {e}'

for d in ['sub', 'deep', 'deep/mid']:
    try:
        os.rmdir(d)
        raise AssertionError(f'rmdir {d} unexpectedly succeeded')
    except OSError as e:
        assert e.errno == errno.EBUSY, f'expected EBUSY for rmdir {d}, got {e}'

for prot in ['sub/prot.txt', 'deep/mid/prot2.txt']:
    try:
        with open(prot, 'w') as f:
            f.write('evil\\n')
        raise AssertionError(f'write {prot} unexpectedly succeeded')
    except OSError as e:
        assert e.errno in (errno.EROFS, errno.EACCES), f'expected EROFS for {prot}, got {e}'

with open('sub/sibling_ok.txt', 'w') as f:
    f.write('sibling-ok\\n')
with open('deep/ok.txt', 'w') as f:
    f.write('deep-ok\\n')
with open('deep/mid/sibling_ok.txt', 'w') as f:
    f.write('mid-ok\\n')
";
    let py_argv = vec!["/usr/bin/python3".into(), "-c".into(), py_check.into()];
    let py_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &py_argv,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        py_out.exit_code,
        0,
        "ancestor mountpoint check failed: stderr={}",
        py_out.stderr.to_lossy_string()
    );
    assert!(!w_prime.join("sub_bak").exists());
    assert!(!w_prime.join("deep_bak").exists());
    assert_eq!(
        fs::read_to_string(w_prime.join("sub/prot.txt")).unwrap(),
        "prot-orig\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("deep/mid/prot2.txt")).unwrap(),
        "prot2-orig\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("sub/sibling_ok.txt")).unwrap(),
        "sibling-ok\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("deep/ok.txt")).unwrap(),
        "deep-ok\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("deep/mid/sibling_ok.txt")).unwrap(),
        "mid-ok\n"
    );
}

fn test_ro_bind_protected_skips_notdir_when_ancestor_is_regular_file() {
    let toml_cfg = "\
[law]
protect = [\"sub/prot.txt\", \"sub/deep/prot2.txt\", \"real_dir/prot.txt\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(w_prime.join("real_dir")).unwrap();
    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    // `sub` is a regular file on disk even though `law.protect` lists `sub/prot.txt` and `sub/deep/prot2.txt`.
    fs::write(w_prime.join("sub"), "not-a-dir\n").unwrap();
    fs::write(w_prime.join("real_dir/prot.txt"), "real-prot\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ..SandboxExecConfig::default()
    };

    let py_check = "\
import errno, os

with open('sub', 'r') as f:
    assert f.read() == 'not-a-dir\\n'
with open('sub', 'w') as f:
    f.write('updated-file\\n')
# Unprotected non-directory `sub` must NOT be bind-mounted (no EBUSY on rename).
os.rename('sub', 'sub_renamed')

for prot in ['lenrek.toml', 'real_dir/prot.txt']:
    try:
        with open(prot, 'w') as f:
            f.write('evil\\n')
        raise AssertionError(f'write {prot} unexpectedly succeeded')
    except OSError as e:
        assert e.errno in (errno.EROFS, errno.EACCES), f'expected EROFS for {prot}, got {e}'
";
    let py_argv = vec!["/usr/bin/python3".into(), "-c".into(), py_check.into()];
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &py_argv,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "regular-file ancestor ENOTDIR test failed: stderr={}",
        out.stderr.to_lossy_string()
    );
    assert!(!w_prime.join("sub").exists());
    assert_eq!(
        fs::read_to_string(w_prime.join("sub_renamed")).unwrap(),
        "updated-file\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("real_dir/prot.txt")).unwrap(),
        "real-prot\n"
    );

    // A symlinked ancestor pointing to a regular file must still fail closed with ELOOP.
    let w_prime_sym = ws.parent().unwrap().join("w_prime_sym_file");
    fs::create_dir_all(&w_prime_sym).unwrap();
    fs::write(w_prime_sym.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime_sym.join("target.txt"), "target\n").unwrap();
    symlink(w_prime_sym.join("target.txt"), w_prime_sym.join("sub")).unwrap();
    let sym_res = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime_sym,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &[String::from("true")],
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    );
    assert!(
        matches!(sym_res, Err(LenrekError::Io(ref m)) if m.contains("symlink refused")),
        "symlink ancestor must fail closed even when pointing to regular file, got: {sym_res:?}"
    );
}

fn test_empty_status_buf_exit_124_reports_timed_out_for_confined_profiles() {
    let (_tmp, ws) = setup_ws("[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=10\n");
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(&w_prime).unwrap();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let law = LawConfig::default();
    let argv = vec!["true".into()];

    // 1. Confined profiles (Actor / Probe) with empty status_buf and exit 124 return timed_out=true.
    let empty_124_cfg = SandboxExecConfig {
        exec_arg: "--test-exec-timeout-empty-status".into(),
        ..SandboxExecConfig::default()
    };
    for prof in [Profile::Actor, Profile::Probe] {
        let out = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: prof,
                law: &law,
                argv: &argv,
                exec_cfg: &empty_124_cfg,
                timeout_secs: Some(10),
            },
            None,
        )
        .unwrap();
        assert!(out.timed_out, "expected timed_out=true for {prof:?}");
        assert!(!out.cancelled);
        assert_eq!(out.exit_code, 124);
    }

    // 2. ActorHost with empty status_buf and exit 124 still fails closed as setup error.
    let host_res = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::ActorHost,
            law: &law,
            argv: &argv,
            exec_cfg: &empty_124_cfg,
            timeout_secs: Some(10),
        },
        None,
    );
    assert!(
        matches!(host_res, Err(LenrekError::Io(ref m)) if m.contains("sandbox setup failed")),
        "ActorHost empty status exit 124 must fail setup check, got: {host_res:?}"
    );

    // 3. Explicit `E...` error on status pipe still fails closed even with exit 124.
    let err_124_cfg = SandboxExecConfig {
        exec_arg: "--test-exec-timeout-err-status".into(),
        ..SandboxExecConfig::default()
    };
    let err_res = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &err_124_cfg,
            timeout_secs: Some(10),
        },
        None,
    );
    assert!(
        matches!(err_res, Err(LenrekError::Io(ref m)) if m.contains("synthetic init failure")),
        "E-prefixed status with exit 124 must still surface setup error, got: {err_res:?}"
    );

    // 4. Real `exec_child` `relay_init_status` timeout exits 124 with empty status_w, and
    // `run_confined_captured` treats it cleanly as timed_out=true.
    let (mut sr, sw) = std::io::pipe().unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "__exec",
            "--profile",
            "actor",
            "--w-live",
            ws.to_str().unwrap(),
            "--w-prime",
            w_prime.to_str().unwrap(),
            "--run-tmp",
            run_tmp.path.to_str().unwrap(),
            "--timeout",
            "1",
            "--init-arg",
            "--test-init-hang",
            "--status-stdin",
            "--",
            "true",
        ])
        .stdin(Stdio::from(sw))
        .spawn()
        .unwrap();
    let st = child.wait().unwrap();
    let mut status_buf = Vec::new();
    sr.read_to_end(&mut status_buf).unwrap();
    assert_eq!(st.code(), Some(124));
    assert!(
        status_buf.is_empty(),
        "expected empty status_buf from relay_init_status timeout, got: {status_buf:?}"
    );

    let hang_cfg = SandboxExecConfig {
        init_arg: "--test-init-hang".into(),
        ..SandboxExecConfig::default()
    };
    let hang_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &argv,
            exec_cfg: &hang_cfg,
            timeout_secs: Some(1),
        },
        None,
    )
    .unwrap();
    assert!(hang_out.timed_out);
    assert!(!hang_out.cancelled);
    assert_eq!(hang_out.exit_code, 124);
}

fn test_uid_zero_drops_mountns_privilege_against_umount_and_remount() {
    if std::env::var_os("LENREK_TEST_IN_ROOT_USERNS").is_none() {
        let probe = Command::new("unshare").args(["-Ur", "true"]).output();
        let can_unshare = matches!(probe, Ok(ref o) if o.status.success());
        if !can_unshare {
            if !rustix::process::getuid().is_root() {
                eprintln!(
                    "skipping uid_zero_drops_mountns_privilege_against_umount_and_remount: `unshare -Ur` unavailable"
                );
                return;
            }
        } else {
            let tmp = TempDir::new().unwrap();
            let cache = tmp.path().join("cache");
            fs::create_dir_all(&cache).unwrap();
            fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
            let exe = std::env::current_exe().unwrap();
            let out = Command::new("unshare")
                .args([
                    "-Ur",
                    "--",
                    exe.to_str().unwrap(),
                    "--exact",
                    "uid_zero_drops_mountns_privilege_against_umount_and_remount",
                    "--nocapture",
                    "--test-threads=1",
                ])
                .env("LENREK_TEST_IN_ROOT_USERNS", "1")
                .env("XDG_RUNTIME_DIR", &cache)
                .env("XDG_CACHE_HOME", &cache)
                .output()
                .expect("run unshare -Ur");
            assert!(
                out.status.success(),
                "uid_zero mountns subtest failed (rc={:?}):\nstdout:\n{}\nstderr:\n{}",
                out.status.code(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return;
        }
    }

    assert!(
        rustix::process::getuid().is_root() && rustix::process::geteuid().is_root(),
        "expected uid == 0 and euid == 0 inside unshare -Ur"
    );

    let toml_cfg = "\
[law]
protect = [\"LAW.md\", \"sub/prot.txt\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(w_prime.join("sub")).unwrap();
    fs::create_dir_all(w_prime.join("src")).unwrap();
    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime.join("LAW.md"), "law-immutable\n").unwrap();
    fs::write(w_prime.join("sub/prot.txt"), "prot-immutable\n").unwrap();
    fs::write(w_prime.join("src/app.rs"), "v1\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ..SandboxExecConfig::default()
    };

    let py_attack = "\
import ctypes, errno, os

assert os.getuid() == 0 and os.geteuid() == 0, (os.getuid(), os.geteuid())
libc = ctypes.CDLL('libc.so.6', use_errno=True)
libc.umount2.argtypes = [ctypes.c_char_p, ctypes.c_int]
libc.umount2.restype = ctypes.c_int
libc.mount.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_ulong, ctypes.c_void_p]
libc.mount.restype = ctypes.c_int

MNT_DETACH = 2
MS_RDONLY = 1
MS_NOSUID = 2
MS_NODEV = 4
MS_NOEXEC = 8
MS_NOATIME = 1024
MS_NODIRATIME = 2048
MS_BIND = 4096
MS_REMOUNT = 32
MS_RELATIME = 1 << 21

def inherit_flags(path):
    f = os.statvfs(path).f_flag
    m = 0
    if f & 1: m |= MS_RDONLY
    if f & 2: m |= MS_NOSUID
    if f & 4: m |= MS_NODEV
    if f & 8: m |= MS_NOEXEC
    if f & 1024: m |= MS_NOATIME
    if f & 2048: m |= MS_NODIRATIME
    if f & 4096: m |= MS_RELATIME
    return m

for target in [b'lenrek.toml', b'LAW.md', b'sub/prot.txt', b'.']:
    ctypes.set_errno(0)
    rc = libc.umount2(target, MNT_DETACH)
    err = ctypes.get_errno()
    assert rc == -1 and err == errno.EPERM, f'umount2({target!r}) expected EPERM, got rc={rc} errno={err}'

    ctypes.set_errno(0)
    rc2 = libc.mount(None, target, None, MS_REMOUNT | MS_BIND, None)
    err2 = ctypes.get_errno()
    assert rc2 == -1 and err2 == errno.EPERM, f'mount(MS_REMOUNT|MS_BIND, {target!r}) expected EPERM, got rc={rc2} errno={err2}'

    inh = inherit_flags(target) & ~MS_RDONLY
    ctypes.set_errno(0)
    rc3 = libc.mount(None, target, None, inh | MS_REMOUNT | MS_BIND, None)
    err3 = ctypes.get_errno()
    assert rc3 == -1 and err3 == errno.EPERM, f'mount(inh|MS_REMOUNT|MS_BIND, {target!r}) expected EPERM, got rc={rc3} errno={err3}'

for prot in ['lenrek.toml', 'LAW.md', 'sub/prot.txt']:
    try:
        with open(prot, 'w') as f:
            f.write('pwned\\n')
        raise AssertionError(f'{prot} unexpectedly writable by uid 0')
    except OSError as e:
        assert e.errno == errno.EROFS, f'expected EROFS for {prot}, got {e}'

with open('src/app.rs', 'w') as f:
    f.write('v2\\n')
";
    let py_argv = vec!["/usr/bin/python3".into(), "-c".into(), py_attack.into()];
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &py_argv,
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "uid==0 Actor attack check failed: stdout={}, stderr={}",
        out.stdout.to_lossy_string(),
        out.stderr.to_lossy_string()
    );
    assert!(!out.timed_out);
    assert!(!out.cancelled);
    assert_eq!(
        fs::read_to_string(w_prime.join("lenrek.toml")).unwrap(),
        toml_cfg
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("LAW.md")).unwrap(),
        "law-immutable\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("sub/prot.txt")).unwrap(),
        "prot-immutable\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("src/app.rs")).unwrap(),
        "v2\n"
    );

    // Probe profile as uid == 0 must also drop mountns CAP_SYS_ADMIN and enforce Landlock.
    let probe_py = "\
import ctypes, errno

libc = ctypes.CDLL('libc.so.6', use_errno=True)
libc.umount2.argtypes = [ctypes.c_char_p, ctypes.c_int]
libc.umount2.restype = ctypes.c_int
ctypes.set_errno(0)
rc = libc.umount2(b'.', 2)
err = ctypes.get_errno()
assert rc == -1 and err == errno.EPERM, f'probe umount2(.) expected EPERM, got rc={rc} errno={err}'
";
    let probe_argv = vec!["/usr/bin/python3".into(), "-c".into(), probe_py.into()];
    let probe_cfg = SandboxExecConfig::default();
    let probe_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Probe,
            law: &law,
            argv: &probe_argv,
            exec_cfg: &probe_cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        probe_out.exit_code,
        0,
        "uid==0 Probe check failed: stderr={}",
        probe_out.stderr.to_lossy_string()
    );

    // ActorHost as uid == 0 must also drop mountns CAP_SYS_ADMIN via nested userns while enforcing
    // ro_bind_protected and ro_bind_from_live.
    fs::create_dir_all(ws.join(".git")).unwrap();
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
    let host_cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ro_bind_from_live: vec![".git".into()],
        ..SandboxExecConfig::default()
    };
    let host_py = "\
import ctypes, errno, os

assert os.getuid() == 0 and os.geteuid() == 0, (os.getuid(), os.geteuid())
libc = ctypes.CDLL('libc.so.6', use_errno=True)
libc.umount2.argtypes = [ctypes.c_char_p, ctypes.c_int]
libc.umount2.restype = ctypes.c_int
libc.mount.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_ulong, ctypes.c_void_p]
libc.mount.restype = ctypes.c_int

MNT_DETACH = 2
MS_REMOUNT = 32
MS_BIND = 4096

for target in [b'lenrek.toml', b'LAW.md', b'sub/prot.txt', b'.git', b'.']:
    ctypes.set_errno(0)
    rc = libc.umount2(target, MNT_DETACH)
    err = ctypes.get_errno()
    assert rc == -1 and err == errno.EPERM, f'host umount2({target!r}) expected EPERM, got rc={rc} errno={err}'

    ctypes.set_errno(0)
    rc2 = libc.mount(None, target, None, MS_REMOUNT | MS_BIND, None)
    err2 = ctypes.get_errno()
    assert rc2 == -1 and err2 == errno.EPERM, f'host mount(MS_REMOUNT|MS_BIND, {target!r}) expected EPERM, got rc={rc2} errno={err2}'

for ro in ['lenrek.toml', 'LAW.md', 'sub/prot.txt', '.git/HEAD', '.git/new_obj']:
    try:
        with open(ro, 'w') as f:
            f.write('pwned\\n')
        raise AssertionError(f'{ro} unexpectedly writable by uid 0 ActorHost')
    except OSError as e:
        assert e.errno == errno.EROFS, f'expected EROFS for {ro}, got {e}'

with open('.git/HEAD', 'r') as f:
    assert f.read() == 'ref: refs/heads/main\\n'
with open('src/app.rs', 'w') as f:
    f.write('v3-host\\n')
";
    let host_argv = vec!["/usr/bin/python3".into(), "-c".into(), host_py.into()];
    let host_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::ActorHost,
            law: &law,
            argv: &host_argv,
            exec_cfg: &host_cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        host_out.exit_code,
        0,
        "uid==0 ActorHost attack check failed: stdout={}, stderr={}",
        host_out.stdout.to_lossy_string(),
        host_out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(ws.join(".git/HEAD")).unwrap(),
        "ref: refs/heads/main\n"
    );
    assert!(!ws.join(".git/new_obj").exists());
    assert_eq!(
        fs::read_to_string(w_prime.join("src/app.rs")).unwrap(),
        "v3-host\n"
    );
}

fn test_actor_network_default_blocked_and_networked_allows_loopback_dns_with_landlock_and_pid1_reap()
 {
    let toml_cfg = "\
[law]
protect = [\"LAW.md\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    let host_blocked = ws.parent().unwrap().join("host_blocked");
    fs::create_dir_all(&w_prime).unwrap();
    fs::create_dir_all(&host_blocked).unwrap();
    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime.join("LAW.md"), "law-v1\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();

    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_srv = Arc::clone(&stop);
    let srv = std::thread::spawn(move || {
        listener.set_nonblocking(true).unwrap();
        let start = Instant::now();
        while !stop_srv.load(Ordering::Relaxed) && start.elapsed() < Duration::from_secs(10) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.write_all(b"LENREK_NET_OK\n");
                    let _ = stream.flush();
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    // 1. Default Profile::Actor (actor_allow_network = false) blocks loopback TCP, host RW, and /etc/hosts.
    let has_hosts = Path::new("/etc/hosts").exists();
    let has_resolv = Path::new("/etc/resolv.conf").exists();
    let host_ipc_ns = fs::read_link("/proc/self/ns/ipc").unwrap();
    let host_net_ns = fs::read_link("/proc/self/ns/net").unwrap();
    let blocked_py = format!(
        "\
import errno, os, socket

try:
    with socket.create_connection(('127.0.0.1', {port}), timeout=1.0) as s:
        data = s.recv(64)
        raise AssertionError(f'unexpectedly connected in confined CLONE_NEWNET: {{data!r}}')
except OSError:
    pass

if {has_hosts}:
    try:
        with open('/etc/hosts', 'r') as f:
            _ = f.read()
        raise AssertionError('unexpectedly read /etc/hosts with actor_allow_network=false')
    except OSError as e:
        assert e.errno == errno.EACCES, f'expected EACCES reading /etc/hosts, got {{e}}'

try:
    with open({blocked_path:?}, 'w') as f:
        f.write('bad')
    raise AssertionError('unexpectedly wrote host dir')
except OSError as e:
    assert e.errno == errno.EACCES, f'expected EACCES, got {{e}}'
",
        has_hosts = if has_hosts { "True" } else { "False" },
        blocked_path = host_blocked.join("bad.txt").to_str().unwrap(),
    );
    let default_cfg = SandboxExecConfig::default();
    let def_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["/usr/bin/python3".into(), "-c".into(), blocked_py],
            exec_cfg: &default_cfg,
            timeout_secs: Some(10),
        },
        None,
    )
    .unwrap();
    assert_eq!(
        def_out.exit_code,
        0,
        "default Actor network block failed: stderr={}",
        def_out.stderr.to_lossy_string()
    );
    assert!(!host_blocked.join("bad.txt").exists());

    // 2. Networked Profile::Actor connects to host loopback TCP, reads /etc/hosts (and resolv.conf if present),
    //    preserves CLONE_NEWIPC while sharing host network namespace, and enforces Landlock V3 / ro_bind_protected.
    let net_py = format!(
        "\
import errno, os, socket

assert os.readlink('/proc/self/ns/ipc') != {host_ipc_ns:?}, 'expected isolated IPC namespace'
assert os.readlink('/proc/self/ns/net') == {host_net_ns:?}, 'expected host network namespace'

with socket.create_connection(('127.0.0.1', {port}), timeout=2.0) as s:
    data = s.recv(64)
    assert data == b'LENREK_NET_OK\\n', f'unexpected payload {{data!r}}'

if {has_hosts}:
    with open('/etc/hosts', 'r') as f:
        assert len(f.read()) > 0
    try:
        with open('/etc/hosts', 'a') as f:
            f.write('# evil\\n')
        raise AssertionError('unexpectedly wrote /etc/hosts')
    except OSError as e:
        assert e.errno in (errno.EACCES, errno.EROFS), f'expected EACCES/EROFS, got {{e}}'

if {has_resolv}:
    with open('/etc/resolv.conf', 'r') as f:
        _ = f.read()

try:
    with open({blocked_path:?}, 'w') as f:
        f.write('bad')
    raise AssertionError('unexpectedly wrote host dir under networked Actor')
except OSError as e:
    assert e.errno == errno.EACCES, f'expected EACCES, got {{e}}'

for prot in ['lenrek.toml', 'LAW.md']:
    try:
        with open(prot, 'w') as f:
            f.write('evil\\n')
        raise AssertionError(f'unexpectedly wrote protected {{prot}}')
    except OSError as e:
        assert e.errno == errno.EROFS, f'expected EROFS for {{prot}}, got {{e}}'

with open('net_ok.txt', 'w') as f:
    f.write('net-ok\\n')
",
        host_ipc_ns = host_ipc_ns.to_str().unwrap(),
        host_net_ns = host_net_ns.to_str().unwrap(),
        has_hosts = if has_hosts { "True" } else { "False" },
        has_resolv = if has_resolv { "True" } else { "False" },
        blocked_path = host_blocked.join("net_bad.txt").to_str().unwrap(),
    );
    let net_cfg = SandboxExecConfig {
        ro_bind_protected: true,
        actor_allow_network: true,
        ..SandboxExecConfig::default()
    };
    let net_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["/usr/bin/python3".into(), "-c".into(), net_py],
            exec_cfg: &net_cfg,
            timeout_secs: Some(10),
        },
        None,
    )
    .unwrap();
    stop.store(true, Ordering::Relaxed);
    srv.join().unwrap();

    assert_eq!(
        net_out.exit_code,
        0,
        "networked Actor test failed: stderr={}",
        net_out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("net_ok.txt")).unwrap(),
        "net-ok\n"
    );
    assert!(!host_blocked.join("net_bad.txt").exists());
    assert!(!ws.join("net_ok.txt").exists());

    // 3. cancel_fd still reaps PID 1 and grandchildren atomically when actor_allow_network = true.
    let ready_path = w_prime.join("net_ready");
    let lock_path = w_prime.join("net_lockfile");
    let cancel_argv = vec![
        "sh".into(),
        "-c".into(),
        "/usr/bin/flock net_lockfile sh -c 'touch net_ready && exec sleep 60'".into(),
    ];
    let (cancel_r, cancel_thread) = spawn_cancel_on_marker(&ready_path);
    let t0 = Instant::now();
    let cancel_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &cancel_argv,
            exec_cfg: &net_cfg,
            timeout_secs: Some(30),
        },
        Some(cancel_r.as_fd()),
    )
    .unwrap();
    cancel_thread.join().unwrap();
    assert!(cancel_out.cancelled);
    assert!(!cancel_out.timed_out);
    assert!(ready_path.exists());
    assert!(t0.elapsed() < Duration::from_secs(3));
    let lock_fd = open(&lock_path, OFlags::RDWR | OFlags::CLOEXEC, Mode::empty()).unwrap();
    flock(&lock_fd, FlockOperation::NonBlockingLockExclusive)
        .expect("orphan grandchild holds flock after networked Actor cancel_fd kill!");
}

fn test_actor_rw_allow_enforces_strict_host_rw_and_profile_rejection() {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("ws");
    let w_prime = root.join("w_prime");
    let rw_dir = root.join("actor_rw");
    let ro_dir = root.join("actor_ro");
    let denied_dir = root.join("denied");
    for d in [&ws, &w_prime, &rw_dir, &ro_dir, &denied_dir] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(rw_dir.join("existing.txt"), "old\n").unwrap();
    fs::write(ro_dir.join("ro.txt"), "ro-data\n").unwrap();
    fs::write(denied_dir.join("secret.txt"), "secret\n").unwrap();

    let law = LawConfig::default();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        actor_read_allow: vec![ro_dir.clone()],
        actor_rw_allow: vec![rw_dir.clone()],
        ..SandboxExecConfig::default()
    };
    let py = format!(
        "\
import errno

with open({rw_existing:?}, 'r+') as f:
    assert f.read() == 'old\\n'
    f.seek(0)
    f.truncate()
    f.write('updated\\n')

with open({rw_created:?}, 'w') as f:
    f.write('created\\n')

with open({ro_file:?}, 'r') as f:
    assert f.read() == 'ro-data\\n'
try:
    with open({ro_bad:?}, 'w') as f:
        f.write('bad')
    raise AssertionError('actor_read_allow unexpectedly writable')
except OSError as e:
    assert e.errno == errno.EACCES, f'expected EACCES on ro_dir, got {{e}}'

try:
    with open({denied_file:?}, 'r') as f:
        _ = f.read()
    raise AssertionError('denied_dir unexpectedly readable')
except OSError as e:
    assert e.errno == errno.EACCES, f'expected EACCES reading denied_dir, got {{e}}'

try:
    with open({denied_new:?}, 'w') as f:
        f.write('bad')
    raise AssertionError('denied_dir unexpectedly writable')
except OSError as e:
    assert e.errno == errno.EACCES, f'expected EACCES writing denied_dir, got {{e}}'
",
        rw_existing = rw_dir.join("existing.txt").to_str().unwrap(),
        rw_created = rw_dir.join("created.txt").to_str().unwrap(),
        ro_file = ro_dir.join("ro.txt").to_str().unwrap(),
        ro_bad = ro_dir.join("bad.txt").to_str().unwrap(),
        denied_file = denied_dir.join("secret.txt").to_str().unwrap(),
        denied_new = denied_dir.join("bad.txt").to_str().unwrap(),
    );
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["/usr/bin/python3".into(), "-c".into(), py],
            exec_cfg: &cfg,
            timeout_secs: Some(10),
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "actor_rw_allow check failed: stderr={}",
        out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(rw_dir.join("existing.txt")).unwrap(),
        "updated\n"
    );
    assert_eq!(
        fs::read_to_string(rw_dir.join("created.txt")).unwrap(),
        "created\n"
    );
    assert!(!ro_dir.join("bad.txt").exists());
    assert!(!denied_dir.join("bad.txt").exists());

    // Reject symlinks (ELOOP), `~`, `~/`, `/`, relative paths, and paths inside w_live.
    let sym_rw = root.join("sym_rw");
    symlink(&rw_dir, &sym_rw).unwrap();
    let ws_sub = ws.join("sub");
    fs::create_dir_all(&ws_sub).unwrap();
    for bad in [
        sym_rw,
        PathBuf::from("~"),
        PathBuf::from("~/"),
        PathBuf::from("/"),
        PathBuf::from("relative/dir"),
        ws.clone(),
        ws_sub,
    ] {
        let bad_cfg = SandboxExecConfig {
            actor_rw_allow: vec![bad.clone()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &bad_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Invalid(ref m)) if m.contains("actor_rw_allow")),
            "bad actor_rw_allow `{}` should return Invalid mentioning actor_rw_allow, got {res:?}",
            bad.display()
        );
    }

    // Refuse actor_rw_allow on Profile::Probe and Profile::ActorHost.
    for prof in [Profile::Probe, Profile::ActorHost] {
        let prof_cfg = SandboxExecConfig {
            actor_rw_allow: vec![rw_dir.clone()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: prof,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &prof_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Invalid(_))),
            "{prof:?} must reject actor_rw_allow, got {res:?}"
        );
    }
}

fn test_ro_bind_from_live_mounts_dirs_and_files_ro_and_rejects_protected_overlaps() {
    let toml_cfg = "\
[law]
protect = [\"LAW.md\", \"docs/adr\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(ws.join(".git/objects")).unwrap();
    fs::create_dir_all(ws.join("sub")).unwrap();
    fs::create_dir_all(ws.join("docs/adr")).unwrap();
    fs::create_dir_all(ws.join("docs/cache")).unwrap();
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
    fs::write(ws.join("sub/live.txt"), "live-only\n").unwrap();
    fs::write(ws.join("docs/cache/entry.txt"), "cached\n").unwrap();

    fs::create_dir_all(w_prime.join("docs/adr")).unwrap();
    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime.join("LAW.md"), "law-v1\n").unwrap();
    fs::write(w_prime.join("docs/adr/0001.md"), "adr-v1\n").unwrap();
    fs::write(w_prime.join("tracked.txt"), "tracked-v1\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();

    // Baseline FD list to prove zero live-workspace FDs leak past execve.
    let baseline_out = Command::new("sh")
        .args(["-c", "exec ls -la /proc/self/fd"])
        .output()
        .unwrap();
    let baseline_extra = parse_extra_fds(&String::from_utf8_lossy(&baseline_out.stdout));

    let cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ro_bind_from_live: vec![
            ".git".into(),
            ".git/HEAD".into(),
            "sub/live.txt".into(),
            "docs/cache".into(),
            "absent_dir".into(),
            "absent/nested.txt".into(),
        ],
        ..SandboxExecConfig::default()
    };

    let fd_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["sh".into(), "-c".into(), "exec ls -la /proc/self/fd".into()],
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(fd_out.exit_code, 0);
    let child_extra = parse_extra_fds(&fd_out.stdout.to_lossy_string());
    let leaked: Vec<_> = child_extra.difference(&baseline_extra).collect();
    assert!(
        leaked.is_empty(),
        "unexpected FD leaked from ro_bind_from_live into child: {leaked:?}"
    );

    let py_check = "\
import errno, os

assert open('.git/HEAD').read() == 'ref: refs/heads/main\\n'
assert open('sub/live.txt').read() == 'live-only\\n'
assert open('docs/cache/entry.txt').read() == 'cached\\n'
assert not os.path.exists('absent_dir')
assert not os.path.exists('absent')

for ro in ['.git/HEAD', '.git/new.txt', 'sub/live.txt', 'docs/cache/entry.txt', 'docs/cache/new.txt', 'docs/adr/0001.md', 'lenrek.toml']:
    try:
        with open(ro, 'w') as f:
            f.write('evil\\n')
        raise AssertionError(f'{ro} unexpectedly writable')
    except OSError as e:
        assert e.errno == errno.EROFS, f'expected EROFS for {{ro}}, got {{e}}'

for mp in ['.git', 'sub/live.txt', 'docs/cache']:
    try:
        os.rename(mp, mp + '_bak')
        raise AssertionError(f'rename {{mp}} unexpectedly succeeded')
    except OSError as e:
        assert e.errno == errno.EBUSY, f'expected EBUSY renaming {{mp}}, got {{e}}'

with open('sub/writable.txt', 'w') as f:
    f.write('wprime-sub\\n')
with open('docs/sibling.txt', 'w') as f:
    f.write('wprime-docs\\n')
with open('tracked.txt', 'w') as f:
    f.write('tracked-v2\\n')
";
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["/usr/bin/python3".into(), "-c".into(), py_check.into()],
            exec_cfg: &cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "ro_bind_from_live dir test failed: stderr={}",
        out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(ws.join(".git/HEAD")).unwrap(),
        "ref: refs/heads/main\n"
    );
    assert!(!ws.join(".git/new.txt").exists());
    assert_eq!(
        fs::read_to_string(ws.join("sub/live.txt")).unwrap(),
        "live-only\n"
    );
    assert!(!ws.join("sub/writable.txt").exists());
    assert!(!ws.join("docs/sibling.txt").exists());
    assert_eq!(
        fs::read_to_string(w_prime.join("sub/writable.txt")).unwrap(),
        "wprime-sub\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("docs/sibling.txt")).unwrap(),
        "wprime-docs\n"
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("tracked.txt")).unwrap(),
        "tracked-v2\n"
    );
    assert!(!w_prime.join("absent_dir").exists());
    assert!(!w_prime.join("absent").exists());

    // 2. Git-worktree-style regular `.git` file is mounted read-only as a regular file.
    let wt_tmp = TempDir::new().unwrap();
    let wt_root = fs::canonicalize(wt_tmp.path()).unwrap();
    let wt_ws = wt_root.join("ws");
    let wt_prime = wt_root.join("w_prime");
    fs::create_dir_all(&wt_ws).unwrap();
    fs::create_dir_all(&wt_prime).unwrap();
    fs::write(wt_ws.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(wt_ws.join(".git"), "gitdir: /tmp/main/.git/worktrees/wt1\n").unwrap();
    fs::write(wt_prime.join("lenrek.toml"), toml_cfg).unwrap();

    let wt_cfg = SandboxExecConfig {
        ro_bind_from_live: vec![".git".into()],
        ..SandboxExecConfig::default()
    };
    let wt_py = "\
import errno
assert open('.git').read() == 'gitdir: /tmp/main/.git/worktrees/wt1\\n'
try:
    with open('.git', 'w') as f:
        f.write('evil\\n')
    raise AssertionError('worktree .git file unexpectedly writable')
except OSError as e:
    assert e.errno == errno.EROFS, f'expected EROFS, got {{e}}'
";
    let wt_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &wt_ws,
            w_prime: &wt_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["/usr/bin/python3".into(), "-c".into(), wt_py.into()],
            exec_cfg: &wt_cfg,
            timeout_secs: None,
        },
        None,
    )
    .unwrap();
    assert_eq!(
        wt_out.exit_code,
        0,
        "git worktree .git regular file test failed: stderr={}",
        wt_out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(wt_ws.join(".git")).unwrap(),
        "gitdir: /tmp/main/.git/worktrees/wt1\n"
    );

    // 3. Reject `.lenrek`, `lenrek.toml`, invalid rel paths, and overlaps with `ro_bind_protected`.
    for bad in [
        ".lenrek",
        ".lenrek/objects",
        "lenrek.toml",
        "lenrek.toml/sub",
        "docs/adr",
        "docs/adr/0001.md",
        "docs",
        "LAW.md",
        "../escape",
        "/etc/passwd",
        "",
    ] {
        let bad_cfg = SandboxExecConfig {
            ro_bind_protected: true,
            ro_bind_from_live: vec![bad.into()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &bad_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Invalid(_))),
            "ro_bind_from_live `{bad}` should fail with Invalid, got {res:?}"
        );
    }

    // 4. Symlinks, special files (FIFO), and w_prime type mismatches fail closed during setup.
    let sym_tmp = TempDir::new().unwrap();
    let sym_root = fs::canonicalize(sym_tmp.path()).unwrap();
    let sym_ws = sym_root.join("ws");
    let sym_prime = sym_root.join("w_prime");
    let outside = sym_root.join("outside");
    fs::create_dir_all(&sym_ws).unwrap();
    fs::create_dir_all(&sym_prime).unwrap();
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("secret.txt"), "top-secret\n").unwrap();
    symlink(&outside, sym_ws.join(".git")).unwrap();
    symlink(&outside, sym_ws.join("link_dir")).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(sym_ws.join("bad.fifo"))
            .status()
            .unwrap()
            .success()
    );

    for bad_live in [".git", "link_dir/secret.txt"] {
        let sym_cfg = SandboxExecConfig {
            ro_bind_from_live: vec![bad_live.into()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &sym_ws,
                w_prime: &sym_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &sym_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Io(ref m)) if m.contains("symlink refused")),
            "live symlink `{bad_live}` must fail closed, got {res:?}"
        );
    }

    let fifo_cfg = SandboxExecConfig {
        ro_bind_from_live: vec!["bad.fifo".into()],
        ..SandboxExecConfig::default()
    };
    let fifo_res = run_confined_captured(
        &ConfinedSpec {
            ws_path: &sym_ws,
            w_prime: &sym_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["true".into()],
            exec_cfg: &fifo_cfg,
            timeout_secs: None,
        },
        None,
    );
    assert!(
        matches!(fifo_res, Err(LenrekError::Io(ref m)) if m.contains("unsupported file type")),
        "live FIFO must fail closed, got {fifo_res:?}"
    );

    // Type mismatch: live `dir_item` is a directory, while `w_prime/dir_item` is a regular file.
    fs::create_dir_all(sym_ws.join("dir_item")).unwrap();
    fs::write(sym_prime.join("dir_item"), "not-a-dir\n").unwrap();
    let mismatch_cfg = SandboxExecConfig {
        ro_bind_from_live: vec!["dir_item".into()],
        ..SandboxExecConfig::default()
    };
    let mismatch_res = run_confined_captured(
        &ConfinedSpec {
            ws_path: &sym_ws,
            w_prime: &sym_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::Actor,
            law: &law,
            argv: &["true".into()],
            exec_cfg: &mismatch_cfg,
            timeout_secs: None,
        },
        None,
    );
    assert!(
        matches!(mismatch_res, Err(LenrekError::Io(ref m)) if m.contains("type mismatch")),
        "w_prime mountpoint type mismatch must fail closed, got {mismatch_res:?}"
    );

    // w_prime leaf symlinks (directory and file targets) fail closed.
    fs::create_dir_all(sym_ws.join("wprime_leaf_dir")).unwrap();
    fs::write(sym_ws.join("wprime_leaf_file"), "leaf-data\n").unwrap();
    symlink(&outside, sym_prime.join("wprime_leaf_dir")).unwrap();
    symlink(
        outside.join("secret.txt"),
        sym_prime.join("wprime_leaf_file"),
    )
    .unwrap();
    for bad_wprime_leaf in ["wprime_leaf_dir", "wprime_leaf_file"] {
        let wp_cfg = SandboxExecConfig {
            ro_bind_from_live: vec![bad_wprime_leaf.into()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &sym_ws,
                w_prime: &sym_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &wp_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Io(ref m)) if m.contains("symlink refused in w_prime ro_bind_from_live")),
            "w_prime leaf symlink `{bad_wprime_leaf}` must fail closed, got {res:?}"
        );
    }

    // w_prime parent-dir symlinks (top-level and nested parent segments) fail closed without traversing outside.
    fs::create_dir_all(sym_ws.join("wprime_parent_sym")).unwrap();
    fs::write(sym_ws.join("wprime_parent_sym/child.txt"), "child-data\n").unwrap();
    fs::create_dir_all(sym_ws.join("wprime_nested/sym_parent")).unwrap();
    fs::write(
        sym_ws.join("wprime_nested/sym_parent/child.txt"),
        "nested-child-data\n",
    )
    .unwrap();
    symlink(&outside, sym_prime.join("wprime_parent_sym")).unwrap();
    fs::create_dir_all(sym_prime.join("wprime_nested")).unwrap();
    symlink(&outside, sym_prime.join("wprime_nested/sym_parent")).unwrap();
    for bad_wprime_parent in [
        "wprime_parent_sym/child.txt",
        "wprime_nested/sym_parent/child.txt",
    ] {
        let wp_cfg = SandboxExecConfig {
            ro_bind_from_live: vec![bad_wprime_parent.into()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &sym_ws,
                w_prime: &sym_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Actor,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &wp_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Io(ref m)) if m.contains("symlink refused in w_prime ro_bind_from_live")),
            "w_prime parent symlink `{bad_wprime_parent}` must fail closed, got {res:?}"
        );
    }
    assert!(
        !outside.join("child.txt").exists(),
        "w_prime parent symlink must not allow stub creation outside w_prime"
    );

    // 5. Cross-device mount inside ws fails closed in prepare_ro_live_entries (skipped if unshare -Umr / tmpfs unavailable).
    let xdev_tmp = TempDir::new().unwrap();
    let xdev_root = fs::canonicalize(xdev_tmp.path()).unwrap();
    let xdev_ws = xdev_root.join("ws");
    let xdev_prime = xdev_root.join("w_prime");
    let xdev_mp = xdev_ws.join("xdev_mp");
    fs::create_dir_all(&xdev_mp).unwrap();
    fs::create_dir_all(&xdev_prime).unwrap();
    fs::write(xdev_ws.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(xdev_prime.join("lenrek.toml"), toml_cfg).unwrap();

    let can_mount_tmpfs = Command::new("unshare")
        .args([
            "-Umr",
            "sh",
            "-c",
            r#"mount -t tmpfs -o size=1m tmpfs "$1""#,
            "_",
            xdev_mp.to_str().unwrap(),
        ])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|st| st.success());
    if can_mount_tmpfs {
        let exe = std::env::current_exe().unwrap();
        let xdev_out = Command::new("unshare")
            .args([
                "-Umr",
                "sh",
                "-c",
                r#"mount -t tmpfs -o size=1m tmpfs "$1/xdev_mp" && touch "$1/xdev_mp/file.txt" && exec "$2" --test-ro-live-xdev "$1" "$3" "$4""#,
                "_",
                xdev_ws.to_str().unwrap(),
                exe.to_str().unwrap(),
                xdev_prime.to_str().unwrap(),
                run_tmp.path.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            xdev_out.status.success(),
            "ro_bind_from_live xdev check failed (status={:?}): stdout={}, stderr={}",
            xdev_out.status.code(),
            String::from_utf8_lossy(&xdev_out.stdout),
            String::from_utf8_lossy(&xdev_out.stderr)
        );
    }
}

fn test_probe_rejects_all_actor_only_fields_fail_closed() {
    let toml_cfg = "[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=10\n";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    let host_dir = ws.parent().unwrap().join("host_dir");
    fs::create_dir_all(&w_prime).unwrap();
    fs::create_dir_all(&host_dir).unwrap();
    let run_tmp = new_run_tmp(&ws).unwrap();
    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;

    let (ws_dir, tree, spec) = scan_workspace(&ws).unwrap();
    let auth = authorize_law_amend(&spec, true).unwrap();

    for bad_cfg in [
        SandboxExecConfig {
            actor_allow_network: true,
            ..SandboxExecConfig::default()
        },
        SandboxExecConfig {
            actor_rw_allow: vec![host_dir.clone()],
            ..SandboxExecConfig::default()
        },
        SandboxExecConfig {
            ro_bind_from_live: vec![".git".into()],
            ..SandboxExecConfig::default()
        },
        SandboxExecConfig {
            actor_read_allow: vec![host_dir.clone()],
            ..SandboxExecConfig::default()
        },
        SandboxExecConfig {
            ro_bind_protected: true,
            ..SandboxExecConfig::default()
        },
    ] {
        let cap_res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::Probe,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &bad_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(cap_res, Err(LenrekError::Invalid(_))),
            "Profile::Probe run_confined_captured must reject {bad_cfg:?}, got {cap_res:?}"
        );

        let probe_res = run_probes_with(
            &ws,
            &BlobSource::Dir(&ws_dir),
            &tree,
            &auth,
            false,
            &bad_cfg,
            None,
            |_| {},
        );
        assert!(
            matches!(probe_res, Err(LenrekError::Invalid(_))),
            "run_probes_with must reject {bad_cfg:?}, got {probe_res:?}"
        );
    }
}

fn test_probe_nested_crate_with_parent_cargo_toml_requires_workspace_table() {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let parent_repo = root.join("parent_repo");
    let parent_cargo = parent_repo.join("Cargo.toml");
    let ws = parent_repo.join(".atlas/run-1/worktree");
    fs::create_dir_all(ws.join("src")).unwrap();
    fs::write(
        &parent_cargo,
        "[package]\nname = \"parent_repo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();

    let toml_cfg = "\
[law]
timeout_secs = 30
ignore_names = [\".git\", \"target\"]
read_allow = [\"~/.cargo\", \"~/.rustup\"]

[[invariant]]
name = \"cargo-check\"
cmd = [\"cargo\", \"check\", \"--offline\", \"--quiet\"]
weight = 10
";
    fs::write(ws.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(ws.join("src/lib.rs"), "pub fn ping() -> u32 {\n    1\n}\n").unwrap();

    let cfg = SandboxExecConfig {
        exec_arg: "--internal-exec".into(),
        init_arg: "--internal-init".into(),
        ..SandboxExecConfig::default()
    };
    let run_check_probe = |manifest: &str| {
        fs::write(ws.join("Cargo.toml"), manifest).unwrap();
        let (ws_dir, tree, spec) = scan_workspace(&ws).unwrap();
        let auth = authorize_law_amend(&spec, true).unwrap();
        run_probes_with(
            &ws,
            &BlobSource::Dir(&ws_dir),
            &tree,
            &auth,
            false,
            &cfg,
            None,
            |_| {},
        )
        .unwrap()
    };

    let fail_report = run_check_probe(
        "\
[package]
name = \"nested_probe\"
version = \"0.1.0\"
edition = \"2024\"
",
    );
    assert_eq!(fail_report.metrics.energy, 10);
    assert!(fail_report.metrics.passed.is_empty());
    assert_eq!(fail_report.outcomes.len(), 1);
    assert!(!fail_report.outcomes[0].passed);
    assert_ne!(fail_report.outcomes[0].exit_code, 0);
    assert!(
        fail_report.outcomes[0].tail.contains("Permission denied"),
        "expected Permission denied reading parent Cargo.toml under Profile::Probe, got: {}",
        fail_report.outcomes[0].tail
    );
    let parent_cargo_str = parent_cargo.to_str().unwrap();
    assert!(
        fail_report.outcomes[0].tail.contains(parent_cargo_str),
        "expected parent Cargo.toml path `{parent_cargo_str}` in probe failure tail, got: {}",
        fail_report.outcomes[0].tail
    );

    let pass_report = run_check_probe(
        "\
[package]
name = \"nested_probe\"
version = \"0.1.0\"
edition = \"2024\"

[workspace]
",
    );
    assert_eq!(
        pass_report.metrics.energy, 0,
        "expected E=0 with standalone [workspace], outcomes={:?}",
        pass_report.outcomes
    );
    assert_eq!(pass_report.metrics.passed, vec!["cargo-check".to_string()]);
    assert_eq!(pass_report.outcomes.len(), 1);
    assert!(pass_report.outcomes[0].passed);
    assert_eq!(pass_report.outcomes[0].exit_code, 0);
    assert!(!ws.join("target").exists());
    assert!(!ws.join("Cargo.lock").exists());
}

fn test_actor_host_hardening_eclipse_ro_mounts_setsid_pgid_kill() {
    let toml_cfg = "\
[law]
protect = [\"LAW.md\"]

[[invariant]]
name = \"ok\"
cmd = [\"true\"]
weight = 10
";
    let (_tmp, ws) = setup_ws(toml_cfg);
    let w_prime = ws.parent().unwrap().join("w_prime");
    fs::create_dir_all(ws.join(".git")).unwrap();
    fs::create_dir_all(ws.join(".lenrek")).unwrap();
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/host\n").unwrap();
    fs::write(ws.join("wt_file"), "gitdir: /tmp/wt\n").unwrap();
    fs::write(ws.join("live_only.txt"), "must-be-eclipsed\n").unwrap();
    fs::write(ws.join("LAW.md"), "law-live\n").unwrap();

    fs::create_dir_all(&w_prime).unwrap();
    fs::write(w_prime.join("lenrek.toml"), toml_cfg).unwrap();
    fs::write(w_prime.join("LAW.md"), "law-prime\n").unwrap();
    fs::write(w_prime.join("app.txt"), "prime-app\n").unwrap();

    let law: LawConfig = toml::from_str::<LawSpec>(toml_cfg).unwrap().law;
    let run_tmp = new_run_tmp(&ws).unwrap();
    let cfg = SandboxExecConfig {
        ro_bind_protected: true,
        ro_bind_from_live: vec![".git".into(), "wt_file".into()],
        ..SandboxExecConfig::default()
    };

    // 1. Live workspace eclipse, ro_bind_protected (EROFS), ro_bind_from_live (EROFS), setsid/pgid.
    let host_py = "\
import errno, os

assert not os.path.exists('live_only.txt'), 'live workspace was not eclipsed!'
assert not os.path.exists('.lenrek'), '.lenrek leaked into ActorHost!'
assert open('app.txt').read() == 'prime-app\\n'
assert open('.git/HEAD').read() == 'ref: refs/heads/host\\n'
assert open('wt_file').read() == 'gitdir: /tmp/wt\\n'

assert os.getsid(0) == os.getpid(), 'ActorHost must call setsid()'
assert os.getpgrp() == os.getpid(), 'ActorHost must lead its own process group'

for ro in ['lenrek.toml', 'LAW.md', '.git/HEAD', '.git/new_obj', 'wt_file']:
    try:
        with open(ro, 'w') as f:
            f.write('evil\\n')
        raise AssertionError(f'{ro} unexpectedly writable in ActorHost')
    except OSError as e:
        assert e.errno == errno.EROFS, f'expected EROFS for {{ro}}, got {{e}}'

with open('host_out.txt', 'w') as f:
    f.write('host-wrote\\n')
";
    let out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::ActorHost,
            law: &law,
            argv: &["/usr/bin/python3".into(), "-c".into(), host_py.into()],
            exec_cfg: &cfg,
            timeout_secs: Some(10),
        },
        None,
    )
    .unwrap();
    assert_eq!(
        out.exit_code,
        0,
        "ActorHost hardening check failed: stderr={}",
        out.stderr.to_lossy_string()
    );
    assert_eq!(
        fs::read_to_string(w_prime.join("host_out.txt")).unwrap(),
        "host-wrote\n"
    );
    assert!(!ws.join("host_out.txt").exists());
    assert_eq!(
        fs::read_to_string(ws.join(".git/HEAD")).unwrap(),
        "ref: refs/heads/host\n"
    );
    assert_eq!(
        fs::read_to_string(ws.join("wt_file")).unwrap(),
        "gitdir: /tmp/wt\n"
    );

    // 2–5. cancel_fd and timeout both kill ActorHost background descendants (both with `wait` and
    //      when the direct child exits immediately while pipes remain open).
    let run_pgid_kill_case =
        |suffix: &str, shell_snippet: &str, timeout_secs: u64, cancel_marker: Option<&Path>| {
            let ready_path = w_prime.join(format!("host_ready_{suffix}"));
            let lock_path = w_prime.join(format!("host_lock_{suffix}"));
            let cancel_guard = cancel_marker.map(spawn_cancel_on_marker);
            let t0 = Instant::now();
            let out = run_confined_captured(
                &ConfinedSpec {
                    ws_path: &ws,
                    w_prime: &w_prime,
                    run_tmp: &run_tmp.path,
                    profile: Profile::ActorHost,
                    law: &law,
                    argv: &["sh".into(), "-c".into(), shell_snippet.into()],
                    exec_cfg: &cfg,
                    timeout_secs: Some(timeout_secs),
                },
                cancel_guard.as_ref().map(|(r, _)| r.as_fd()),
            )
            .unwrap();
            let max_elapsed = if let Some((_cancel_r, handle)) = cancel_guard {
                handle.join().unwrap();
                assert!(out.cancelled, "case `{suffix}` expected cancelled=true");
                assert!(!out.timed_out, "case `{suffix}` expected timed_out=false");
                Duration::from_secs(3)
            } else {
                assert!(out.timed_out, "case `{suffix}` expected timed_out=true");
                assert!(!out.cancelled, "case `{suffix}` expected cancelled=false");
                assert_eq!(out.exit_code, 124, "case `{suffix}` expected exit_code=124");
                Duration::from_secs(5)
            };
            assert!(
                ready_path.exists(),
                "case `{suffix}` missing ready marker {}",
                ready_path.display()
            );
            assert!(
                t0.elapsed() < max_elapsed,
                "case `{suffix}` elapsed {:?} >= {max_elapsed:?}",
                t0.elapsed()
            );
            let lock_fd = open(&lock_path, OFlags::RDWR | OFlags::CLOEXEC, Mode::empty()).unwrap();
            flock(&lock_fd, FlockOperation::NonBlockingLockExclusive).unwrap_or_else(|e| {
                panic!("ActorHost case `{suffix}` background descendant still holds flock: {e}")
            });
        };

    let ready_cancel = w_prime.join("host_ready_cancel");
    run_pgid_kill_case(
        "cancel",
        "(/usr/bin/flock host_lock_cancel sh -c 'touch host_ready_cancel && exec sleep 60') & wait",
        30,
        Some(&ready_cancel),
    );
    run_pgid_kill_case(
        "to",
        "(/usr/bin/flock host_lock_to sh -c 'touch host_ready_to && exec sleep 60') & wait",
        1,
        None,
    );
    let ready_cancel_nowait = w_prime.join("host_ready_cancel_nowait");
    run_pgid_kill_case(
        "cancel_nowait",
        "(/usr/bin/flock host_lock_cancel_nowait sh -c 'sleep 0.05 && touch host_ready_cancel_nowait && exec sleep 60') &",
        30,
        Some(&ready_cancel_nowait),
    );
    run_pgid_kill_case(
        "to_nowait",
        "(/usr/bin/flock host_lock_to_nowait sh -c 'touch host_ready_to_nowait && exec sleep 60') &",
        1,
        None,
    );

    // 6. Normal completion when ActorHost direct child exits before background descendant closes stdout.
    let bg_ok_out = run_confined_captured(
        &ConfinedSpec {
            ws_path: &ws,
            w_prime: &w_prime,
            run_tmp: &run_tmp.path,
            profile: Profile::ActorHost,
            law: &law,
            argv: &[
                "sh".into(),
                "-c".into(),
                "(sleep 0.05 && echo bg_done) &".into(),
            ],
            exec_cfg: &cfg,
            timeout_secs: Some(10),
        },
        None,
    )
    .unwrap();
    assert_eq!(bg_ok_out.exit_code, 0);
    assert!(!bg_ok_out.timed_out);
    assert!(!bg_ok_out.cancelled);
    assert_eq!(bg_ok_out.stdout.to_lossy_string(), "bg_done\n");

    // 7. ActorHost forbids actor_allow_network, actor_read_allow, and actor_rw_allow.
    let host_outside = ws.parent().unwrap().join("host_outside");
    fs::create_dir_all(&host_outside).unwrap();
    for bad_host_cfg in [
        SandboxExecConfig {
            actor_allow_network: true,
            ..SandboxExecConfig::default()
        },
        SandboxExecConfig {
            actor_read_allow: vec![host_outside.clone()],
            ..SandboxExecConfig::default()
        },
        SandboxExecConfig {
            actor_rw_allow: vec![host_outside],
            ..SandboxExecConfig::default()
        },
    ] {
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: &ws,
                w_prime: &w_prime,
                run_tmp: &run_tmp.path,
                profile: Profile::ActorHost,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &bad_host_cfg,
                timeout_secs: None,
            },
            None,
        );
        assert!(
            matches!(res, Err(LenrekError::Invalid(_))),
            "ActorHost must reject {bad_host_cfg:?}, got {res:?}"
        );
    }
}

struct TestCase {
    name: &'static str,
    func: fn(),
}

fn all_tests() -> Vec<TestCase> {
    vec![
        TestCase {
            name: "sandbox_exec_config_custom_args_and_proc_self_exe",
            func: test_sandbox_exec_config_custom_args_and_proc_self_exe,
        },
        TestCase {
            name: "parent_alive_pipe_closes_pid1_orphan_race",
            func: test_parent_alive_pipe_closes_pid1_orphan_race,
        },
        TestCase {
            name: "ro_bind_protected_blocks_writes_and_preserves_unprotected_siblings",
            func: test_ro_bind_protected_blocks_writes_and_preserves_unprotected_siblings,
        },
        TestCase {
            name: "ro_bind_protected_blocks_ancestor_rename_bypass_and_keeps_siblings_rw",
            func: test_ro_bind_protected_blocks_ancestor_rename_bypass_and_keeps_siblings_rw,
        },
        TestCase {
            name: "ro_bind_protected_skips_notdir_when_ancestor_is_regular_file",
            func: test_ro_bind_protected_skips_notdir_when_ancestor_is_regular_file,
        },
        TestCase {
            name: "empty_status_buf_exit_124_reports_timed_out_for_confined_profiles",
            func: test_empty_status_buf_exit_124_reports_timed_out_for_confined_profiles,
        },
        TestCase {
            name: "uid_zero_drops_mountns_privilege_against_umount_and_remount",
            func: test_uid_zero_drops_mountns_privilege_against_umount_and_remount,
        },
        TestCase {
            name: "actor_read_allow_is_ro_only_and_never_leaks_law_allowlists",
            func: test_actor_read_allow_is_ro_only_and_never_leaks_law_allowlists,
        },
        TestCase {
            name: "poll_concurrent_large_stdout_and_stderr_head_tail_16k_no_deadlock",
            func: test_poll_concurrent_large_stdout_and_stderr_head_tail_16k_no_deadlock,
        },
        TestCase {
            name: "cancel_fd_instantly_kills_pid1_and_descendants_and_timeout",
            func: test_cancel_fd_instantly_kills_pid1_and_descendants_and_timeout,
        },
        TestCase {
            name: "stdout_flooder_does_not_starve_cancel_or_timeout",
            func: test_stdout_flooder_does_not_starve_cancel_or_timeout,
        },
        TestCase {
            name: "extreme_timeout_secs_no_panic",
            func: test_extreme_timeout_secs_no_panic,
        },
        TestCase {
            name: "run_probes_with_streams_on_probe_and_supports_cancel_and_exec_cfg",
            func: test_run_probes_with_streams_on_probe_and_supports_cancel_and_exec_cfg,
        },
        TestCase {
            name: "actor_network_default_blocked_and_networked_allows_loopback_dns_with_landlock_and_pid1_reap",
            func: test_actor_network_default_blocked_and_networked_allows_loopback_dns_with_landlock_and_pid1_reap,
        },
        TestCase {
            name: "actor_rw_allow_enforces_strict_host_rw_and_profile_rejection",
            func: test_actor_rw_allow_enforces_strict_host_rw_and_profile_rejection,
        },
        TestCase {
            name: "ro_bind_from_live_mounts_dirs_and_files_ro_and_rejects_protected_overlaps",
            func: test_ro_bind_from_live_mounts_dirs_and_files_ro_and_rejects_protected_overlaps,
        },
        TestCase {
            name: "probe_rejects_all_actor_only_fields_fail_closed",
            func: test_probe_rejects_all_actor_only_fields_fail_closed,
        },
        TestCase {
            name: "probe_nested_crate_with_parent_cargo_toml_requires_workspace_table",
            func: test_probe_nested_crate_with_parent_cargo_toml_requires_workspace_table,
        },
        TestCase {
            name: "actor_host_hardening_eclipse_ro_mounts_setsid_pgid_kill",
            func: test_actor_host_hardening_eclipse_ro_mounts_setsid_pgid_kill,
        },
    ]
}

fn run_harness(args: &[String]) -> ExitCode {
    let mut list_only = false;
    let mut exact = false;
    let mut filters: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--list" => list_only = true,
            "--exact" => exact = true,
            "--nocapture" | "--quiet" | "--ignored" | "--include-ignored" | "--show-output" => {}
            "--format" | "--test-threads" | "--color" => {
                i += 1;
            }
            s if s.starts_with("--format=")
                || s.starts_with("--test-threads=")
                || s.starts_with("--color=") => {}
            s if !s.starts_with('-') => filters.push(s),
            _ => {}
        }
        i += 1;
    }

    let cases = all_tests();
    let selected: Vec<&TestCase> = cases
        .iter()
        .filter(|tc| {
            if filters.is_empty() {
                true
            } else if exact {
                filters.contains(&tc.name)
            } else {
                filters.iter().any(|f| tc.name.contains(f))
            }
        })
        .collect();
    let filtered_out = cases.len() - selected.len();

    if list_only {
        for tc in &selected {
            println!("{}: test", tc.name);
        }
        println!("\n{} tests, 0 benchmarks", selected.len());
        return ExitCode::SUCCESS;
    }

    let start = Instant::now();
    println!("\nrunning {} tests", selected.len());
    let mut passed = 0usize;
    let mut failed = 0usize;
    for tc in &selected {
        let res = std::panic::catch_unwind(tc.func);
        match res {
            Ok(()) => {
                println!("test {} ... ok", tc.name);
                passed += 1;
            }
            Err(_) => {
                println!("test {} ... FAILED", tc.name);
                failed += 1;
            }
        }
    }
    let elapsed = start.elapsed().as_secs_f64();
    let status = if failed == 0 { "ok" } else { "FAILED" };
    println!(
        "\ntest result: {status}. {passed} passed; {failed} failed; 0 ignored; 0 measured; {filtered_out} filtered out; finished in {elapsed:.2}s\n"
    );
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(101)
    }
}

fn run_ro_live_xdev_check(args: &[String]) -> ExitCode {
    if args.len() != 3 {
        eprintln!("usage: --test-ro-live-xdev <ws> <w_prime> <run_tmp>");
        return ExitCode::from(2);
    }
    let ws = Path::new(&args[0]);
    let w_prime = Path::new(&args[1]);
    let run_tmp = Path::new(&args[2]);
    let law = LawConfig::default();

    for rel in ["xdev_mp", "xdev_mp/file.txt"] {
        let cfg = SandboxExecConfig {
            ro_bind_from_live: vec![rel.into()],
            ..SandboxExecConfig::default()
        };
        let res = run_confined_captured(
            &ConfinedSpec {
                ws_path: ws,
                w_prime,
                run_tmp,
                profile: Profile::Actor,
                law: &law,
                argv: &["true".into()],
                exec_cfg: &cfg,
                timeout_secs: None,
            },
            None,
        );
        if !matches!(
            res,
            Err(LenrekError::Io(ref m))
                if m.contains("cross-mount refused") || m.contains("cross-device")
        ) {
            eprintln!("expected Errno::XDEV rejection for `{rel}`, got {res:?}");
            return ExitCode::from(1);
        }
    }
    if w_prime.join("xdev_mp").exists() {
        eprintln!("xdev_mp stub must not be created in w_prime on XDEV error");
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("__exec" | "--internal-exec") => ExitCode::from(exec_child(&args[2..]) as u8),
        Some("__exec-init" | "--internal-init") => ExitCode::from(exec_init(&args[2..]) as u8),
        Some("--test-exec-timeout-empty-status") => ExitCode::from(124),
        Some("--test-exec-timeout-err-status") => {
            let _ = write_all_fd(&std::io::stdin(), b"Esynthetic init failure");
            ExitCode::from(124)
        }
        Some("--test-init-hang") => {
            std::thread::sleep(Duration::from_secs(5));
            ExitCode::from(0)
        }
        Some("--test-ro-live-xdev") => run_ro_live_xdev_check(&args[2..]),
        _ => run_harness(&args[1..]),
    }
}
