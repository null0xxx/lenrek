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
        _ => run_harness(&args[1..]),
    }
}
