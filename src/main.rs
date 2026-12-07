#![forbid(unsafe_code)]

use lenrek::fs::{BlobSource, SafeDir, materialize_tree};
use lenrek::kernel::{
    CONFIG_FILE, CollapseMode, Entry, LenrekError, ProofNode, Result, STORE_DIR, admit_genesis,
    admit_law_step, admit_world_step, authorize_law_amend, authorize_world_law, diff, hash_law,
    hash_world, is_ignored, is_protected, project,
};
use lenrek::sandbox::{self, new_work_shadow, run_actor, run_probes};
use lenrek::store::{
    commit_admitted, has_store, load_node, load_verified_baseline, parse_law_toml,
    read_head_from_store, recover_wal_if_present, resolve_node_hash, revert_head, scan_workspace,
    walk_chronological,
};
use serde_json::json;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::str::FromStr;

const HELP: &str = "\
lenrek — sovereign proof-carrying reality kernel (v0.2: W ⊥ L, openat2, bind-mount)

USAGE:
  lenrek init [-m <msg>] [--collapse ask|never]
  lenrek status [--json]
  lenrek run [-m <msg>] [--collapse ask|auto|never] [--host-access] [--verify-baseline] -- <cmd...>
  lenrek amend [-m <msg>] [--reprobe] [--host-access] [--collapse ask|never] [-- <cmd...>]
  lenrek log [--limit <N>] [--json]
  lenrek show [id] [--json]
  lenrek verify [--replay [id]]
  lenrek revert [--collapse ask|never]
";

const STARTER_CONFIG: &str = "\
[law]
timeout_secs = 120
collapse = \"ask\"
protect = [\"tests\"]
ignore_names = [\".git\", \"target\"]
ignore_prefixes = []
ignore_suffixes = []
read_allow = []
rw_allow = []

[[invariant]]
name = \"check\"
cmd = [\"true\"]
weight = 10
";

fn confirm_tty(prompt: &str) -> bool {
    eprint!("{prompt} [y/N]: ");
    let _ = io::stderr().flush();
    let mut line = String::new();
    matches!(io::stdin().read_line(&mut line), Ok(n) if n > 0 && matches!(line.trim().to_ascii_lowercase().as_str(), "y" | "yes"))
}

fn next_val(args: &[String], i: &mut usize, flag: &str) -> Result<String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| LenrekError::Usage(format!("missing value for {flag}")))
}

fn cmd_init(args: &[String]) -> Result<()> {
    let (mut msg, mut col, mut i) = (None, CollapseMode::Ask, 1);
    while i < args.len() {
        match args[i].as_str() {
            "-m" | "--message" => msg = Some(next_val(args, &mut i, "-m")?),
            "--collapse" => {
                col = CollapseMode::from_str(&next_val(args, &mut i, "--collapse")?)?;
                if col == CollapseMode::Auto {
                    return Err(LenrekError::Rejected(
                        "--collapse auto forbidden on genesis".into(),
                    ));
                }
            }
            o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
        }
        i += 1;
    }
    let ws = PathBuf::from(".");
    if !ws.join(CONFIG_FILE).exists() {
        std::fs::write(ws.join(CONFIG_FILE), STARTER_CONFIG)?;
        println!(
            "Created starter {CONFIG_FILE}; review it and re-run `lenrek init` to seal Genesis."
        );
        return Ok(());
    }
    if has_store(&ws) {
        let store = SafeDir::open_root(&ws)?.open_subdir(STORE_DIR)?;
        if read_head_from_store(&store)?.is_some() {
            return Err(LenrekError::Invalid(
                "already initialized (`HEAD` exists)".into(),
            ));
        }
    }
    let (ws_dir, u0, spec) = scan_workspace(&ws)?;
    let raw_cfg = std::fs::read_to_string(ws.join(CONFIG_FILE))?;
    eprintln!("=== {CONFIG_FILE} ===\n{raw_cfg}===================");
    let confirmed = confirm_tty("Execute genesis invariants under this Law?");
    let auth = authorize_law_amend(&spec, confirmed)?;
    let rep = run_probes(&ws, &BlobSource::Dir(&ws_dir), &u0, &auth, false)?;
    let admitted = admit_genesis(&u0, &auth, rep.metrics.clone(), msg)?;
    if col == CollapseMode::Never {
        println!(
            "DRY-RUN GENESIS ADMISSIBLE: E={} W={} L={}",
            admitted.node.after.energy,
            &admitted.node.w2[..12],
            &admitted.node.l2[..12]
        );
        return Ok(());
    }
    commit_admitted(&ws, &ws_dir, &admitted, None)?;
    println!(
        "GENESIS {} W={} L={} E={}",
        &admitted.node.node_hash[..12],
        &admitted.node.w2[..12],
        &admitted.node.l2[..12],
        admitted.node.after.energy
    );
    Ok(())
}

fn cmd_status(args: &[String]) -> Result<()> {
    let mut json_out = false;
    for a in &args[1..] {
        match a.as_str() {
            "--json" => json_out = true,
            o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
        }
    }
    let ws = PathBuf::from(".");
    let (ws_dir, u, spec) = scan_workspace(&ws)?;
    let auth = authorize_world_law(&spec, &spec)?;
    let rep = run_probes(&ws, &BlobSource::Dir(&ws_dir), &u, &auth, false)?;
    let (wt, pt) = project(&u, &spec.law);
    let (wh, lh) = (hash_world(&wt)?, hash_law(&pt)?);
    if json_out {
        let out = json!({
            "world": wh, "law": lh, "energy": rep.metrics.energy, "equilibrium": rep.metrics.energy == 0,
            "invariants": rep.outcomes.iter().map(|o| json!({
                "name": o.name, "passed": o.passed, "weight": o.weight, "exit_code": o.exit_code
            })).collect::<Vec<_>>()
        });
        println!("{}", serde_json::to_string_pretty(&out).unwrap());
    } else {
        println!("W={} L={}", &wh[..12], &lh[..12]);
        for o in &rep.outcomes {
            println!(
                "  [{}] {} (w={})",
                if o.passed { "PASS" } else { "FAIL" },
                o.name,
                o.weight
            );
        }
        println!(
            "{}",
            if rep.metrics.energy == 0 {
                "EQUILIBRIUM (E=0)".into()
            } else {
                format!("TENSION (E={})", rep.metrics.energy)
            }
        );
    }
    if rep.metrics.energy == 0 {
        Ok(())
    } else {
        Err(LenrekError::Rejected(format!(
            "energy E={}",
            rep.metrics.energy
        )))
    }
}

fn cmd_run(args: &[String]) -> Result<()> {
    let (mut msg, mut col_ov, mut host_access, mut verify_base, mut i, mut child) =
        (None, None, false, false, 1, vec![]);
    while i < args.len() {
        match args[i].as_str() {
            "-m" | "--message" => msg = Some(next_val(args, &mut i, "-m")?),
            "--collapse" => {
                col_ov = Some(CollapseMode::from_str(&next_val(
                    args,
                    &mut i,
                    "--collapse",
                )?)?)
            }
            "--host-access" => host_access = true,
            "--verify-baseline" => verify_base = true,
            "--" => {
                child = args[i + 1..].to_vec();
                break;
            }
            o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
        }
        i += 1;
    }
    if child.is_empty() {
        return Err(LenrekError::Usage("missing command after `--`".into()));
    }
    let ws = PathBuf::from(".");
    if has_store(&ws) {
        recover_wal_if_present(&ws, &SafeDir::open_root(&ws)?)?;
    }
    let (_ws_dir, objs, _nodes, base) = load_verified_baseline(&ws)?;
    let (_, _, live_law) = scan_workspace(&ws)?;
    let auth = authorize_world_law(&base.law, &live_law)?;

    if verify_base {
        let rep1 = run_probes(&ws, &BlobSource::Cas(&objs), &base.tree, &auth, true)?;
        if rep1.metrics != base.head.after {
            return Err(LenrekError::Rejected(
                "host drift detected vs HEAD baseline; run `lenrek amend --reprobe`".into(),
            ));
        }
    }

    let actor_sh = new_work_shadow(&ws, true)?;
    let actor_dir = SafeDir::open_root(&actor_sh.path)?;
    materialize_tree(&BlobSource::Cas(&objs), &base.tree, &actor_dir)?;
    run_actor(&ws, &actor_sh.path, &base.law.law, host_access, &child)?;

    let (cfg_a_bytes, u2) = (
        actor_dir.read_file_bytes(CONFIG_FILE)?,
        actor_dir.scan_tree(&base.law.law)?,
    );
    let law_a = parse_law_toml(
        std::str::from_utf8(&cfg_a_bytes).map_err(|_| LenrekError::Invalid("bad cfg".into()))?,
    )?;
    if law_a != base.law {
        return Err(LenrekError::Rejected(
            "WorldStep cannot modify lenrek.toml (use `lenrek amend`)".into(),
        ));
    }
    let d_pre = diff(&base.tree, &u2);
    if d_pre.is_empty() {
        return Err(LenrekError::Rejected("no changes produced".into()));
    }
    for d in &d_pre {
        if is_protected(&base.law.law, &d.path) {
            return Err(LenrekError::Rejected(format!(
                "WorldStep cannot touch protected `{}` (use `lenrek amend`)",
                d.path
            )));
        }
    }

    let rep2 = run_probes(&ws, &BlobSource::Dir(&actor_dir), &u2, &auth, true)?;
    let col = col_ov.unwrap_or(base.law.law.collapse);
    let e_before = base.head.after.energy;
    let e_after = rep2.metrics.energy;
    let admitted = admit_world_step(
        &base,
        &u2,
        &auth,
        rep2.metrics,
        col,
        || {
            confirm_tty(&format!(
                "Commit WorldStep (E {e_before} -> {e_after}, {} files)?",
                d_pre.len()
            ))
        },
        msg,
    )?;

    if col == CollapseMode::Never {
        println!(
            "DRY-RUN ADMISSIBLE: E {} -> {}, {} files",
            e_before,
            e_after,
            admitted.node.delta.len()
        );
        return Ok(());
    }
    commit_admitted(
        &ws,
        &actor_dir,
        &admitted,
        Some((&base.world_hash, &base.law_hash, &base.head.node_hash)),
    )?;
    println!(
        "CRYSTALLIZED {} W={} L={} E={}",
        &admitted.node.node_hash[..12],
        &admitted.node.w2[..12],
        &admitted.node.l2[..12],
        admitted.node.after.energy
    );
    Ok(())
}

fn cmd_amend(args: &[String]) -> Result<()> {
    let (mut msg, mut reprobe, mut host_access, mut col, mut i, mut child) =
        (None, false, false, CollapseMode::Ask, 1, vec![]);
    while i < args.len() {
        match args[i].as_str() {
            "-m" | "--message" => msg = Some(next_val(args, &mut i, "-m")?),
            "--reprobe" => reprobe = true,
            "--host-access" => host_access = true,
            "--collapse" => {
                col = CollapseMode::from_str(&next_val(args, &mut i, "--collapse")?)?;
                if col == CollapseMode::Auto {
                    return Err(LenrekError::Rejected(
                        "--collapse auto forbidden on LawStep".into(),
                    ));
                }
            }
            "--" => {
                child = args[i + 1..].to_vec();
                break;
            }
            o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
        }
        i += 1;
    }
    if reprobe && !child.is_empty() {
        return Err(LenrekError::Usage(
            "--reprobe cannot be combined with `-- <cmd>`".into(),
        ));
    }
    if !reprobe && child.is_empty() {
        return Err(LenrekError::Usage(
            "specify `--reprobe` or `-- <cmd...>`".into(),
        ));
    }

    let ws = PathBuf::from(".");
    if has_store(&ws) {
        recover_wal_if_present(&ws, &SafeDir::open_root(&ws)?)?;
    }
    let (ws_dir, objs, _nodes, base) = load_verified_baseline(&ws)?;

    if reprobe {
        let confirmed = confirm_tty("Re-probe existing workspace baseline to re-anchor energy?");
        let auth = authorize_law_amend(&base.law, confirmed)?;
        let rep = run_probes(&ws, &BlobSource::Cas(&objs), &base.tree, &auth, true)?;
        let admitted = admit_law_step(&base, &base.tree, &auth, rep.metrics, msg)?;
        if col == CollapseMode::Never {
            println!(
                "DRY-RUN REPROBE ADMISSIBLE: E {} -> {}",
                base.head.after.energy, admitted.node.after.energy
            );
            return Ok(());
        }
        commit_admitted(
            &ws,
            &ws_dir,
            &admitted,
            Some((&base.world_hash, &base.law_hash, &base.head.node_hash)),
        )?;
        println!(
            "AMENDED {} E={}",
            &admitted.node.node_hash[..12],
            admitted.node.after.energy
        );
        return Ok(());
    }

    let actor_sh = new_work_shadow(&ws, true)?;
    let actor_dir = SafeDir::open_root(&actor_sh.path)?;
    materialize_tree(&BlobSource::Cas(&objs), &base.tree, &actor_dir)?;
    run_actor(&ws, &actor_sh.path, &base.law.law, host_access, &child)?;

    let cfg2_bytes = actor_dir.read_file_bytes(CONFIG_FILE)?;
    let spec2 = parse_law_toml(
        std::str::from_utf8(&cfg2_bytes).map_err(|_| LenrekError::Invalid("bad cfg".into()))?,
    )?;
    let u2 = actor_dir.scan_tree(&spec2.law)?;
    let delta = diff(&base.tree, &u2);

    // Pre-check orthogonality and print full Law/Protect/Ignore diff BEFORE asking human to execute new Law!
    for d in &delta {
        let allowed = d.path == CONFIG_FILE
            || is_protected(&base.law.law, &d.path)
            || is_protected(&spec2.law, &d.path)
            || is_ignored(&base.law.law, &d.path)
            || is_ignored(&spec2.law, &d.path);
        if !allowed {
            return Err(LenrekError::Rejected(format!(
                "LawStep cannot modify unprotected `{}`",
                d.path
            )));
        }
    }
    if base.tree.get(CONFIG_FILE) != u2.get(CONFIG_FILE) {
        let old_cfg = String::from_utf8_lossy(&ws_dir.read_file_bytes(CONFIG_FILE)?).into_owned();
        let new_cfg = String::from_utf8_lossy(&cfg2_bytes).into_owned();
        eprintln!("--- old {CONFIG_FILE}\n{old_cfg}+++ new {CONFIG_FILE}\n{new_cfg}");
    }
    for d in &delta {
        let tag = match (&d.old, &d.new) {
            (None, Some(_)) => "+",
            (Some(_), None) => "-",
            _ => "~",
        };
        eprintln!("  law-delta {tag} {}", d.path);
    }

    // Typestate invariant: authorize_law_amend requires confirmation EVEN when col == CollapseMode::Never!
    let confirmed = confirm_tty("Execute invariants under amended Law?");
    let auth = authorize_law_amend(&spec2, confirmed)?;
    let rep = run_probes(&ws, &BlobSource::Dir(&actor_dir), &u2, &auth, true)?;
    let admitted = admit_law_step(&base, &u2, &auth, rep.metrics, msg)?;
    if col == CollapseMode::Never {
        println!(
            "DRY-RUN AMEND ADMISSIBLE: E {} -> {}, {} files",
            base.head.after.energy,
            admitted.node.after.energy,
            admitted.node.delta.len()
        );
        return Ok(());
    }
    commit_admitted(
        &ws,
        &actor_dir,
        &admitted,
        Some((&base.world_hash, &base.law_hash, &base.head.node_hash)),
    )?;
    println!(
        "AMENDED {} W={} L={} E={}",
        &admitted.node.node_hash[..12],
        &admitted.node.w2[..12],
        &admitted.node.l2[..12],
        admitted.node.after.energy
    );
    Ok(())
}

fn cmd_log(args: &[String]) -> Result<()> {
    let (mut limit, mut json_out, mut i) = (20usize, false, 1);
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--limit" => {
                limit = next_val(args, &mut i, "--limit")?
                    .parse()
                    .map_err(|_| LenrekError::Usage("bad --limit".into()))?
            }
            o => return Err(LenrekError::Usage(format!("unknown `{o}`"))),
        }
        i += 1;
    }
    let ws_dir = SafeDir::open_root(&PathBuf::from("."))?;
    let store = ws_dir.open_subdir(STORE_DIR)?;
    let nodes = store.open_subdir("nodes")?;
    let mut chain = walk_chronological(&store, &nodes)?;
    chain.reverse();
    chain.truncate(limit);
    if json_out {
        println!("{}", serde_json::to_string_pretty(&chain).unwrap());
    } else {
        for n in &chain {
            let e1 = n.before.as_ref().map_or(0, |b| b.energy);
            let k = match n.kind {
                lenrek::kernel::StepKind::Genesis => "genesis",
                lenrek::kernel::StepKind::World => "world",
                lenrek::kernel::StepKind::Law => "law",
            };
            println!(
                "{} [{k}] E:{}->{} Δ:{} {}",
                &n.node_hash[..12],
                e1,
                n.after.energy,
                n.delta.len(),
                n.message.as_deref().unwrap_or("")
            );
        }
    }
    Ok(())
}

fn cmd_show(args: &[String]) -> Result<()> {
    let (mut id, mut json_out) = (None, false);
    for a in &args[1..] {
        match a.as_str() {
            "--json" => json_out = true,
            s if !s.starts_with('-') && id.is_none() => id = Some(s.to_string()),
            o => return Err(LenrekError::Usage(format!("unexpected `{o}`"))),
        }
    }
    let ws_dir = SafeDir::open_root(&PathBuf::from("."))?;
    let store = ws_dir.open_subdir(STORE_DIR)?;
    let nodes = store.open_subdir("nodes")?;
    let head =
        read_head_from_store(&store)?.ok_or_else(|| LenrekError::Invalid("missing HEAD".into()))?;
    let node: ProofNode = load_node(&nodes, &resolve_node_hash(&nodes, &head, id.as_deref())?)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&node).unwrap());
        return Ok(());
    }
    println!(
        "node   : {}\nparent : {}",
        node.node_hash,
        node.parent.as_deref().unwrap_or("(genesis)")
    );
    if let Some(m) = &node.message {
        println!("message: {m}");
    }
    println!(
        "world  : {} -> {}\nlaw    : {} -> {}\nenergy : {:?} -> {}",
        &node.w1[..12],
        &node.w2[..12],
        &node.l1[..12],
        &node.l2[..12],
        node.before.as_ref().map(|b| b.energy),
        node.after.energy
    );
    for d in &node.delta {
        let tag = match (&d.old, &d.new) {
            (None, Some(_)) => "+",
            (Some(_), None) => "-",
            _ => "~",
        };
        let suf = match &d.new {
            Some(Entry::Symlink { target }) => format!(" -> {target}"),
            _ => String::new(),
        };
        println!("  {tag} {}{suf}", d.path);
    }
    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<()> {
    let (mut replay_id, mut replay) = (None, false);
    for a in &args[1..] {
        match a.as_str() {
            "--replay" => replay = true,
            s if !s.starts_with('-') && replay_id.is_none() => replay_id = Some(s.to_string()),
            o => return Err(LenrekError::Usage(format!("unexpected `{o}`"))),
        }
    }
    let ws = PathBuf::from(".");
    let (_ws_dir, objs, nodes_dir, base) = load_verified_baseline(&ws)?;
    let chain = walk_chronological(
        &SafeDir::open_root(&ws)?.open_subdir(STORE_DIR)?,
        &nodes_dir,
    )?;
    if replay {
        let target_hash =
            resolve_node_hash(&nodes_dir, &base.head.node_hash, replay_id.as_deref())?;
        let mut u = lenrek::kernel::Tree::new();
        for n in &chain {
            u = lenrek::kernel::apply(&u, &n.delta)?;
            if n.node_hash == target_hash {
                let Entry::File { sha256, .. } = u.get(CONFIG_FILE).unwrap() else {
                    unreachable!()
                };
                let spec = parse_law_toml(
                    std::str::from_utf8(&objs.read_file_bytes(sha256)?)
                        .map_err(|_| LenrekError::Tampered("bad cfg".into()))?,
                )?;
                let auth = authorize_world_law(&spec, &spec)?;
                let rep = run_probes(&ws, &BlobSource::Cas(&objs), &u, &auth, true)?;
                if rep.metrics != n.after {
                    return Err(LenrekError::Tampered(format!(
                        "empirical replay mismatch at `{}`",
                        &n.node_hash[..12]
                    )));
                }
                break;
            }
        }
    }
    println!(
        "VERIFIED {} nodes HEAD={} W={} L={}",
        chain.len(),
        &base.head.node_hash[..12],
        &base.world_hash[..12],
        &base.law_hash[..12]
    );
    Ok(())
}

fn cmd_revert(args: &[String]) -> Result<()> {
    let (mut dry_run, mut i) = (false, 1);
    while i < args.len() {
        match args[i].as_str() {
            "--collapse" => {
                let c = CollapseMode::from_str(&next_val(args, &mut i, "--collapse")?)?;
                if c == CollapseMode::Auto {
                    return Err(LenrekError::Rejected(
                        "--collapse auto invalid for revert".into(),
                    ));
                }
                dry_run = c == CollapseMode::Never;
            }
            o => return Err(LenrekError::Usage(format!("unknown `{o}`"))),
        }
        i += 1;
    }
    let ws = PathBuf::from(".");
    let rev = revert_head(&ws, dry_run, |h| {
        confirm_tty(&format!("Revert HEAD {}?", &h.node_hash[..12]))
    })?;
    if dry_run {
        println!("DRY-RUN REVERT {}", &rev.node_hash[..12]);
    } else {
        println!(
            "REVERTED {} -> {}",
            &rev.node_hash[..12],
            rev.parent.as_deref().map_or("none", |p| &p[..12])
        );
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("__exec") {
        return ExitCode::from(sandbox::exec_child(&args[1..]) as u8);
    }
    let res = match args.first().map(String::as_str) {
        None | Some("-h" | "--help" | "help") => {
            print!("{HELP}");
            Ok(())
        }
        Some("-V" | "--version") => {
            println!("lenrek {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        Some("init") => cmd_init(&args),
        Some("status") => cmd_status(&args),
        Some("run") => cmd_run(&args),
        Some("amend") => cmd_amend(&args),
        Some("log") => cmd_log(&args),
        Some("show") => cmd_show(&args),
        Some("verify") => cmd_verify(&args),
        Some("revert") => cmd_revert(&args),
        Some(o) => Err(LenrekError::Usage(format!("unknown command `{o}`"))),
    };
    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(e.exit_code() as u8)
        }
    }
}
