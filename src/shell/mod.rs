pub mod commit;
pub mod probe;
pub mod shadow;

use crate::kernel::{
    AdmitDecision, AdmitInput, CONFIG_FILE, CollapseMode, EntryState, LenrekConfig, LenrekError,
    ProofNode, Result, SCHEMA_VERSION, admit, diff_manifests, law_hash, law_touched, load_node,
    read_head, read_regular_bytes, resolve_node_id, scan_manifest, verify_chain_structural,
    world_hash,
};
use commit::{persist_commit, persist_revert, recover_journal_if_present};
use probe::evaluate_energy;
use serde_json::json;
use shadow::{clone_shadow, materialize_from_store};
use std::io::{self, Write};
use std::path::Path;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const STARTER_CONFIG: &str = "\
[law]
offline = true
sandbox = true
timeout_secs = 120
collapse = \"ask\"
protect = [\"tests/\"]
exclude = []
read_paths = []

[[invariant]]
name = \"check\"
run = \"true\"
weight = 10
";

pub fn confirm_tty(prompt: &str) -> bool {
    eprint!("{prompt} [y/N]: ");
    let _ = io::stderr().flush();
    let mut line = String::new();
    matches!(io::stdin().read_line(&mut line), Ok(n) if n > 0 && matches!(line.trim().to_ascii_lowercase().as_str(), "y" | "yes"))
}

pub fn init(ws: &Path) -> Result<()> {
    let p = ws.join(CONFIG_FILE);
    if p.exists() {
        return Err(LenrekError::Invalid(format!(
            "{CONFIG_FILE} already exists"
        )));
    }
    std::fs::write(&p, STARTER_CONFIG)?;
    println!("Initialized {CONFIG_FILE}");
    Ok(())
}

pub fn status(ws: &Path, json_out: bool) -> Result<()> {
    let (cfg, manifest) = (LenrekConfig::load(ws)?, scan_manifest(ws)?);
    let (wh, lh) = (
        world_hash(&manifest),
        law_hash(&manifest, &cfg.law.protect)?,
    );
    let shadow = clone_shadow(ws, &manifest, &cfg.law.exclude, "status")?;
    let rep = evaluate_energy(&shadow.path, &cfg.law, &cfg.invariant)?;

    if json_out {
        let out = json!({
            "world": wh, "law": lh, "energy": rep.energy, "equilibrium": rep.energy == 0,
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
            if rep.energy == 0 {
                "EQUILIBRIUM (E=0)".into()
            } else {
                format!("TENSION (E={})", rep.energy)
            }
        );
    }
    if rep.energy == 0 {
        Ok(())
    } else {
        Err(LenrekError::Rejected(format!("energy E={}", rep.energy)))
    }
}

fn ensure_head_matches_live(ws: &Path, live_world: &str) -> Result<Option<ProofNode>> {
    let Some(head_id) = read_head(ws)? else {
        return Ok(None);
    };
    let head = load_node(ws, &head_id)?;
    if head.world_after != live_world {
        return Err(LenrekError::Invalid(format!(
            "workspace ({}) diverged from HEAD ({})",
            &live_world[..12],
            &head.world_after[..12]
        )));
    }
    Ok(Some(head))
}

pub fn run_transition<F>(
    ws: &Path,
    cmd: &[String],
    message: Option<String>,
    collapse_ov: Option<CollapseMode>,
    amend_law: bool,
    mut confirm: F,
) -> Result<()>
where
    F: FnMut(&str) -> bool,
{
    recover_journal_if_present(ws)?;
    if cmd.is_empty() {
        return Err(LenrekError::Usage("missing command after `--`".into()));
    }
    let (cfg_b, m_b) = (LenrekConfig::load(ws)?, scan_manifest(ws)?);
    let (w_b, l_b) = (world_hash(&m_b), law_hash(&m_b, &cfg_b.law.protect)?);
    let head = ensure_head_matches_live(ws, &w_b)?;

    let work = clone_shadow(ws, &m_b, &cfg_b.law.exclude, "work")?;
    let st = Command::new(&cmd[0])
        .args(&cmd[1..])
        .current_dir(&work.path)
        .status()?;
    if !st.success() {
        return Err(LenrekError::Rejected(format!(
            "`{}` exited with {}",
            cmd[0],
            st.code().unwrap_or(1)
        )));
    }

    let (cfg_a, m_a) = (LenrekConfig::load(&work.path)?, scan_manifest(&work.path)?);
    let (w_a, l_a) = (world_hash(&m_a), law_hash(&m_a, &cfg_a.law.protect)?);
    let delta = diff_manifests(&m_b, &m_a);
    if delta.is_empty() {
        return Err(LenrekError::Rejected("no changes produced".into()));
    }

    let amended = law_touched(&delta, &l_b, &l_a, &cfg_b.law.protect, &cfg_a.law.protect);
    let collapse = collapse_ov.unwrap_or(cfg_a.law.collapse);
    if amended {
        if !amend_law {
            return Err(LenrekError::Rejected(
                "law/protected path changed; pass --amend-law".into(),
            ));
        }
        if collapse == CollapseMode::Auto {
            return Err(LenrekError::Rejected(
                "--collapse auto forbidden on law change".into(),
            ));
        }
        if m_b.get(CONFIG_FILE) != m_a.get(CONFIG_FILE) {
            eprintln!(
                "--- old {CONFIG_FILE}\n{}+++ new {CONFIG_FILE}\n{}",
                String::from_utf8_lossy(&read_regular_bytes(&ws.join(CONFIG_FILE))?),
                String::from_utf8_lossy(&read_regular_bytes(&work.path.join(CONFIG_FILE))?)
            );
            if collapse != CollapseMode::Never && !confirm("Execute invariants under amended law?")
            {
                return Err(LenrekError::Rejected(
                    "law amendment declined before probe".into(),
                ));
            }
        }
    }

    let sh_b = clone_shadow(ws, &m_b, &cfg_b.law.exclude, "probe-before")?;
    let rep_b = evaluate_energy(&sh_b.path, &cfg_b.law, &cfg_b.invariant)?;
    drop(sh_b);
    let sh_a = clone_shadow(&work.path, &m_a, &cfg_a.law.exclude, "probe-after")?;
    let rep_a = evaluate_energy(&sh_a.path, &cfg_a.law, &cfg_a.invariant)?;
    drop(sh_a);

    let inv_b: Vec<_> = cfg_b
        .invariant
        .iter()
        .map(|i| (i.name.clone(), i.run.clone()))
        .collect();
    let (fb, fa) = (rep_b.failing_pairs(), rep_a.failing_pairs());
    match admit(AdmitInput {
        delta: &delta,
        invariants_before: &inv_b,
        failing_before: &fb,
        failing_after: &fa,
        energy_before: rep_b.energy,
        energy_after: rep_a.energy,
        law_amend_required: amended,
        amend_law_flag: amend_law,
        collapse,
    }) {
        AdmitDecision::Reject(r) => return Err(LenrekError::Rejected(r)),
        AdmitDecision::Auto => {}
        AdmitDecision::NeedsHuman(r) => {
            if collapse == CollapseMode::Never {
                println!(
                    "DRY-RUN ADMISSIBLE ({r}): E {} -> {}, {} files",
                    rep_b.energy,
                    rep_a.energy,
                    delta.len()
                );
                return Ok(());
            }
            if !confirm(&format!("Commit transition ({r}, {} files)?", delta.len())) {
                return Err(LenrekError::Rejected("transition declined".into()));
            }
        }
    }
    if collapse == CollapseMode::Never {
        println!(
            "DRY-RUN ADMISSIBLE: E {} -> {}, {} files",
            rep_b.energy,
            rep_a.energy,
            delta.len()
        );
        return Ok(());
    }
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let node = ProofNode {
        schema_version: SCHEMA_VERSION,
        id: String::new(),
        parent: head.map(|h| h.id),
        message,
        world_before: w_b,
        world_after: w_a,
        law_before: l_b,
        law_after: l_a,
        energy_before: rep_b.energy,
        energy_after: rep_a.energy,
        failing_before: fb,
        failing_after: fa,
        delta,
        timestamp_ms: ts,
    }
    .seal();
    persist_commit(ws, &node, &m_b, &m_a, &work.path)?;
    println!(
        "CRYSTALLIZED {} W={} L={} E={}",
        &node.id[..12],
        &node.world_after[..12],
        &node.law_after[..12],
        node.energy_after
    );
    Ok(())
}

pub fn log_chain(ws: &Path, limit: usize, json_out: bool) -> Result<()> {
    let (mut cur, mut nodes) = (read_head(ws)?, Vec::new());
    while let Some(id) = cur {
        if nodes.len() >= limit {
            break;
        }
        let n = load_node(ws, &id)?;
        cur = n.parent.clone();
        nodes.push(n);
    }
    if json_out {
        println!("{}", serde_json::to_string_pretty(&nodes).unwrap());
    } else if nodes.is_empty() {
        println!("(empty proof chain)");
    } else {
        for n in &nodes {
            println!(
                "{} E:{}->{} Δ:{} {}",
                &n.id[..12],
                n.energy_before,
                n.energy_after,
                n.delta.len(),
                n.message.as_deref().unwrap_or("")
            );
        }
    }
    Ok(())
}

pub fn show_node(ws: &Path, id: Option<&str>, json_out: bool) -> Result<()> {
    let node = load_node(ws, &resolve_node_id(ws, id)?)?;
    if json_out {
        println!("{}", serde_json::to_string_pretty(&node).unwrap());
        return Ok(());
    }
    println!(
        "node   : {}\nparent : {}",
        node.id,
        node.parent.as_deref().unwrap_or("(genesis)")
    );
    if let Some(m) = &node.message {
        println!("message: {m}");
    }
    println!(
        "world  : {} -> {}\nlaw    : {} -> {}\nenergy : {} -> {}",
        &node.world_before[..12],
        &node.world_after[..12],
        &node.law_before[..12],
        &node.law_after[..12],
        node.energy_before,
        node.energy_after
    );
    for d in &node.delta {
        let tag = match (&d.before, &d.after) {
            (None, Some(_)) => "+",
            (Some(_), None) => "-",
            _ => "~",
        };
        let suf = match &d.after {
            Some(EntryState::Symlink { target }) => format!(" -> {target}"),
            _ => String::new(),
        };
        println!("  {tag} {}{suf}", d.path);
    }
    Ok(())
}

pub fn verify(
    ws: &Path,
    id: Option<&str>,
    structural_only: bool,
    allow_unsafe_replay: bool,
) -> Result<()> {
    let proof = verify_chain_structural(ws, id)?;
    if !structural_only {
        let active = LenrekConfig::load(ws)?;
        let before_ok = proof.config_before.as_ref().is_none_or(|c| {
            active.law.offline && c.law.offline && active.law.sandbox && c.law.sandbox
        });
        let after_ok = active.law.offline
            && proof.config_after.law.offline
            && active.law.sandbox
            && proof.config_after.law.sandbox;
        if !allow_unsafe_replay && (!before_ok || !after_ok) {
            return Err(LenrekError::Invalid(
                "refusing non-hermetic replay without --allow-unsafe-replay".into(),
            ));
        }
        if let Some(cb) = &proof.config_before {
            let mut law = cb.law.clone();
            law.offline |= active.law.offline;
            law.sandbox |= active.law.sandbox;
            let sh = materialize_from_store(ws, &proof.manifest_before, "verify-before")?;
            let rep = evaluate_energy(&sh.path, &law, &cb.invariant)?;
            if rep.energy != proof.target_node.energy_before
                || rep.failing_pairs() != proof.target_node.failing_before
            {
                return Err(LenrekError::Tampered("pre-state energy mismatch".into()));
            }
        }
        let mut law_a = proof.config_after.law.clone();
        law_a.offline |= active.law.offline;
        law_a.sandbox |= active.law.sandbox;
        let sh_a = materialize_from_store(ws, &proof.manifest_after, "verify-after")?;
        let rep_a = evaluate_energy(&sh_a.path, &law_a, &proof.config_after.invariant)?;
        if rep_a.energy != proof.target_node.energy_after
            || rep_a.failing_pairs() != proof.target_node.failing_after
        {
            return Err(LenrekError::Tampered("post-state energy mismatch".into()));
        }
    }
    println!(
        "VERIFIED {} nodes target={} W={} L={}",
        proof.total_nodes,
        &proof.target_node.id[..12],
        &proof.target_node.world_after[..12],
        &proof.target_node.law_after[..12]
    );
    Ok(())
}

pub fn revert<F>(
    ws: &Path,
    amend_law: bool,
    collapse_ov: Option<CollapseMode>,
    mut confirm: F,
) -> Result<()>
where
    F: FnMut(&str) -> bool,
{
    recover_journal_if_present(ws)?;
    let (cfg, live) = (LenrekConfig::load(ws)?, world_hash(&scan_manifest(ws)?));
    let head = ensure_head_matches_live(ws, &live)?
        .ok_or_else(|| LenrekError::Invalid("missing HEAD".into()))?;
    if head.law_before != head.law_after && !amend_law {
        return Err(LenrekError::Rejected(
            "HEAD amended law; pass --amend-law".into(),
        ));
    }
    if collapse_ov.unwrap_or(cfg.law.collapse) == CollapseMode::Never {
        println!("DRY-RUN REVERT {}", &head.id[..12]);
        return Ok(());
    }
    if !confirm(&format!("Revert HEAD {}?", &head.id[..12])) {
        return Err(LenrekError::Rejected("revert declined".into()));
    }
    persist_revert(ws, &head)?;
    println!(
        "REVERTED {} -> {}",
        &head.id[..12],
        &head.world_before[..12]
    );
    Ok(())
}
