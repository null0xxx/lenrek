#![forbid(unsafe_code)]

use lenrek::fs::{BlobSource, SafeDir, materialize_tree};
use lenrek::kernel::{
    CONFIG_FILE, CollapseMode, DeltaEntry, Entry, LawConfig, LenrekError, ProofNode, Result,
    STORE_DIR, WorldOutcome, admit_genesis, admit_law_step, admit_world_step, authorize_law_amend,
    authorize_world_law, check_law_orthogonality, check_world_orthogonality, diff, hash_blob,
    hash_law, hash_world, is_protected, project, reject_actor_newly_unignored,
};
use lenrek::sandbox::{self, ProbeOutcome, new_work_shadow, run_actor, run_probes};
use lenrek::store::{
    commit_admitted, has_store, load_node, load_verified_baseline, load_verified_snapshot,
    parse_law_toml, read_head_from_store, recover_wal_if_present, resolve_node_hash, revert_head,
    scan_workspace, walk_chronological,
};
use serde_json::json;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::str::FromStr;

const HELP: &str = concat!(
    "lenrek — sovereign proof-carrying reality kernel (v",
    env!("CARGO_PKG_VERSION"),
    ": W ⊥ L, openat2, bind-mount)\n\n",
    "USAGE:\n",
    "  lenrek init [-m <msg>] [--collapse ask|never]\n",
    "  lenrek status [--json] [--trust-law]\n",
    "  lenrek run [-m <msg>] [--collapse ask|auto|never] [--host-access] [--verify-baseline] [--trust-law] -- <cmd...>\n",
    "  lenrek amend [-m <msg>] [--reprobe] [--host-access] [--collapse ask|never] [-- <cmd...>]\n",
    "  lenrek log [--limit <N>] [--json]\n",
    "  lenrek show [id] [--json]\n",
    "  lenrek verify [--replay [id] [--trust-law]]\n",
    "  lenrek revert [--collapse ask|never]\n",
);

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

const MAX_PREVIEW_FILE_BYTES: usize = 64 * 1024;
const MAX_PREVIEW_LINES_PER_FILE: usize = 80;
const MAX_PREVIEW_LINES_TOTAL: usize = 400;

fn sanitize_terminal(s: &str, keep_newlines: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c.is_control() && c != '\t' && !(keep_newlines && c == '\n') {
            let code = u32::from(c);
            if code <= 0xff {
                out.push_str(&format!("\\x{code:02x}"));
            } else {
                out.push_str(&format!("\\u{{{code:04x}}}"));
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn sanitize_terminal_str(s: &str) -> String {
    sanitize_terminal(s, true)
}

fn sanitize_terminal_line(s: &str) -> String {
    sanitize_terminal(s, false)
}

const MYERS_MAX_D: usize = 128;

fn read_entry_capped(
    src: &BlobSource<'_>,
    entry: &Entry,
    path: &str,
    max_bytes: usize,
) -> Result<(Option<Vec<u8>>, u64)> {
    match entry {
        Entry::File { sha256, .. } => match src {
            BlobSource::Cas(objs) => objs.read_file_capped(sha256, max_bytes),
            BlobSource::Dir(dir) => dir.read_file_capped(path, max_bytes),
        },
        Entry::Symlink { .. } => Ok((None, 0)),
    }
}

enum DiffOp<'a> {
    Del(usize, &'a str),
    Add(usize, &'a str),
}

fn myers_diff<'a>(
    a: &[&'a str],
    b: &[&'a str],
    base_a: usize,
    base_b: usize,
) -> Option<Vec<DiffOp<'a>>> {
    let (n, m) = (a.len(), b.len());
    if n == 0 && m == 0 {
        return Some(Vec::new());
    }
    let offset = MYERS_MAX_D as isize;
    let mut v = vec![-1isize; 2 * MYERS_MAX_D + 1];
    v[(offset + 1) as usize] = 0;
    let mut trace: Vec<Vec<isize>> = Vec::new();
    let mut found_d = None;

    'outer: for d in 0..=MYERS_MAX_D {
        trace.push(v.clone());
        let di = d as isize;
        for k in (-di..=di).step_by(2) {
            let idx = (k + offset) as usize;
            let down = k == -di || (k != di && v[idx - 1] < v[idx + 1]);
            let start_x = if down { v[idx + 1] } else { v[idx - 1] + 1 };
            if start_x < 0 || (start_x as usize) > n {
                v[idx] = -1;
                continue;
            }
            let start_y = start_x - k;
            if start_y < 0 || (start_y as usize) > m {
                v[idx] = -1;
                continue;
            }
            let mut x = start_x as usize;
            let mut y = start_y as usize;
            while x < n && y < m && a[x] == b[y] {
                x += 1;
                y += 1;
            }
            v[idx] = x as isize;
            if x == n && y == m {
                found_d = Some(d);
                break 'outer;
            }
        }
    }

    let d_end = found_d?;
    let mut ops = Vec::with_capacity(d_end);
    let mut x = n;
    let mut y = m;
    for d in (1..=d_end).rev() {
        let prev_v = &trace[d];
        let k = x as isize - y as isize;
        let di = d as isize;
        let idx = (k + offset) as usize;
        let down = k == -di || (k != di && prev_v[idx - 1] < prev_v[idx + 1]);
        let prev_k = if down { k + 1 } else { k - 1 };
        let prev_x = prev_v[(prev_k + offset) as usize] as usize;
        let prev_y = (prev_x as isize - prev_k) as usize;
        let mid_x = if down { prev_x } else { prev_x + 1 };
        while x > mid_x && y > prev_y {
            x -= 1;
            y -= 1;
        }
        if down {
            ops.push(DiffOp::Add(base_b + prev_y + 1, b[prev_y]));
        } else {
            ops.push(DiffOp::Del(base_a + prev_x + 1, a[prev_x]));
        }
        x = prev_x;
        y = prev_y;
    }
    ops.reverse();
    Some(ops)
}

fn emit_head_tail(
    tag: &str,
    slice: &[&str],
    base_ln: usize,
    cap: usize,
    budget: &mut usize,
) -> bool {
    if slice.is_empty() {
        return false;
    }
    let mut clipped = false;
    let half = (cap / 2).max(1);
    if slice.len() <= cap && slice.len() <= *budget {
        for (idx, line) in slice.iter().enumerate() {
            eprintln!(
                "  {tag}L{}: {}",
                base_ln + idx + 1,
                sanitize_terminal_line(line)
            );
            *budget -= 1;
        }
    } else {
        clipped = true;
        let head_n = slice.len().min(half).min(*budget);
        for (idx, line) in slice.iter().take(head_n).enumerate() {
            eprintln!(
                "  {tag}L{}: {}",
                base_ln + idx + 1,
                sanitize_terminal_line(line)
            );
            *budget -= 1;
        }
        let rem_slice = slice.len().saturating_sub(head_n);
        let tail_n = rem_slice.min(half).min(*budget);
        let mid_omitted = slice.len().saturating_sub(head_n + tail_n);
        if mid_omitted > 0 {
            eprintln!("  ... ({mid_omitted} {tag} middle lines omitted)");
        }
        let tail_start = slice.len() - tail_n;
        for (off, line) in slice[tail_start..].iter().enumerate() {
            eprintln!(
                "  {tag}L{}: {}",
                base_ln + tail_start + off + 1,
                sanitize_terminal_line(line)
            );
            *budget -= 1;
        }
    }
    clipped
}

fn print_line_diff(old_s: &str, new_s: &str, budget: &mut usize) -> bool {
    let old_lines: Vec<&str> = old_s.lines().collect();
    let new_lines: Vec<&str> = new_s.lines().collect();
    let mut pref = 0usize;
    while pref < old_lines.len() && pref < new_lines.len() && old_lines[pref] == new_lines[pref] {
        pref += 1;
    }
    let mut suff = 0usize;
    while suff < old_lines.len().saturating_sub(pref)
        && suff < new_lines.len().saturating_sub(pref)
        && old_lines[old_lines.len() - 1 - suff] == new_lines[new_lines.len() - 1 - suff]
    {
        suff += 1;
    }
    let removed = &old_lines[pref..old_lines.len() - suff];
    let added = &new_lines[pref..new_lines.len() - suff];
    let max_del = MAX_PREVIEW_LINES_PER_FILE / 2;
    let max_add = MAX_PREVIEW_LINES_PER_FILE / 2;
    let mut clipped = false;

    if let Some(ops) = myers_diff(removed, added, pref, pref) {
        let mut del_used = 0usize;
        let mut add_used = 0usize;
        for op in ops {
            if *budget == 0 {
                clipped = true;
                break;
            }
            match op {
                DiffOp::Del(ln, line) => {
                    if del_used >= max_del {
                        clipped = true;
                        continue;
                    }
                    eprintln!("  -L{ln}: {}", sanitize_terminal_line(line));
                    del_used += 1;
                    *budget -= 1;
                }
                DiffOp::Add(ln, line) => {
                    if add_used >= max_add {
                        clipped = true;
                        continue;
                    }
                    eprintln!("  +L{ln}: {}", sanitize_terminal_line(line));
                    add_used += 1;
                    *budget -= 1;
                }
            }
        }
    } else {
        clipped = true;
        let _ = emit_head_tail("-", removed, pref, max_del, budget);
        let _ = emit_head_tail("+", added, pref, max_add, budget);
    }
    if clipped {
        eprintln!("  ... (file diff truncated)");
    }
    clipped
}

fn print_delta_preview(
    delta: &[DeltaEntry],
    old_law: &LawConfig,
    new_law: &LawConfig,
    old_src: &BlobSource<'_>,
    new_src: &BlobSource<'_>,
) -> Result<usize> {
    let mut ordered: Vec<&DeltaEntry> = Vec::with_capacity(delta.len());
    ordered.extend(delta.iter().filter(|d| d.path == CONFIG_FILE));
    ordered.extend(delta.iter().filter(|d| {
        d.path != CONFIG_FILE && (is_protected(old_law, &d.path) || is_protected(new_law, &d.path))
    }));
    ordered.extend(delta.iter().filter(|d| {
        d.path != CONFIG_FILE && !is_protected(old_law, &d.path) && !is_protected(new_law, &d.path)
    }));

    let mut budget = MAX_PREVIEW_LINES_TOTAL;
    let mut truncated_files = 0usize;
    for d in ordered {
        let tag = match (&d.old, &d.new) {
            (None, Some(_)) => "+",
            (Some(_), None) => "-",
            _ => "~",
        };
        eprintln!("  delta {tag} {}", sanitize_terminal_line(&d.path));
        match (&d.old, &d.new) {
            (Some(Entry::File { exec: e1, .. }), Some(Entry::File { exec: e2, .. }))
                if e1 != e2 =>
            {
                let m1 = if *e1 { "0755" } else { "0644" };
                let m2 = if *e2 { "0755" } else { "0644" };
                eprintln!("  mode {m1} -> {m2}");
            }
            _ => {}
        }
        if let Some(Entry::Symlink { target }) = &d.old {
            eprintln!("  - symlink -> {}", sanitize_terminal_line(target));
        }
        if let Some(Entry::Symlink { target }) = &d.new {
            eprintln!("  + symlink -> {}", sanitize_terminal_line(target));
        }
        let has_file = matches!(&d.old, Some(Entry::File { .. }))
            || matches!(&d.new, Some(Entry::File { .. }));
        if !has_file {
            continue;
        }
        if budget == 0 {
            truncated_files += 1;
            eprintln!("  ... (diff omitted: preview budget exhausted)");
            continue;
        }
        let (old_b, old_sz) = match &d.old {
            Some(e @ Entry::File { .. }) => {
                read_entry_capped(old_src, e, &d.path, MAX_PREVIEW_FILE_BYTES)?
            }
            _ => (Some(Vec::new()), 0),
        };
        let (new_b, new_sz) = match &d.new {
            Some(e @ Entry::File { .. }) => {
                read_entry_capped(new_src, e, &d.path, MAX_PREVIEW_FILE_BYTES)?
            }
            _ => (Some(Vec::new()), 0),
        };
        if let (Some(ob), Some(nb)) = (old_b, new_b) {
            if ob.is_empty() && nb.is_empty() {
                continue;
            }
            if let (Ok(os), Ok(ns)) = (std::str::from_utf8(&ob), std::str::from_utf8(&nb)) {
                if print_line_diff(os, ns, &mut budget) {
                    truncated_files += 1;
                }
                continue;
            }
        }
        let oh = match &d.old {
            Some(Entry::File { sha256, .. }) => &sha256[..12],
            _ => "none",
        };
        let nh = match &d.new {
            Some(Entry::File { sha256, .. }) => &sha256[..12],
            _ => "none",
        };
        eprintln!("  binary/large: {old_sz}B ({oh}) -> {new_sz}B ({nh})");
        budget = budget.saturating_sub(1);
    }
    Ok(truncated_files)
}

fn print_failed_probes(outcomes: &[ProbeOutcome]) {
    for o in outcomes {
        if o.passed {
            continue;
        }
        let reason = if o.exit_code == 124 {
            "exit 124, timed out".to_string()
        } else {
            format!("exit {}", o.exit_code)
        };
        eprintln!(
            "--- probe `{}` failed ({reason}) ---",
            sanitize_terminal_line(&o.name)
        );
        let trimmed = o.tail.trim_end();
        if !trimmed.is_empty() {
            eprintln!("{}", sanitize_terminal_str(trimmed));
        }
    }
}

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
    let raw_bytes = ws_dir.read_file_bytes(CONFIG_FILE)?;
    let raw_cfg = std::str::from_utf8(&raw_bytes)
        .map_err(|_| LenrekError::Invalid(format!("non-UTF-8 {CONFIG_FILE}")))?;
    if !matches!(u0.get(CONFIG_FILE), Some(Entry::File { sha256, .. }) if *sha256 == hash_blob(&raw_bytes))
    {
        return Err(LenrekError::Invalid(format!(
            "{CONFIG_FILE} modified during init"
        )));
    }
    eprintln!(
        "=== {CONFIG_FILE} ===\n{}===================",
        sanitize_terminal_str(raw_cfg)
    );
    let confirmed = confirm_tty("Execute genesis invariants under this Law?");
    let auth = authorize_law_amend(&spec, confirmed)?;
    let rep = run_probes(&ws, &BlobSource::Dir(&ws_dir), &u0, &auth, false)?;
    print_failed_probes(&rep.outcomes);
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

fn format_sanitized_list(items: &[String]) -> String {
    if items.is_empty() {
        return "(none)".to_string();
    }
    items
        .iter()
        .map(|s| format!("{:?}", sanitize_terminal_line(s)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn print_law_execution_preview(
    context: &str,
    node_id: Option<&str>,
    world_hash: &str,
    law_hash: &str,
    spec: &lenrek::kernel::LawSpec,
) {
    eprintln!("=== Law execution preview ({context}) ===");
    if let Some(id) = node_id {
        eprintln!("  node: {id}");
    }
    eprintln!("  W={} L={}", &world_hash[..12], &law_hash[..12]);
    eprintln!(
        "  read_allow: {}",
        format_sanitized_list(&spec.law.read_allow)
    );
    eprintln!(
        "  rw_allow:   {}",
        format_sanitized_list(&spec.law.rw_allow)
    );
    eprintln!(
        "  env_allow:  {}",
        format_sanitized_list(&spec.law.env_allow)
    );
    for inv in &spec.invariant {
        let cmd = inv
            .cmd
            .iter()
            .map(|a| format!("{:?}", sanitize_terminal_line(a)))
            .collect::<Vec<_>>()
            .join(" ");
        eprintln!(
            "  invariant `{}` (w={}): [{}]",
            sanitize_terminal_line(&inv.name),
            inv.weight,
            cmd
        );
    }
    eprintln!("==========================================");
}

fn cmd_status(args: &[String]) -> Result<()> {
    let (mut json_out, mut trust_law) = (false, false);
    for a in &args[1..] {
        match a.as_str() {
            "--json" => json_out = true,
            "--trust-law" => trust_law = true,
            o => return Err(LenrekError::Usage(format!("unknown flag `{o}`"))),
        }
    }
    let ws = PathBuf::from(".");
    let (ws_dir, u, spec) = scan_workspace(&ws)?;
    let (wt, pt) = project(&u, &spec.law);
    let (wh, lh) = (hash_world(&wt)?, hash_law(&pt)?);
    let confirmed = if trust_law {
        true
    } else {
        print_law_execution_preview("status", None, &wh, &lh, &spec);
        confirm_tty(&format!(
            "Execute status probes under Law L={} (W={})?",
            &lh[..12],
            &wh[..12]
        ))
    };
    let auth = authorize_law_amend(&spec, confirmed)?;
    if !trust_law {
        let (_, u_after, spec_after) = scan_workspace(&ws)?;
        if u_after != u || spec_after != spec {
            return Err(LenrekError::Rejected(
                "workspace changed during confirmation; re-run `lenrek status` to confirm".into(),
            ));
        }
    }
    let rep = run_probes(&ws, &BlobSource::Dir(&ws_dir), &u, &auth, false)?;
    print_failed_probes(&rep.outcomes);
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
    let (mut msg, mut col_ov, mut host_access, mut verify_base, mut trust_law, mut i, mut child) =
        (None, None, false, false, false, 1, vec![]);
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
            "--trust-law" => trust_law = true,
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
    let pre_dry_run = col_ov == Some(CollapseMode::Never)
        || (col_ov.is_none()
            && SafeDir::open_root(&ws)
                .and_then(|d| d.read_file_bytes(CONFIG_FILE))
                .ok()
                .and_then(|b| {
                    std::str::from_utf8(&b)
                        .ok()
                        .and_then(|s| parse_law_toml(s).ok())
                })
                .is_some_and(|spec| spec.law.collapse == CollapseMode::Never));
    if !pre_dry_run && has_store(&ws) {
        recover_wal_if_present(&ws, &SafeDir::open_root(&ws)?)?;
    }
    // LOCK_SH is held inside load_verified_baseline and released BEFORE confirmation, actor, or probes.
    let (_ws_dir, objs, _nodes, verified) = load_verified_baseline(&ws)?;
    let base = verified.baseline();
    let (_, _, live_law) = scan_workspace(&ws)?;
    if base.law() != &live_law {
        return Err(LenrekError::Rejected(
            "lenrek.toml changed; use `lenrek amend` for Law steps".into(),
        ));
    }
    let confirmed = if trust_law {
        true
    } else {
        print_law_execution_preview(
            "run",
            Some(&base.head().node_hash),
            base.world_hash(),
            base.law_hash(),
            base.law(),
        );
        confirm_tty(&format!(
            "Execute run probes for HEAD {} under Law L={} (W={})?",
            &base.head().node_hash[..12],
            &base.law_hash()[..12],
            &base.world_hash()[..12]
        ))
    };
    let auth = authorize_world_law(base, &live_law, confirmed)?;
    if !trust_law {
        let (_, _, _, re_verified) = load_verified_baseline(&ws)?;
        let re_base = re_verified.baseline();
        if re_base.head().node_hash != base.head().node_hash
            || re_base.world_hash() != base.world_hash()
            || re_base.law_hash() != base.law_hash()
            || re_base.law() != base.law()
        {
            return Err(LenrekError::Rejected(
                "baseline changed during confirmation; re-run `lenrek run` to confirm".into(),
            ));
        }
    }
    let col = col_ov.unwrap_or(base.law().law.collapse);
    let use_store_tmp = col != CollapseMode::Never;

    if verify_base {
        let rep1 = run_probes(
            &ws,
            &BlobSource::Cas(&objs),
            base.tree(),
            &auth,
            use_store_tmp,
        )?;
        if rep1.metrics != base.head().after {
            print_failed_probes(&rep1.outcomes);
            return Err(LenrekError::Rejected(
                "host drift detected vs HEAD baseline; run `lenrek amend --reprobe`".into(),
            ));
        }
    }

    let actor_sh = new_work_shadow(&ws, use_store_tmp)?;
    let actor_dir = SafeDir::open_root(&actor_sh.path)?;
    materialize_tree(&BlobSource::Cas(&objs), base.tree(), &actor_dir)?;
    run_actor(&ws, &actor_sh.path, &base.law().law, host_access, &child)?;

    let (cfg_a_bytes, u2) = (
        actor_dir.read_file_bytes(CONFIG_FILE)?,
        actor_dir.scan_tree(&base.law().law)?,
    );
    let law_a = parse_law_toml(
        std::str::from_utf8(&cfg_a_bytes).map_err(|_| LenrekError::Invalid("bad cfg".into()))?,
    )?;
    let d_pre = diff(base.tree(), &u2);
    let (_, p1) = project(base.tree(), &base.law().law);
    check_world_orthogonality(&d_pre, &base.law().law, &p1, &u2, &law_a.law)?;

    let rep2 = run_probes(&ws, &BlobSource::Dir(&actor_dir), &u2, &auth, use_store_tmp)?;
    print_failed_probes(&rep2.outcomes);
    let e_before = base.head().after.energy;
    let e_after = rep2.metrics.energy;
    let outcome = admit_world_step(
        base,
        &u2,
        &auth,
        rep2.metrics,
        col,
        || {
            if let Ok(trunc) = print_delta_preview(
                &d_pre,
                &base.law().law,
                &base.law().law,
                &BlobSource::Cas(&objs),
                &BlobSource::Dir(&actor_dir),
            ) && trunc > 0
            {
                eprintln!("WARNING: preview truncated ({trunc} file(s) clipped/omitted)");
            }
            confirm_tty(&format!(
                "Commit WorldStep (E {e_before} -> {e_after}, {} files)?",
                d_pre.len()
            ))
        },
        msg,
    )?;

    let admitted = match outcome {
        WorldOutcome::DryRun {
            energy_before,
            energy_after,
            changed,
        } => {
            println!("DRY-RUN ADMISSIBLE: E {energy_before} -> {energy_after}, {changed} files");
            return Ok(());
        }
        WorldOutcome::Admitted(a) => *a,
    };
    commit_admitted(
        &ws,
        &actor_dir,
        &admitted,
        Some((base.world_hash(), base.law_hash(), &base.head().node_hash)),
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
    let use_store_tmp = col != CollapseMode::Never;
    if use_store_tmp && has_store(&ws) {
        recover_wal_if_present(&ws, &SafeDir::open_root(&ws)?)?;
    }
    let (ws_dir, objs, _nodes, verified) = load_verified_baseline(&ws)?;
    let base = verified.baseline();

    if reprobe {
        let confirmed = confirm_tty("Re-probe existing workspace baseline to re-anchor energy?");
        let auth = authorize_law_amend(base.law(), confirmed)?;
        let rep = run_probes(
            &ws,
            &BlobSource::Cas(&objs),
            base.tree(),
            &auth,
            use_store_tmp,
        )?;
        print_failed_probes(&rep.outcomes);
        let admitted = admit_law_step(base, base.tree(), &auth, rep.metrics, msg)?;
        if col == CollapseMode::Never {
            println!(
                "DRY-RUN REPROBE ADMISSIBLE: E {} -> {}",
                base.head().after.energy,
                admitted.node.after.energy
            );
            return Ok(());
        }
        commit_admitted(
            &ws,
            &ws_dir,
            &admitted,
            Some((base.world_hash(), base.law_hash(), &base.head().node_hash)),
        )?;
        println!(
            "AMENDED {} E={}",
            &admitted.node.node_hash[..12],
            admitted.node.after.energy
        );
        return Ok(());
    }

    let actor_sh = new_work_shadow(&ws, use_store_tmp)?;
    let actor_dir = SafeDir::open_root(&actor_sh.path)?;
    materialize_tree(&BlobSource::Cas(&objs), base.tree(), &actor_dir)?;
    run_actor(&ws, &actor_sh.path, &base.law().law, host_access, &child)?;

    let cfg2_bytes = actor_dir.read_file_bytes(CONFIG_FILE)?;
    let spec2 = parse_law_toml(
        std::str::from_utf8(&cfg2_bytes).map_err(|_| LenrekError::Invalid("bad cfg".into()))?,
    )?;
    let mut u2 = actor_dir.scan_tree(&spec2.law)?;
    // P3: un-ignoring a path and creating/modifying a file on that newly visible path must be
    // separate steps (including for protected paths); newly un-ignored entries come strictly from
    // already-existing live disk files.
    reject_actor_newly_unignored(&u2, &base.law().law)?;
    if spec2.law != base.law().law {
        let live_under_new = ws_dir.scan_tree(&spec2.law)?;
        let mut newly_unignored = lenrek::kernel::Tree::new();
        for (k, entry) in live_under_new {
            if lenrek::kernel::is_ignored(&base.law().law, &k) {
                newly_unignored.insert(k, entry);
            }
        }
        if !newly_unignored.is_empty() {
            materialize_tree(&BlobSource::Dir(&ws_dir), &newly_unignored, &actor_dir)?;
            u2.extend(newly_unignored);
        }
    }
    let delta = diff(base.tree(), &u2);

    check_law_orthogonality(&delta, &base.law().law, &spec2.law)?;
    let truncated = print_delta_preview(
        &delta,
        &base.law().law,
        &spec2.law,
        &BlobSource::Cas(&objs),
        &BlobSource::Dir(&actor_dir),
    )?;
    if truncated > 0 {
        eprintln!("WARNING: preview truncated ({truncated} file(s) clipped/omitted)");
    }

    // Typestate invariant: authorize_law_amend requires confirmation EVEN when col == CollapseMode::Never!
    let confirmed = confirm_tty("Execute invariants under amended Law?");
    let auth = authorize_law_amend(&spec2, confirmed)?;
    let rep = run_probes(&ws, &BlobSource::Dir(&actor_dir), &u2, &auth, use_store_tmp)?;
    print_failed_probes(&rep.outcomes);
    let admitted = admit_law_step(base, &u2, &auth, rep.metrics, msg)?;
    if col == CollapseMode::Never {
        println!(
            "DRY-RUN AMEND ADMISSIBLE: E {} -> {}, {} files",
            base.head().after.energy,
            admitted.node.after.energy,
            admitted.node.delta.len()
        );
        return Ok(());
    }
    commit_admitted(
        &ws,
        &actor_dir,
        &admitted,
        Some((base.world_hash(), base.law_hash(), &base.head().node_hash)),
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
    let (mut replay_id, mut replay, mut trust_law) = (None, false, false);
    for a in &args[1..] {
        match a.as_str() {
            "--replay" => replay = true,
            "--trust-law" => trust_law = true,
            s if !s.starts_with('-') && replay_id.is_none() => replay_id = Some(s.to_string()),
            o => return Err(LenrekError::Usage(format!("unexpected `{o}`"))),
        }
    }
    if replay_id.is_some() && !replay {
        return Err(LenrekError::Usage(
            "`lenrek verify <id>` requires `--replay` (use `lenrek verify --replay <id>`)".into(),
        ));
    }
    if trust_law && !replay {
        return Err(LenrekError::Usage(
            "`--trust-law` is only valid with `--replay`".into(),
        ));
    }
    let ws = PathBuf::from(".");
    // LOCK_SH is held inside load_verified_snapshot and released BEFORE confirmation or probes.
    let (_ws_dir, objs, _nodes_dir, chain, verified) = load_verified_snapshot(&ws)?;
    let base = verified.baseline();
    if replay {
        let target_node = match replay_id.as_deref() {
            None => chain.last(),
            Some(p) => {
                let low = p.to_ascii_lowercase();
                if low.len() < 4 || !low.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return Err(LenrekError::Usage(format!("invalid node prefix `{p}`")));
                }
                let hits: Vec<&ProofNode> = chain
                    .iter()
                    .filter(|n| n.node_hash.starts_with(&low))
                    .collect();
                match hits.as_slice() {
                    [one] => Some(*one),
                    [] => {
                        return Err(LenrekError::Invalid(format!(
                            "node `{p}` not found on active HEAD chain"
                        )));
                    }
                    _ => {
                        return Err(LenrekError::Invalid(format!("ambiguous node prefix `{p}`")));
                    }
                }
            }
        }
        .ok_or_else(|| LenrekError::Tampered("empty proof chain".into()))?;
        let mut u = lenrek::kernel::Tree::new();
        for n in &chain {
            u = lenrek::kernel::apply(&u, &n.delta)?;
            if n.node_hash == target_node.node_hash {
                let Entry::File { sha256, .. } = u.get(CONFIG_FILE).unwrap() else {
                    unreachable!()
                };
                let cfg_bytes = objs.read_file_bytes(sha256)?;
                if hash_blob(&cfg_bytes) != *sha256 {
                    return Err(LenrekError::Tampered(
                        "corrupt replay lenrek.toml blob".into(),
                    ));
                }
                let spec = parse_law_toml(
                    std::str::from_utf8(&cfg_bytes)
                        .map_err(|_| LenrekError::Tampered("bad cfg".into()))?,
                )?;
                let confirmed = if trust_law {
                    true
                } else {
                    print_law_execution_preview(
                        "verify --replay",
                        Some(&n.node_hash),
                        &n.w2,
                        &n.l2,
                        &spec,
                    );
                    confirm_tty(&format!(
                        "Execute replay probes for node {} under Law L={}?",
                        &n.node_hash[..12],
                        &n.l2[..12]
                    ))
                };
                let auth = authorize_law_amend(&spec, confirmed)?;
                let rep = run_probes(&ws, &BlobSource::Cas(&objs), &u, &auth, false)?;
                if rep.metrics != n.after {
                    print_failed_probes(&rep.outcomes);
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
        verified.chain_len(),
        &base.head().node_hash[..12],
        &base.world_hash()[..12],
        &base.law_hash()[..12]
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
        eprintln!(
            "  revert {:?} {} -> {}",
            h.kind,
            &h.node_hash[..12],
            h.parent.as_deref().map_or("none", |p| &p[..12])
        );
        for d in h.delta.iter().take(40) {
            let tag = match (&d.old, &d.new) {
                (None, Some(_)) => "-",
                (Some(_), None) => "+",
                _ => "~",
            };
            eprintln!("  revert {tag} {}", sanitize_terminal_line(&d.path));
        }
        if h.delta.len() > 40 {
            eprintln!("  ... ({} more files)", h.delta.len() - 40);
        }
        confirm_tty(&format!(
            "Revert HEAD {} -> {}?",
            &h.node_hash[..12],
            h.parent.as_deref().map_or("none", |p| &p[..12])
        ))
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

fn print_live_diverged(law: &[DeltaEntry], world: &[DeltaEntry]) {
    eprintln!(
        "TAMPERED: live workspace diverged from HEAD (L: {}, W: {})",
        law.len(),
        world.len()
    );
    for (axis, entries) in [("L", law), ("W", world)] {
        for de in entries.iter().take(20) {
            let tag = match (&de.old, &de.new) {
                (None, Some(_)) => "+",
                (Some(_), None) => "-",
                _ => "~",
            };
            eprintln!("  [{axis}] {tag} {}", sanitize_terminal_line(&de.path));
        }
        if entries.len() > 20 {
            eprintln!("  ... ({} more [{axis}])", entries.len() - 20);
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("__exec") {
        return ExitCode::from(sandbox::exec_child(&args[1..]) as u8);
    }
    if args.first().map(String::as_str) == Some("__exec-init") {
        return ExitCode::from(sandbox::exec_init(&args[1..]) as u8);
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
            match &e {
                LenrekError::LiveDiverged { law, world } => print_live_diverged(law, world),
                _ => eprintln!("{e}"),
            }
            ExitCode::from(e.exit_code() as u8)
        }
    }
}
