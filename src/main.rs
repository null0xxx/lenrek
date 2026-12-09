#![forbid(unsafe_code)]

use lenrek::fs::{
    BlobSource, LeafKind, MAX_CONFIG_BYTES, SafeDir, lock_shared_existing, materialize_tree,
};
use lenrek::kernel::{
    CONFIG_FILE, CollapseMode, DeltaEntry, Entry, LawConfig, LenrekError, ProofNode, Result,
    STORE_DIR, Tree, WorldOutcome, admit_genesis, admit_law_step, admit_world_step,
    authorize_law_amend, authorize_world_law, check_law_orthogonality, check_world_orthogonality,
    diff, hash_blob, hash_law, hash_world, is_ignored, is_protected, project,
    reject_actor_newly_unignored, verify_newly_unignored_sources,
};
use lenrek::sandbox::{self, ProbeOutcome, new_work_shadow, run_actor, run_probes};
use lenrek::store::{
    commit_admitted, has_store, has_wal_entry, load_node, load_verified_baseline,
    load_verified_snapshot, parse_law_toml, read_head_from_store, recover_wal_if_present,
    resolve_node_hash, revert_head, scan_workspace, walk_chronological,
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
const MAX_PREVIEW_LINE_CHARS: usize = 320;

fn is_unsafe_terminal_char(c: char, keep_newlines: bool) -> bool {
    (c.is_control() && c != '\t' && !(keep_newlines && c == '\n'))
        || matches!(
            c,
            '\u{061c}'
                | '\u{200e}'..='\u{200f}'
                | '\u{202a}'..='\u{202e}'
                | '\u{2066}'..='\u{2069}'
                | '\u{2028}'
                | '\u{2029}'
        )
}

fn sanitize_terminal(s: &str, keep_newlines: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if is_unsafe_terminal_char(c, keep_newlines) {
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

fn format_preview_text(s: &str) -> (String, bool) {
    let san = sanitize_terminal_line(s);
    let mut chars = san.chars();
    let prefix: String = chars.by_ref().take(MAX_PREVIEW_LINE_CHARS).collect();
    if chars.next().is_some() {
        (format!("{prefix} ... (line truncated)"), true)
    } else {
        (san, false)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct DiffLine<'a> {
    text: &'a str,
    no_trailing_nl: bool,
}

fn split_diff_lines(s: &str) -> Vec<DiffLine<'_>> {
    if s.is_empty() {
        return Vec::new();
    }
    s.split_inclusive('\n')
        .map(|chunk| match chunk.strip_suffix('\n') {
            Some(text) => DiffLine {
                text,
                no_trailing_nl: false,
            },
            None => DiffLine {
                text: chunk,
                no_trailing_nl: true,
            },
        })
        .collect()
}

fn format_diff_line(line: &DiffLine<'_>) -> (String, bool) {
    let (mut text, clipped) = format_preview_text(line.text);
    if line.no_trailing_nl {
        text.push_str(" [no trailing newline]");
    }
    (text, clipped)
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
    Del(usize, DiffLine<'a>),
    Add(usize, DiffLine<'a>),
}

fn myers_diff<'a>(
    a: &[DiffLine<'a>],
    b: &[DiffLine<'a>],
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
    slice: &[DiffLine<'_>],
    base_ln: usize,
    cap: usize,
    budget: &mut usize,
) -> bool {
    if slice.is_empty() {
        return false;
    }
    if *budget == 0 {
        return true;
    }
    let mut clipped = false;
    let half = (cap / 2).max(1);
    if slice.len() <= cap && slice.len() <= *budget {
        for (idx, line) in slice.iter().enumerate() {
            let (formatted, line_clipped) = format_diff_line(line);
            if line_clipped {
                clipped = true;
            }
            eprintln!("  {tag}L{}: {formatted}", base_ln + idx + 1);
            *budget -= 1;
        }
    } else {
        clipped = true;
        // Reserve 1 line of budget for the middle-omitted indicator when budget >= 2.
        let content_budget = if *budget >= 2 {
            (*budget - 1).min(cap)
        } else {
            *budget
        };
        let head_n = slice.len().min(half).min(content_budget.div_ceil(2));
        for (idx, line) in slice.iter().take(head_n).enumerate() {
            let (formatted, _) = format_diff_line(line);
            eprintln!("  {tag}L{}: {formatted}", base_ln + idx + 1);
            *budget -= 1;
        }
        let rem_slice = slice.len().saturating_sub(head_n);
        let rem_content = content_budget.saturating_sub(head_n);
        let tail_n = rem_slice.min(half).min(rem_content);
        let mid_omitted = slice.len().saturating_sub(head_n + tail_n);
        if mid_omitted > 0 && *budget > 0 {
            eprintln!("  ... ({mid_omitted} {tag} middle lines omitted)");
            *budget -= 1;
        }
        let tail_start = slice.len() - tail_n;
        for (off, line) in slice[tail_start..].iter().enumerate() {
            if *budget == 0 {
                break;
            }
            let (formatted, _) = format_diff_line(line);
            eprintln!("  {tag}L{}: {formatted}", base_ln + tail_start + off + 1);
            *budget -= 1;
        }
    }
    clipped
}

fn print_line_diff(old_s: &str, new_s: &str, budget: &mut usize) -> bool {
    let old_lines = split_diff_lines(old_s);
    let new_lines = split_diff_lines(new_s);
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
    if removed.is_empty() && added.is_empty() {
        return false;
    }
    if *budget == 0 {
        return true;
    }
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
                    let (formatted, line_clipped) = format_diff_line(&line);
                    if line_clipped {
                        clipped = true;
                    }
                    eprintln!("  -L{ln}: {formatted}");
                    del_used += 1;
                    *budget -= 1;
                }
                DiffOp::Add(ln, line) => {
                    if add_used >= max_add {
                        clipped = true;
                        continue;
                    }
                    let (formatted, line_clipped) = format_diff_line(&line);
                    if line_clipped {
                        clipped = true;
                    }
                    eprintln!("  +L{ln}: {formatted}");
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
    if clipped && *budget > 0 {
        eprintln!("  ... (file diff truncated)");
        *budget -= 1;
    }
    clipped
}

fn order_delta_priority<'a>(
    delta: &'a [DeltaEntry],
    law_a: &LawConfig,
    law_b: &LawConfig,
) -> Vec<&'a DeltaEntry> {
    let mut ordered: Vec<&DeltaEntry> = Vec::with_capacity(delta.len());
    ordered.extend(delta.iter().filter(|d| d.path == CONFIG_FILE));
    ordered.extend(delta.iter().filter(|d| {
        d.path != CONFIG_FILE && (is_protected(law_a, &d.path) || is_protected(law_b, &d.path))
    }));
    ordered.extend(delta.iter().filter(|d| {
        d.path != CONFIG_FILE && !is_protected(law_a, &d.path) && !is_protected(law_b, &d.path)
    }));
    ordered
}

fn print_delta_preview(
    delta: &[DeltaEntry],
    old_law: &LawConfig,
    new_law: &LawConfig,
    old_src: &BlobSource<'_>,
    new_src: &BlobSource<'_>,
) -> Result<usize> {
    let ordered = order_delta_priority(delta, old_law, new_law);

    let mut budget = MAX_PREVIEW_LINES_TOTAL;
    let mut truncated_files = 0usize;
    for (idx, d) in ordered.iter().enumerate() {
        if budget == 0 {
            let remaining = ordered.len() - idx;
            truncated_files += remaining;
            eprintln!("  ... ({remaining} more file(s) omitted: preview budget exhausted)");
            break;
        }
        let mut file_clipped = false;
        let tag = match (&d.old, &d.new) {
            (None, Some(_)) => "+",
            (Some(_), None) => "-",
            _ => "~",
        };
        let (path_disp, path_clipped) = format_preview_text(&d.path);
        if path_clipped {
            file_clipped = true;
        }
        eprintln!("  delta {tag} {path_disp}");
        budget -= 1;

        let mode_line = match (&d.old, &d.new) {
            (Some(Entry::File { exec: e1, .. }), Some(Entry::File { exec: e2, .. }))
                if e1 != e2 =>
            {
                let m1 = if *e1 { "0755" } else { "0644" };
                let m2 = if *e2 { "0755" } else { "0644" };
                Some(format!("  mode {m1} -> {m2}"))
            }
            (None | Some(Entry::Symlink { .. }), Some(Entry::File { exec: true, .. })) => {
                Some("  mode 0755".to_string())
            }
            (Some(Entry::File { exec: true, .. }), None | Some(Entry::Symlink { .. })) => {
                Some("  mode 0755 (removed)".to_string())
            }
            _ => None,
        };
        if let Some(line) = mode_line {
            if budget == 0 {
                file_clipped = true;
            } else {
                eprintln!("{line}");
                budget -= 1;
            }
        }
        if let Some(Entry::Symlink { target }) = &d.old {
            if budget == 0 {
                file_clipped = true;
            } else {
                let (t_disp, t_clipped) = format_preview_text(target);
                if t_clipped {
                    file_clipped = true;
                }
                eprintln!("  - symlink -> {t_disp}");
                budget -= 1;
            }
        }
        if let Some(Entry::Symlink { target }) = &d.new {
            if budget == 0 {
                file_clipped = true;
            } else {
                let (t_disp, t_clipped) = format_preview_text(target);
                if t_clipped {
                    file_clipped = true;
                }
                eprintln!("  + symlink -> {t_disp}");
                budget -= 1;
            }
        }
        let has_file = matches!(&d.old, Some(Entry::File { .. }))
            || matches!(&d.new, Some(Entry::File { .. }));
        let same_content = matches!(
            (&d.old, &d.new),
            (
                Some(Entry::File { sha256: s1, .. }),
                Some(Entry::File { sha256: s2, .. })
            ) if s1 == s2
        );
        if has_file && !same_content {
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
            let both_empty =
                matches!((&old_b, &new_b), (Some(ob), Some(nb)) if ob.is_empty() && nb.is_empty());
            if !both_empty {
                if budget == 0 {
                    file_clipped = true;
                } else if let (Some(ob), Some(nb)) = (old_b, new_b)
                    && let (Ok(os), Ok(ns)) = (std::str::from_utf8(&ob), std::str::from_utf8(&nb))
                {
                    if print_line_diff(os, ns, &mut budget) {
                        file_clipped = true;
                    }
                } else {
                    let oh = match &d.old {
                        Some(Entry::File { sha256, .. }) => &sha256[..12],
                        _ => "none",
                    };
                    let nh = match &d.new {
                        Some(Entry::File { sha256, .. }) => &sha256[..12],
                        _ => "none",
                    };
                    eprintln!("  binary/large: {old_sz}B ({oh}) -> {new_sz}B ({nh})");
                    budget -= 1;
                    file_clipped = true;
                }
            }
        }
        if file_clipped {
            truncated_files += 1;
        }
    }
    Ok(truncated_files)
}

fn verify_config_hash_in_tree(tree: &Tree, expected_hash: &str, context: &str) -> Result<()> {
    if !matches!(tree.get(CONFIG_FILE), Some(Entry::File { sha256, .. }) if *sha256 == expected_hash)
    {
        return Err(LenrekError::Invalid(format!(
            "{CONFIG_FILE} modified during {context}"
        )));
    }
    Ok(())
}

fn confirm_world_step_with_preview(
    delta: &[DeltaEntry],
    law: &LawConfig,
    old_src: &BlobSource<'_>,
    new_src: &BlobSource<'_>,
    e_before: u64,
    e_after: u64,
    confirm: impl FnOnce(&str) -> bool,
) -> Result<bool> {
    let trunc = print_delta_preview(delta, law, law, old_src, new_src)?;
    if trunc > 0 {
        eprintln!("WARNING: preview truncated ({trunc} file(s) clipped/omitted)");
    }
    Ok(confirm(&format!(
        "Commit WorldStep (E {e_before} -> {e_after}, {} files)?",
        delta.len()
    )))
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
    let ws_dir = SafeDir::open_root(&ws)?;
    if has_store(&ws) {
        let store = ws_dir.open_subdir(STORE_DIR)?;
        if read_head_from_store(&store)?.is_some() {
            return Err(LenrekError::Invalid(
                "already initialized (`HEAD` exists)".into(),
            ));
        }
    }
    match ws_dir.leaf_kind_nofollow(CONFIG_FILE)? {
        Some(LeafKind::RegularFile) => {}
        Some(LeafKind::Symlink) => {
            return Err(LenrekError::Invalid(format!(
                "{CONFIG_FILE} must be a regular file (symlink refused)"
            )));
        }
        Some(LeafKind::Other) => {
            return Err(LenrekError::Invalid(format!(
                "{CONFIG_FILE} must be a regular file"
            )));
        }
        None => {
            if col == CollapseMode::Never {
                return Err(LenrekError::Invalid(format!(
                    "missing {CONFIG_FILE} (refusing to create starter config under --collapse never)"
                )));
            }
            ws_dir.create_file_excl_nofollow(CONFIG_FILE, STARTER_CONFIG.as_bytes(), 0o644)?;
            println!(
                "Created starter {CONFIG_FILE}; review it and re-run `lenrek init` to seal Genesis."
            );
            return Ok(());
        }
    }
    let (ws_dir, u0, spec) = scan_workspace(&ws)?;
    let raw_bytes = ws_dir.read_file_bytes_limited(CONFIG_FILE, MAX_CONFIG_BYTES)?;
    let raw_cfg = std::str::from_utf8(&raw_bytes)
        .map_err(|_| LenrekError::Invalid(format!("non-UTF-8 {CONFIG_FILE}")))?;
    verify_config_hash_in_tree(&u0, &hash_blob(&raw_bytes), "init")?;
    eprintln!(
        "=== {CONFIG_FILE} ===\n{}===================",
        sanitize_terminal_str(raw_cfg)
    );
    let confirmed = confirm_tty("Execute genesis invariants under this Law?");
    let auth = authorize_law_amend(&spec, confirmed)?;
    if has_store(&ws) {
        let store = SafeDir::open_root(&ws)?.open_subdir(STORE_DIR)?;
        if read_head_from_store(&store)?.is_some() {
            return Err(LenrekError::Invalid(
                "already initialized (`HEAD` exists)".into(),
            ));
        }
    }
    let (ws_dir_after, u0_after, spec_after) = scan_workspace(&ws)?;
    if u0_after != u0 || spec_after != spec {
        return Err(LenrekError::Rejected(
            "workspace changed during confirmation; re-run `lenrek init` to confirm".into(),
        ));
    }
    let rep = run_probes(&ws, &BlobSource::Dir(&ws_dir_after), &u0, &auth, false)?;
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
    commit_admitted(&ws, &ws_dir_after, &admitted, None)?;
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
                sanitize_terminal_line(&o.name),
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
    if col_ov != Some(CollapseMode::Never) && has_store(&ws) && has_wal_entry(&ws)? {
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

    if actor_dir.leaf_kind_nofollow(CONFIG_FILE)? != Some(LeafKind::RegularFile) {
        return Err(LenrekError::Rejected(format!(
            "WorldStep cannot remove or replace {CONFIG_FILE} (use `lenrek amend`)"
        )));
    }
    let cfg_a_bytes = actor_dir.read_file_bytes_limited(CONFIG_FILE, MAX_CONFIG_BYTES)?;
    let expected_cfg_sha = match base.tree().get(CONFIG_FILE) {
        Some(Entry::File { sha256, .. }) => sha256.as_str(),
        _ => {
            return Err(LenrekError::Tampered(format!(
                "baseline missing regular {CONFIG_FILE}"
            )));
        }
    };
    if hash_blob(&cfg_a_bytes) != expected_cfg_sha {
        return Err(LenrekError::Rejected(format!(
            "WorldStep cannot modify {CONFIG_FILE} (use `lenrek amend`)"
        )));
    }
    let u2 = actor_dir.scan_tree(&base.law().law)?;
    let d_pre = diff(base.tree(), &u2);
    let (_, p1) = project(base.tree(), &base.law().law);
    check_world_orthogonality(&d_pre, &base.law().law, &p1, &u2, &base.law().law)?;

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
            confirm_world_step_with_preview(
                &d_pre,
                &base.law().law,
                &BlobSource::Cas(&objs),
                &BlobSource::Dir(&actor_dir),
                e_before,
                e_after,
                confirm_tty,
            )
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
        print_law_execution_preview(
            "amend --reprobe",
            Some(&base.head().node_hash),
            base.world_hash(),
            base.law_hash(),
            base.law(),
        );
        let confirmed = confirm_tty("Re-probe existing workspace baseline to re-anchor energy?");
        let auth = authorize_law_amend(base.law(), confirmed)?;
        let (re_ws_dir, _, _, re_verified) = load_verified_baseline(&ws)?;
        let re_base = re_verified.baseline();
        if re_base.head().node_hash != base.head().node_hash
            || re_base.world_hash() != base.world_hash()
            || re_base.law_hash() != base.law_hash()
            || re_base.law() != base.law()
        {
            return Err(LenrekError::Rejected(
                "baseline changed during confirmation; re-run `lenrek amend --reprobe` to confirm"
                    .into(),
            ));
        }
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
            &re_ws_dir,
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

    let cfg2_bytes = actor_dir.read_file_bytes_limited(CONFIG_FILE, MAX_CONFIG_BYTES)?;
    let cfg2_hash = hash_blob(&cfg2_bytes);
    let spec2 = parse_law_toml(
        std::str::from_utf8(&cfg2_bytes).map_err(|_| LenrekError::Invalid("bad cfg".into()))?,
    )?;
    let mut u2 = actor_dir.scan_tree(&spec2.law)?;
    verify_config_hash_in_tree(&u2, &cfg2_hash, "amend")?;
    // P3: un-ignoring a path and creating/modifying a file on that newly visible path must be
    // separate steps (including for protected paths); newly un-ignored entries come strictly from
    // already-existing live disk files.
    reject_actor_newly_unignored(&u2, &base.law().law)?;
    if spec2.law != base.law().law {
        let live_under_new = ws_dir.scan_tree(&spec2.law)?;
        let mut newly_unignored = Tree::new();
        for (k, entry) in live_under_new {
            if is_ignored(&base.law().law, &k) {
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
    let (w2_t, p2_t) = project(&u2, &spec2.law);
    let (w2_h, l2_h) = (hash_world(&w2_t)?, hash_law(&p2_t)?);
    let truncated = print_delta_preview(
        &delta,
        &base.law().law,
        &spec2.law,
        &BlobSource::Cas(&objs),
        &BlobSource::Dir(&actor_dir),
    )?;
    print_law_execution_preview("amend", Some(&base.head().node_hash), &w2_h, &l2_h, &spec2);
    if truncated > 0 {
        eprintln!("WARNING: preview truncated ({truncated} file(s) clipped/omitted)");
    }

    // Typestate invariant: authorize_law_amend requires confirmation EVEN when col == CollapseMode::Never!
    let confirmed = confirm_tty("Execute invariants under amended Law?");
    let auth = authorize_law_amend(&spec2, confirmed)?;
    let (re_ws_dir, _, _, re_verified) = load_verified_baseline(&ws)?;
    let re_base = re_verified.baseline();
    if re_base.head().node_hash != base.head().node_hash
        || re_base.world_hash() != base.world_hash()
        || re_base.law_hash() != base.law_hash()
        || re_base.law() != base.law()
    {
        return Err(LenrekError::Rejected(
            "baseline changed during confirmation; re-run `lenrek amend` to confirm".into(),
        ));
    }
    if spec2.law != base.law().law || delta.iter().any(|d| is_ignored(&base.law().law, &d.path)) {
        let live_under_new_after = re_ws_dir.scan_tree(&spec2.law)?;
        verify_newly_unignored_sources(&delta, &base.law().law, &live_under_new_after)?;
    }
    let cfg2_after = actor_dir.read_file_bytes_limited(CONFIG_FILE, MAX_CONFIG_BYTES)?;
    let u2_after = actor_dir.scan_tree(&spec2.law)?;
    if hash_blob(&cfg2_after) != cfg2_hash || u2_after != u2 {
        return Err(LenrekError::Rejected(
            "candidate workspace changed during confirmation; re-run `lenrek amend` to confirm"
                .into(),
        ));
    }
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
    let _lock = lock_shared_existing(&store, "LOCK")?;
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
                sanitize_terminal_line(n.message.as_deref().unwrap_or(""))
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
    let _lock = lock_shared_existing(&store, "LOCK")?;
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
        println!("message: {}", sanitize_terminal_line(m));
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
            Some(Entry::Symlink { target }) => format!(" -> {}", sanitize_terminal_line(target)),
            _ => String::new(),
        };
        println!("  {tag} {}{suf}", sanitize_terminal_line(&d.path));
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
                let cfg_bytes = objs
                    .read_file_bytes_limited(sha256, MAX_CONFIG_BYTES)
                    .map_err(|e| {
                        LenrekError::Tampered(format!("corrupt replay lenrek.toml blob: {e}"))
                    })?;
                if hash_blob(&cfg_bytes) != *sha256 {
                    return Err(LenrekError::Tampered(
                        "corrupt replay lenrek.toml blob".into(),
                    ));
                }
                let spec = parse_law_toml(
                    std::str::from_utf8(&cfg_bytes)
                        .map_err(|_| LenrekError::Tampered("bad cfg".into()))?,
                )
                .map_err(|e| match e {
                    LenrekError::Invalid(m) => LenrekError::Tampered(m),
                    other => other,
                })?;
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
    let rev = revert_head(&ws, dry_run, |h, cur_law, parent_law| {
        eprintln!(
            "  revert {:?} {} -> {}",
            h.kind,
            &h.node_hash[..12],
            h.parent.as_deref().map_or("none", |p| &p[..12])
        );
        let ordered = order_delta_priority(&h.delta, cur_law, parent_law);
        for d in ordered.into_iter().take(40) {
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
                _ => eprintln!("{}", sanitize_terminal_str(&e.to_string())),
            }
            ExitCode::from(e.exit_code() as u8)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use tempfile::TempDir;

    #[test]
    fn m4_sanitize_terminal_escapes_controls_bidi_and_separators() {
        let payload = "a\x1b[31m\u{009b}2J\r\u{061c}\u{200e}\u{200f}\u{202a}\u{202e}\u{2066}\u{2069}\u{2028}\u{2029}\t\nΔ";
        let line = sanitize_terminal_line(payload);
        for bad in [
            '\x1b', '\u{009b}', '\r', '\n', '\u{061c}', '\u{200e}', '\u{200f}', '\u{202a}',
            '\u{202e}', '\u{2066}', '\u{2069}', '\u{2028}', '\u{2029}',
        ] {
            assert!(!line.contains(bad), "raw char {bad:?} leaked in {line:?}");
        }
        assert!(line.contains("\\x1b"));
        assert!(line.contains("\\x9b"));
        assert!(line.contains("\\x0d"));
        assert!(line.contains("\\x0a"));
        assert!(line.contains("\\u{061c}"));
        assert!(line.contains("\\u{200e}"));
        assert!(line.contains("\\u{200f}"));
        assert!(line.contains("\\u{202a}"));
        assert!(line.contains("\\u{202e}"));
        assert!(line.contains("\\u{2066}"));
        assert!(line.contains("\\u{2069}"));
        assert!(line.contains("\\u{2028}"));
        assert!(line.contains("\\u{2029}"));
        assert!(line.contains('\t'));
        assert!(line.contains('Δ'));

        let multi = sanitize_terminal_str(payload);
        assert!(multi.contains('\n'), "sanitize_terminal_str keeps LF");
        assert!(
            !multi.contains('\u{202e}')
                && !multi.contains('\u{2028}')
                && !multi.contains('\x1b')
                && !multi.contains('\r')
        );
    }

    #[test]
    fn h4_diff_lines_bijective_and_line_char_cap() {
        assert!(split_diff_lines("").is_empty());
        let lf = split_diff_lines("hello\n");
        let crlf = split_diff_lines("hello\r\n");
        let no_nl = split_diff_lines("hello");
        assert_ne!(lf, crlf, "LF vs CRLF must be distinct");
        assert_ne!(lf, no_nl, "trailing LF vs no trailing LF must be distinct");
        assert_ne!(crlf, no_nl);

        let (crlf_fmt, crlf_clipped) = format_diff_line(&crlf[0]);
        assert_eq!(crlf_fmt, "hello\\x0d");
        assert!(!crlf_clipped);

        let (no_nl_fmt, no_nl_clipped) = format_diff_line(&no_nl[0]);
        assert_eq!(no_nl_fmt, "hello [no trailing newline]");
        assert!(!no_nl_clipped);

        let long_line = "x".repeat(MAX_PREVIEW_LINE_CHARS + 50);
        let long_diff = split_diff_lines(&long_line);
        let (long_fmt, long_clipped) = format_diff_line(&long_diff[0]);
        assert!(long_clipped);
        assert!(long_fmt.contains("... (line truncated)"));
        assert!(long_fmt.ends_with(" [no trailing newline]"));
        assert!(long_fmt.starts_with(&"x".repeat(MAX_PREVIEW_LINE_CHARS)));
    }

    #[test]
    fn m11_verify_config_hash_in_tree_detects_tamper() {
        let h1 = hash_blob(b"cfg1\n");
        let h2 = hash_blob(b"cfg2\n");
        let mut tree = Tree::new();
        assert!(matches!(
            verify_config_hash_in_tree(&tree, &h1, "amend"),
            Err(LenrekError::Invalid(ref m)) if m == "lenrek.toml modified during amend"
        ));
        tree.insert(
            CONFIG_FILE.into(),
            Entry::Symlink {
                target: "other".into(),
            },
        );
        assert!(matches!(
            verify_config_hash_in_tree(&tree, &h1, "amend"),
            Err(LenrekError::Invalid(ref m)) if m == "lenrek.toml modified during amend"
        ));
        tree.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: h2,
                exec: false,
            },
        );
        assert!(matches!(
            verify_config_hash_in_tree(&tree, &h1, "amend"),
            Err(LenrekError::Invalid(ref m)) if m == "lenrek.toml modified during amend"
        ));
        tree.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: h1.clone(),
                exec: false,
            },
        );
        assert!(verify_config_hash_in_tree(&tree, &h1, "amend").is_ok());
    }

    #[test]
    fn m16_preview_error_propagates_without_invoking_confirm() {
        let tmp = TempDir::new().unwrap();
        let cas_path = tmp.path().join("objects");
        let actor_path = tmp.path().join("actor");
        fs::create_dir_all(&cas_path).unwrap();
        fs::create_dir_all(&actor_path).unwrap();
        fs::write(actor_path.join("a.txt"), "new\n").unwrap();

        let cas_dir = SafeDir::open_root(&cas_path).unwrap();
        let actor_dir = SafeDir::open_root(&actor_path).unwrap();
        let missing_sha = hash_blob(b"old\n");
        let new_sha = hash_blob(b"new\n");
        let delta = vec![DeltaEntry {
            path: "a.txt".into(),
            old: Some(Entry::File {
                sha256: missing_sha,
                exec: false,
            }),
            new: Some(Entry::File {
                sha256: new_sha,
                exec: false,
            }),
        }];

        let mut confirm_called = false;
        let res = confirm_world_step_with_preview(
            &delta,
            &LawConfig::default(),
            &BlobSource::Cas(&cas_dir),
            &BlobSource::Dir(&actor_dir),
            0,
            0,
            |_| {
                confirm_called = true;
                true
            },
        );
        assert!(res.is_err(), "missing CAS blob must fail preview");
        assert!(
            !confirm_called,
            "confirm callback must never run when preview errors"
        );
    }
}
