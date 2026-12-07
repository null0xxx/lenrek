# The Four Laws of `lenrek`

`lenrek` is defined backwards from the proof that holds at the end.
The code (`src/kernel.rs`, `src/shell/`, and `verify.py`) is only an executor of this specification.

## Primitive

`H(x) = lowercase_hex(SHA256(x))` (64 lowercase hexadecimal ASCII characters, FIPS 180-4).

All lengths `u32_le(n)` and `u64_le(n)` and `u128_le(n)` are fixed-width unsigned little-endian integers.

---

## Law I — Identity & Separation ($W \perp L$)

### Tracked Workspace (`Tracked(W)`)
- Paths are relative UTF-8 POSIX paths (`/`), with no leading `/`, no `.` or `..` segments, and no NUL bytes.
- Symlink targets (if present) are valid UTF-8 strings.
- Excluded unconditionally: any path containing a component ASCII-case-insensitively equal to `.lenrek` or `.git`.
- `.gitignore` rules inside `W` ONLY are honored (`parents = false`, `git_global = false`, `git_exclude = false`, `require_git = false`, `hidden = false`).
- Special files (FIFOs, sockets, device nodes) are skipped without opening.
- `[law].exclude` in `lenrek.toml` names ignored build caches omitted from shadow copies; it MUST NOT match any tracked file in `Tracked(W)` (fail-closed).

### World Manifest (`LENREK-W1`)
Entries are sorted in ascending UTF-8 byte order of `path`:
- Regular file canonical line:
  `b"F\0" || path_utf8 || b"\0" || format!("{:04o}", mode & 0o777) || b"\0" || sha256_hex || b"\n"`
- Symlink canonical line (non-Unix regular files use mode `0o644` if read-only `0o444`, or `0o755`/`0o644` as observed):
  `b"L\0" || path_utf8 || b"\0" || u64_le(target_utf8.len()) || target_utf8 || b"\n"`

Manifest encoding:
```text
manifest_bytes = b"LENREK-W1\0" || concat(canonical_line(e) for e in sorted_entries)
h(W) = H(manifest_bytes)
```

### Law Fingerprint (`LENREK-L1`)
Computed purely from `(Manifest, protect_prefixes)` where `protect_prefixes` are normalized, sorted, deduplicated prefixes from `[law].protect`:
```text
law_bytes =
    b"LENREK-L1\0"
 || b"TOML\0" || (canonical_line("lenrek.toml") if top-level path == "lenrek.toml" ASCII-ci, else empty)
 || b"IGN\0"  || concat(canonical_line(e) for e in sorted_entries where basename(e.path) == ".gitignore" ASCII-ci)
 || b"PROT\0" || u64_le(prefixes.len())
              || concat(u64_le(p.len()) || p_utf8 for p in prefixes)
              || b"\0"
              || concat(canonical_line(e) for e in sorted_entries where any p: e.path == p || e.path.starts_with(p + "/"))

h(L) = H(law_bytes)
```

---

## Law II — Equilibrium & Pareto Monotonicity

A transition $W_1 \xrightarrow{\Delta} W_2$ is admissible ONLY if:
1. $\Delta \neq \emptyset$ (every path unique, sorted ascending, `before != after`).
2. Let `law_touched` be true iff `law_before != law_after` OR any `d.path` in $\Delta$ matches `lenrek.toml` (ASCII-ci), any `.gitignore` (ASCII-ci basename), or any `[law].protect` prefix (under before or after config).
   - If `law_touched`:
     - Requires explicit `--amend-law`;
     - Forbids `--collapse auto`;
     - If `lenrek.toml` changed, requires displaying the diff and receiving explicit confirmation BEFORE running the modified invariants.
3. If `law_before == law_after`:
   - **De Morgan Pareto:** no invariant `(name, run)` that passed in $W_1$ appears in `failing_after` ($\text{Passed}_1 \subseteq \text{Passed}_2$).
   - **Lyapunov Gate:** either `energy_after < energy_before` (auto-collapsible), or `(energy_before == 0 && energy_after == 0)` (requires explicit human confirmation).

---

## Law III — Non-Disturbance (Hermetic Shadow Execution)

- Observation (`status`) and trial execution (`run`, `verify`) NEVER mutate live `W`.
- Evaluation executes in an isolated `0700` CoW shadow `W'` outside `W` with sensitive environment variables scrubbed, bounded output capture, and process-group timeout termination (`killpg`).
- On Linux: `offline = true` isolates network via `unshare -rn`; `sandbox = true` enforces Landlock ABI V3 (`HardRequirement` + `FullyEnforced`) with write access limited to `W'` + `/dev/null` and a **strict read allowlist** (OS runtime + `W'` + explicit `[law].read_paths`; never blanket `/`).
- On non-Linux hosts: `offline = true` or `sandbox = true` fails closed (exit `2`).
- `status` never creates `.lenrek/`.

---

## Law IV — Unitary Reversibility & Zero-Monopoly Proof

- `invert(Δ)` swaps `before` and `after` for every `DeltaEntry`. Applying `invert(Δ)` to $W_2$ recovers exact manifest $W_1$, and `diff(W_1, W_2) == Δ`.
- `ProofNode` (`schema_version = 1`) commits to:
  ```text
  node_bytes =
      b"LENREK-N1\0"
   || u32_le(schema_version)
   || opt_str(parent)
   || opt_str(message)
   || len_str(world_before)
   || len_str(world_after)
   || len_str(law_before)
   || len_str(law_after)
   || u64_le(energy_before)
   || u64_le(energy_after)
   || pairs(failing_before)
   || pairs(failing_after)
   || delta_enc(delta)
   || u128_le(timestamp_ms)

  id = H(node_bytes)
  ```
  where:
  - `len_str(s) = u64_le(s.len()) || s_utf8`
  - `opt_str(None) = 0u8`, `opt_str(Some(s)) = 1u8 || len_str(s)`
  - `pairs(v) = u64_le(v.len()) || concat(len_str(a) || len_str(b) for (a, b) in v)`
  - `delta_enc(Δ) = u64_le(Δ.len()) || concat(len_str(d.path) || opt_state(d.before) || opt_state(d.after) for d in Δ)`
  - `opt_state(None) = 0u8`
  - `opt_state(Some(File{mode, sha256})) = 1u8 || u32_le(mode & 0o777) || len_str(sha256)`
  - `opt_state(Some(Symlink{target})) = 2u8 || len_str(target)`
- Store layout: `.lenrek/{HEAD, JOURNAL, LOCK, objects/blobs/<sha256>, objects/trees/<world_hash>, objects/nodes/<node_id>.json}`.
- Any independent program implementing this document (e.g., `verify.py`) can verify the complete proof chain and live `HEAD` workspace without running `lenrek`.
