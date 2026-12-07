# lenrek

> **`kernel` reversed** — a sovereign, proof-carrying reality kernel built backwards from 4 mathematical laws.

`lenrek` does not care who edits your files (human, script, or agent) and has zero dependency on `.git/`. It enforces conservation of reality across workspace transitions:

1. **Law I — Identity & Separation ($W \perp L$):** `h(W)` hashes tracked files, Unix permissions (`& 0o777`), and symlinks into a canonical `LENREK-W1` manifest. `h(L)` separately fingerprints `lenrek.toml`, `.gitignore`, and `[law].protect` paths (`LENREK-L1`).
2. **Law II — Equilibrium & Pareto Monotonicity:** No passing invariant may regress ($\text{Passed}_1 \subseteq \text{Passed}_2$), energy must strictly decrease (or preserve `0 -> 0` under explicit human consent), and law/protected edits require `--amend-law` (never `--collapse auto`).
3. **Law III — Non-Disturbance:** All probes run inside an isolated `0700` CoW shadow (`W'`) with scrubbed env vars, process-group timeouts, Linux network namespace isolation (`unshare -rn`), and Landlock ABI V3 (`FullyEnforced`) with a strict read-allowlist (never blanket `/`). `lenrek status` never creates `.lenrek/`.
4. **Law IV — Unitary Reversibility & Zero-Monopoly Proof:** Every accepted transition seals an immutable `ProofNode` (`LENREK-N1`), stores CAS blobs/trees + crash-atomic WAL (`JOURNAL`), verifies backward/forward unitarity in $O(N \cdot |\Delta|)$, and can be verified completely independently by the zero-dependency Python verifier (`python3 verify.py`) implementing [`LAW.md`](LAW.md) without running `lenrek`.

---

## Architecture (De Bruijn Split)

- [`LAW.md`](LAW.md) — frozen 1-page specification *above* the code.
- [`src/kernel.rs`](src/kernel.rs) — pure mathematical kernel (`#![forbid(unsafe_code)]`, 0 OS/shadow/CLI code).
- [`src/shell/`](src/shell) — thin OS shell (`shadow.rs`, `probe.rs`, `commit.rs`, `mod.rs`) + [`src/main.rs`](src/main.rs).
- [`verify.py`](verify.py) — independent Python 3 stdlib verifier (no external packages, no trust in `lenrek`).

---

## Usage

```bash
lenrek init                                                     # Generate starter lenrek.toml
lenrek status [--json]                                          # Measure h(W), h(L), E(W', L); exit 0 iff E == 0
lenrek run [-m "..."] [--collapse ask|auto|never] [--amend-law] -- <cmd...>
                                                                # Execute cmd in CoW shadow -> probe -> admit/commit
lenrek log [--limit N] [--json]                                 # Walk verified proof chain
lenrek show [id] [--json]                                       # Show sealed ProofNode + delta
lenrek verify [id] [--structural] [--allow-unsafe-replay]       # Verify chain + replay invariants
python3 verify.py                                               # Independent zero-dependency proof verification
lenrek revert [--amend-law] [--collapse ask|never]              # Unitary HEAD rollback
```

**Exit codes:** `0` = equilibrium / verified / dry-run admitted · `1` = rejected / tampered · `2` = invalid config / CLI / isolation preflight.
