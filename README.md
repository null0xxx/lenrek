# lenrek (v0.2)

> **`kernel` reversed** — a sovereign, proof-carrying reality kernel for workspaces built backwards from 4 orthogonal mathematical laws.

## The Four Laws ([LAW.md](LAW.md))

1. **Law I — Single Tree & Orthogonal Projections ($W \perp L$):** Tracked files form one finite map `U` filtered by a parser-free 3-set ignore algebra (`ignore_names`, `ignore_prefixes`, `ignore_suffixes` — zero `.gitignore` dependency). `lenrek.toml` and `protect` prefixes project cleanly into Law $P(U)$ while everything else projects into World $W(U)$, with $W \cap P = \emptyset$.
2. **Law II — Orthogonal Transitions & Pareto Equilibrium:** Diagonal transitions mutating $W$ and $L$ together are forbidden:
   - `WorldStep` (`lenrek run`): $L$ fixed ($C_1 = C_2 \land P_1 = P_2$), Pareto monotonicity ($\text{Passed}_1 \subseteq \text{Passed}_2$), and $E_2 < E_1$ (or confirmed $0 \to 0$).
   - `LawStep` (`lenrek amend`): changes only `lenrek.toml`, protected paths, or ignore boundaries, enforced by an unforgeable compile-time typestate gate (`AuthorizedLaw`) requiring pre-execution confirmation even on `--collapse never`.
3. **Law III — Kernel VFS Non-Disturbance:** Both actors and per-invariant probes execute inside `CLONE_NEWUSER | CLONE_NEWNS` with live `W` detached (`chdir("/")`) and shadowed via `mount_bind(w_prime, w_live)`. Default mode adds `CLONE_NEWNET` + Landlock ABI V3 (`FullyEnforced`, strict allowlist, zero blanket `/`); `--host-access` relaxes net/Landlock for human editors while keeping live `W` & `.lenrek/` eclipsed in VFS.
4. **Law IV — Unitary Reversibility, Lock-Time CAS, WAL & Zero Monopoly:** Content-addressed store (`.lenrek/objects/`), crash-atomic WAL, lock-time CAS verification (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`), unitary `revert` across both `WorldStep` and `LawStep`, and 1-to-1 independent live+chain verification by [`verify.py`](verify.py) (Python 3.11+ stdlib only).

## Architecture

- [LAW.md](LAW.md) — frozen specification *above* all code
- [src/kernel.rs](src/kernel.rs) — zero-I/O De Bruijn kernel (`#![forbid(unsafe_code)]`, only `sha2` + `serde`)
- [src/fs.rs](src/fs.rs) — FD-pinned `SafeDir` (`openat2`, `ioctl_ficlone` / `copy_file_range`, 2-phase atomic delta)
- [src/sandbox.rs](src/sandbox.rs) — unified Linux namespace + bind-mount + Landlock V3 confinement
- [src/store.rs](src/store.rs) — CAS store, WAL recovery, lock-time CAS commits, unitary revert
- [src/main.rs](src/main.rs) — thin CLI (`init`, `status`, `run`, `amend`, `log`, `show`, `verify`, `revert`)
- [verify.py](verify.py) — zero-dependency independent proof witness
