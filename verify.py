#!/usr/bin/env python3
"""Independent zero-dependency proof verifier for lenrek v0.2 (implements LAW.md)."""

import hashlib
import json
import os
import pathlib
import stat
import struct
import sys
import tomllib

KIND_CODES = {"genesis": 0, "world": 1, "law": 2}
CONFIRM_CODES = {"none": 0, "zero_to_zero": 1, "law_amend": 2}


def fail(msg: str) -> None:
    print(f"TAMPERED: {msg}", file=sys.stderr)
    sys.exit(1)


def h256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_hex64(s: object) -> bool:
    return isinstance(s, str) and len(s) == 64 and all(c in "0123456789abcdef" for c in s)


def raw32(s: str) -> bytes:
    if not is_hex64(s):
        fail(f"invalid sha256 `{s}`")
    return bytes.fromhex(s)


def norm_rel(raw: str) -> str:
    if not raw or raw.startswith("/") or raw.endswith("/") or "\0" in raw or "\n" in raw or "\\" in raw:
        fail(f"invalid path `{raw}`")
    if any(seg in ("", ".", "..") for seg in raw.split("/")):
        fail(f"invalid path segment `{raw}`")
    return raw


def enc_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return struct.pack(">Q", len(b)) + b


def enc_opt_e(e: dict | None) -> bytes:
    if e is None:
        return b"\x00"
    if e.get("type") == "file":
        return b"\x01" + raw32(e["sha256"]) + (b"\x01" if e["exec"] else b"\x00")
    if e.get("type") == "symlink":
        return b"\x02" + enc_str(e["target"])
    fail(f"unknown entry `{e}`")
    return b""


def hash_blob(data: bytes) -> str:
    return h256(b"lenrek:blob:v1\0" + data)


def hash_map(domain: bytes, m: dict[str, dict]) -> str:
    items = sorted(m.items(), key=lambda kv: kv[0].encode("utf-8"))
    return h256(domain + struct.pack(">Q", len(items)) + b"".join(enc_str(norm_rel(k)) + enc_opt_e(v) for k, v in items))


def hash_delta(delta: list[dict]) -> str:
    prev = ""
    parts = [b"lenrek:delta:v1\0", struct.pack(">Q", len(delta))]
    for d in delta:
        p = norm_rel(d["path"])
        if d.get("old") == d.get("new") or (prev and prev >= p):
            fail(f"invalid delta entry `{p}`")
        prev = p
        parts.append(enc_str(p) + enc_opt_e(d.get("old")) + enc_opt_e(d.get("new")))
    return h256(b"".join(parts))


def enc_metrics(m: dict) -> bytes:
    passed = m["passed"]
    if passed != sorted(set(passed)):
        fail("unsorted/duplicate passed invariants")
    return struct.pack(">QQ", m["energy"], len(passed)) + b"".join(enc_str(x) for x in passed)


def node_canonical_hash(n: dict) -> str:
    parts = [
        b"lenrek:node:v1\0",
        struct.pack(">IB", n["version"], KIND_CODES[n["kind"]]),
        b"\x00" if n.get("parent") is None else b"\x01" + raw32(n["parent"]),
        b"\x00" if n.get("message") is None else b"\x01" + enc_str(n["message"]),
        raw32(n["w1"]) + raw32(n["w2"]) + raw32(n["l1"]) + raw32(n["l2"]),
        b"\x00" if n.get("before") is None else b"\x01" + enc_metrics(n["before"]),
        enc_metrics(n["after"]),
        bytes([CONFIRM_CODES[n["confirmation"]]]),
        raw32(hash_delta(n["delta"])),
    ]
    return h256(b"".join(parts))


def matches_prefix(path: str, prefix: str) -> bool:
    return path == prefix or path.startswith(prefix + "/")


def norm_rule_set(items: list[str]) -> list[str]:
    return sorted({norm_rel(x) for x in items})


def is_ignored(law: dict, path: str) -> bool:
    if path == "lenrek.toml":
        return False
    segs = path.split("/")
    if segs[0] == ".lenrek" or any(s in law.get("ignore_names", []) for s in segs):
        return True
    if any(matches_prefix(path, norm_rel(q)) for q in law.get("ignore_prefixes", [])):
        return True
    return any(segs[-1].endswith(x) for x in law.get("ignore_suffixes", []))


def is_protected(law: dict, path: str) -> bool:
    return path == "lenrek.toml" or any(matches_prefix(path, norm_rel(q)) for q in law.get("protect", []))


def project(u: dict[str, dict], law: dict) -> tuple[dict[str, dict], dict[str, dict]]:
    w, p = {}, {}
    for k, v in u.items():
        (p if is_protected(law, k) else w)[k] = v
    return w, p


def apply_delta(u: dict[str, dict], delta: list[dict], invert: bool = False) -> dict[str, dict]:
    nxt = dict(u)
    for d in delta:
        old, new = (d.get("new"), d.get("old")) if invert else (d.get("old"), d.get("new"))
        if nxt.get(d["path"]) != old:
            fail(f"pre-image mismatch `{d['path']}`")
        if new is None:
            nxt.pop(d["path"], None)
        else:
            nxt[d["path"]] = new
    return nxt


def verify_energy(spec: dict, m: dict) -> None:
    invs = {i["name"]: i["weight"] for i in spec.get("invariant", [])}
    passed = set(m["passed"])
    if not passed.issubset(invs.keys()):
        fail("unknown passed invariant")
    expected = sum(w for name, w in invs.items() if name not in passed)
    if expected != m["energy"]:
        fail(f"energy mismatch: expected {expected}, got {m['energy']}")


def scan_live_disk(ws: pathlib.Path, law: dict) -> dict[str, dict]:
    root_dev = os.lstat(ws).st_dev
    out: dict[str, dict] = {}

    def walk(dir_path: pathlib.Path, prefix: str) -> None:
        with os.scandir(dir_path) as it:
            for entry in it:
                rel = entry.name if not prefix else f"{prefix}/{entry.name}"
                norm_rel(rel)
                if is_ignored(law, rel):
                    continue
                st = os.lstat(entry.path)
                if stat.S_ISLNK(st.st_mode):
                    if rel == "lenrek.toml":
                        fail("live lenrek.toml cannot be symlink")
                    out[rel] = {"type": "symlink", "target": os.readlink(entry.path)}
                elif stat.S_ISDIR(st.st_mode):
                    if st.st_dev != root_dev:
                        fail(f"cross-device dir `{rel}`")
                    walk(pathlib.Path(entry.path), rel)
                elif stat.S_ISREG(st.st_mode):
                    data = pathlib.Path(entry.path).read_bytes()
                    out[rel] = {"type": "file", "sha256": hash_blob(data), "exec": bool(st.st_mode & 0o111)}

    walk(ws, "")
    return out


def verify_workspace(ws: pathlib.Path) -> None:
    store = ws / ".lenrek"
    if (store / "WAL").exists():
        fail("unresolved .lenrek/WAL")
    head_p = store / "HEAD"
    if head_p.is_symlink() or not head_p.is_file():
        fail("missing .lenrek/HEAD")
    cur: str | None = head_p.read_text(encoding="utf-8").strip()
    if not is_hex64(cur):
        fail("corrupt HEAD")

    chain, seen = [], set()
    while cur is not None:
        if cur in seen:
            fail("cycle in chain")
        seen.add(cur)
        np = store / "nodes" / f"{cur}.json"
        if np.is_symlink() or not np.is_file():
            fail(f"missing node {cur[:12]}")
        n = json.loads(np.read_text(encoding="utf-8"))
        if n.get("node_hash") != cur or n.get("version") != 1 or node_canonical_hash(n) != cur:
            fail(f"node hash mismatch {cur[:12]}")
        chain.append(n)
        cur = n.get("parent")
    chain.reverse()

    def load_blob(sha: str) -> bytes:
        bp = store / "objects" / raw32(sha).hex()
        if bp.is_symlink() or not bp.is_file():
            fail(f"missing blob {sha[:12]}")
        raw = bp.read_bytes()
        if hash_blob(raw) != sha:
            fail(f"corrupt blob {sha[:12]}")
        return raw

    u: dict[str, dict] = {}
    prev: tuple[dict, dict, str, str] | None = None
    empty_w = hash_map(b"lenrek:world:v1\0", {})
    empty_l = hash_map(b"lenrek:law:v1\0", {})

    for i, n in enumerate(chain):
        for d in n["delta"]:
            for st in (d.get("old"), d.get("new")):
                if st and st.get("type") == "file":
                    load_blob(st["sha256"])
        u_next = apply_delta(u, n["delta"])
        if apply_delta(u_next, n["delta"], invert=True) != u:
            fail("inverse delta failed unitarity")
        cfg_e = u_next.get("lenrek.toml")
        if not cfg_e or cfg_e.get("type") != "file":
            fail("missing regular lenrek.toml")
        spec = tomllib.loads(load_blob(cfg_e["sha256"]).decode("utf-8"))
        law_next = spec.get("law", {})
        verify_energy(spec, n["after"])
        w_next, p_next = project(u_next, law_next)
        wh_next, lh_next = hash_map(b"lenrek:world:v1\0", w_next), hash_map(b"lenrek:law:v1\0", p_next)
        if n["w2"] != wh_next or n["l2"] != lh_next:
            fail(f"post-state hash mismatch at {n['node_hash'][:12]}")

        if n["kind"] == "genesis":
            if i != 0 or n.get("parent") is not None or n.get("before") is not None or n["confirmation"] != "law_amend" or n["w1"] != empty_w or n["l1"] != empty_l:
                fail("invalid genesis node")
        else:
            if prev is None:
                fail("missing parent")
            pn, spec_prev, pwh, plh = prev
            law_prev = spec_prev.get("law", {})
            if n["parent"] != pn["node_hash"] or n["before"] != pn["after"] or n["w1"] != pwh or n["l1"] != plh:
                fail("broken chain continuity")
            if n["kind"] == "world":
                if n["l1"] != n["l2"] or not n["delta"] or law_prev != law_next:
                    fail("invalid WorldStep law invariance")
                if any(is_protected(law_prev, d["path"]) for d in n["delta"]):
                    fail("WorldStep touched protected path")
                if not set(pn["after"]["passed"]).issubset(set(n["after"]["passed"])):
                    fail("Pareto regression")
                ok_e = (n["after"]["energy"] < pn["after"]["energy"] and n["confirmation"] == "none") or (
                    pn["after"]["energy"] == 0 and n["after"]["energy"] == 0 and n["confirmation"] == "zero_to_zero"
                )
                if not ok_e:
                    fail("energy/confirmation law violated")
            elif n["kind"] == "law":
                if n["confirmation"] != "law_amend":
                    fail("LawStep missing law_amend confirmation")
                for d in n["delta"]:
                    k = d["path"]
                    if not (k == "lenrek.toml" or is_protected(law_prev, k) or is_protected(law_next, k) or is_ignored(law_prev, k) or is_ignored(law_next, k)):
                        fail(f"LawStep touched unprotected `{k}`")
            else:
                fail(f"unknown step kind `{n['kind']}`")
        u, prev = u_next, (n, spec, wh_next, lh_next)

    head, head_spec, head_w, head_l = prev  # type: ignore[misc]
    cfg_live_p = ws / "lenrek.toml"
    if cfg_live_p.is_symlink() or not cfg_live_p.is_file():
        fail("live lenrek.toml missing or symlink")
    live_spec = tomllib.loads(cfg_live_p.read_text(encoding="utf-8"))
    live_law = live_spec.get("law", {})
    live_u = scan_live_disk(ws, live_law)
    lw, lp = project(live_u, live_law)
    if live_u != u or hash_map(b"lenrek:world:v1\0", lw) != head_w or hash_map(b"lenrek:law:v1\0", lp) != head_l or live_spec != head_spec:
        fail("live workspace diverged from HEAD")
    print(f"VERIFIED {len(chain)} nodes HEAD={head['node_hash'][:12]} W={head_w[:12]} L={head_l[:12]}")


if __name__ == "__main__":
    verify_workspace(pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve())
