#!/usr/bin/env python3
"""Independent zero-dependency proof verifier for lenrek (implements LAW.md directly)."""

import hashlib
import json
import os
import pathlib
import stat
import struct
import sys
import tomllib


def fail(msg: str) -> None:
    print(f"TAMPERED: {msg}", file=sys.stderr)
    sys.exit(1)


def h256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_hex64(s: object) -> bool:
    return isinstance(s, str) and len(s) == 64 and all(c in "0123456789abcdef" for c in s)


def norm_rel(raw: str) -> str:
    t = raw.rstrip("/")
    if not t or t.startswith("/") or "\0" in t or "\\" in t:
        fail(f"invalid path `{raw}`")
    parts = t.split("/")
    if any(not p or p in (".", "..") for p in parts):
        fail(f"invalid path segment `{raw}`")
    return "/".join(parts)


def u32(v: int) -> bytes:
    return struct.pack("<I", v)


def u64(v: int) -> bytes:
    return struct.pack("<Q", v)


def u128(v: int) -> bytes:
    return struct.pack("<Q", v & 0xFFFFFFFFFFFFFFFF) + struct.pack("<Q", v >> 64)


def len_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return u64(len(b)) + b


def opt_str(s: str | None) -> bytes:
    return b"\x00" if s is None else b"\x01" + len_str(s)


def opt_state(st: dict | None) -> bytes:
    if st is None:
        return b"\x00"
    if st.get("kind") == "file":
        return b"\x01" + u32(st["mode"] & 0o777) + len_str(st["sha256"])
    if st.get("kind") == "symlink":
        return b"\x02" + len_str(st["target"])
    fail(f"unknown entry kind `{st}`")
    return b""


def canonical_line(path: str, st: dict) -> bytes:
    if st["kind"] == "file":
        return f"F\0{path}\0{st['mode'] & 0o777:04o}\0{st['sha256']}\n".encode("utf-8")
    tb = st["target"].encode("utf-8")
    return b"L\0" + path.encode("utf-8") + b"\0" + u64(len(tb)) + tb + b"\n"


def encode_manifest(m: dict[str, dict]) -> bytes:
    buf = [b"LENREK-W1\0"]
    for p in sorted(m.keys()):
        buf.append(canonical_line(p, m[p]))
    return b"".join(buf)


def decode_manifest(raw: bytes) -> dict[str, dict]:
    if not raw.startswith(b"LENREK-W1\0"):
        fail("invalid tree manifest header")
    pos, out = len(b"LENREK-W1\0"), {}
    while pos < len(raw):
        kind = chr(raw[pos])
        if raw[pos + 1 : pos + 2] != b"\0":
            fail("malformed tree record")
        pos += 2
        n1 = raw.index(0, pos)
        path = norm_rel(raw[pos:n1].decode("utf-8"))
        pos = n1 + 1
        if kind == "F":
            n2 = raw.index(0, pos)
            mode = int(raw[pos:n2].decode("utf-8"), 8) & 0o777
            pos = n2 + 1
            nl = raw.index(b"\n", pos)
            sha = raw[pos:nl].decode("utf-8")
            if not is_hex64(sha):
                fail(f"invalid sha256 `{sha}` in tree")
            pos = nl + 1
            out[path] = {"kind": "file", "mode": mode, "sha256": sha}
        elif kind == "L":
            tlen = struct.unpack("<Q", raw[pos : pos + 8])[0]
            pos += 8
            target = raw[pos : pos + tlen].decode("utf-8")
            pos += tlen
            if raw[pos : pos + 1] != b"\n":
                fail("malformed symlink record")
            pos += 1
            out[path] = {"kind": "symlink", "target": target}
        else:
            fail(f"unknown manifest kind `{kind}`")
    return out


def path_matches(path: str, prefix: str) -> bool:
    return path == prefix or path.startswith(prefix + "/")


def law_hash(m: dict[str, dict], protect: list[str]) -> str:
    prefixes = sorted({norm_rel(p) for p in protect})
    buf = [b"LENREK-L1\0", b"TOML\0"]
    for p in sorted(m):
        if p.lower() == "lenrek.toml":
            buf.append(canonical_line(p, m[p]))
    buf.append(b"IGN\0")
    for p in sorted(m):
        if p.rsplit("/", 1)[-1].lower() == ".gitignore":
            buf.append(canonical_line(p, m[p]))
    buf.append(b"PROT\0" + u64(len(prefixes)))
    for p in prefixes:
        pb = p.encode("utf-8")
        buf.append(u64(len(pb)) + pb)
    buf.append(b"\0")
    for path in sorted(m):
        if any(path_matches(path, pref) for pref in prefixes):
            buf.append(canonical_line(path, m[path]))
    return h256(b"".join(buf))


def node_canonical_id(node: dict) -> str:
    buf = [
        b"LENREK-N1\0",
        u32(node["schema_version"]),
        opt_str(node.get("parent")),
        opt_str(node.get("message")),
        len_str(node["world_before"]),
        len_str(node["world_after"]),
        len_str(node["law_before"]),
        len_str(node["law_after"]),
        u64(node["energy_before"]),
        u64(node["energy_after"]),
    ]
    for lst in (node["failing_before"], node["failing_after"]):
        buf.append(u64(len(lst)))
        for k, v in lst:
            buf.append(len_str(k) + len_str(v))
    buf.append(u64(len(node["delta"])))
    for d in node["delta"]:
        buf.append(len_str(d["path"]) + opt_state(d.get("before")) + opt_state(d.get("after")))
    buf.append(u128(node["timestamp_ms"]))
    return h256(b"".join(buf))


def load_blob(store: pathlib.Path, sha: str) -> bytes:
    if not is_hex64(sha):
        fail(f"invalid blob hash `{sha}`")
    p = store / "objects/blobs" / sha
    if p.is_symlink() or not p.is_file():
        fail(f"missing blob {sha[:12]}")
    data = p.read_bytes()
    if h256(data) != sha:
        fail(f"blob digest mismatch {sha[:12]}")
    return data


def verify_live_disk(ws: pathlib.Path, manifest: dict[str, dict]) -> None:
    for rel, st in manifest.items():
        fp = ws / rel
        try:
            lstat = os.lstat(fp)
        except OSError:
            fail(f"missing live file `{rel}` expected by HEAD")
        if st["kind"] == "symlink":
            if not stat.S_ISLNK(lstat.st_mode) or os.readlink(fp) != st["target"]:
                fail(f"live symlink mismatch `{rel}`")
        else:
            if not stat.S_ISREG(lstat.st_mode):
                fail(f"live entry `{rel}` is not a regular file")
            if (lstat.st_mode & 0o777) != st["mode"]:
                fail(f"live permissions mismatch `{rel}`")
            if h256(fp.read_bytes()) != st["sha256"]:
                fail(f"live content mismatch `{rel}`")


def verify_workspace(ws: pathlib.Path) -> None:
    store = ws / ".lenrek"
    if (store / "JOURNAL").exists():
        fail("unresolved JOURNAL present")
    head_file = store / "HEAD"
    if head_file.is_symlink() or not head_file.is_file():
        fail("missing .lenrek/HEAD")
    head_id = head_file.read_text(encoding="utf-8").strip()
    if not is_hex64(head_id):
        fail("corrupt HEAD")

    cur_id: str | None = head_id
    m_cur: dict[str, dict] | None = None
    head_law = ""
    head_world = ""
    seen: set[str] = set()

    while cur_id is not None:
        if cur_id in seen:
            fail("cycle in proof chain")
        seen.add(cur_id)
        np = store / "objects/nodes" / f"{cur_id}.json"
        if np.is_symlink() or not np.is_file():
            fail(f"missing node {cur_id[:12]}")
        node = json.loads(np.read_text(encoding="utf-8"))
        if node.get("id") != cur_id or node_canonical_id(node) != cur_id:
            fail(f"node id verification failed for {cur_id[:12]}")
        if not node["delta"]:
            fail("empty delta")

        tree_p = store / "objects/trees" / node["world_after"]
        if tree_p.is_symlink() or not tree_p.is_file():
            fail(f"missing tree {node['world_after'][:12]}")
        tree_raw = tree_p.read_bytes()
        if h256(tree_raw) != node["world_after"]:
            fail(f"tree hash mismatch {node['world_after'][:12]}")
        decoded = decode_manifest(tree_raw)
        if m_cur is None:
            m_cur = decoded
            verify_live_disk(ws, m_cur)
            head_world = node["world_after"]
            head_law = node["law_after"]
        elif m_cur != decoded:
            fail(f"chain manifest continuity mismatch at {cur_id[:12]}")

        prev_path = ""
        m_before = dict(m_cur)
        for d in node["delta"]:
            p = norm_rel(d["path"])
            if prev_path >= p or d.get("before") == d.get("after"):
                fail(f"invalid delta entry `{p}`")
            prev_path = p
            for st in (d.get("before"), d.get("after")):
                if st and st.get("kind") == "file":
                    load_blob(store, st["sha256"])
            if m_before.get(p) != d.get("after"):
                fail(f"post-image mismatch `{p}`")
            if d.get("before") is None:
                m_before.pop(p, None)
            else:
                m_before[p] = d["before"]

        if h256(encode_manifest(m_before)) != node["world_before"]:
            fail("world_before mismatch after inverse delta")

        def load_cfg(m: dict[str, dict]) -> dict | None:
            e = m.get("lenrek.toml")
            if not e:
                return None
            if e.get("kind") != "file":
                fail("lenrek.toml must be a regular file")
            return tomllib.loads(load_blob(store, e["sha256"]).decode("utf-8"))

        cfg_a = load_cfg(m_cur)
        cfg_b = load_cfg(m_before)
        if cfg_a is None:
            fail("missing lenrek.toml in post-state")
        prot_a = cfg_a.get("law", {}).get("protect", [])
        prot_b = cfg_b.get("law", {}).get("protect", []) if cfg_b else []
        if law_hash(m_cur, prot_a) != node["law_after"] or law_hash(m_before, prot_b) != node["law_before"]:
            fail(f"law_hash mismatch at {cur_id[:12]}")

        amended = node["law_before"] != node["law_after"] or any(
            d["path"].lower() == "lenrek.toml"
            or d["path"].rsplit("/", 1)[-1].lower() == ".gitignore"
            or any(path_matches(d["path"], norm_rel(pr)) for pr in prot_a + prot_b)
            for d in node["delta"]
        )
        if not amended:
            inv_b = [(i["name"], i["run"]) for i in (cfg_b or {}).get("invariant", [])]
            fb = {tuple(x) for x in node["failing_before"]}
            fa = {tuple(x) for x in node["failing_after"]}
            for inv in inv_b:
                if inv not in fb and inv in fa:
                    fail(f"Pareto regression on `{inv[0]}`")
            eb, ea = node["energy_before"], node["energy_after"]
            if ea > eb or (eb > 0 and ea == eb):
                fail("energy law violated")

        cur_id = node.get("parent")
        m_cur = m_before

    print(f"VERIFIED {len(seen)} nodes HEAD={head_id[:12]} W={head_world[:12]} L={head_law[:12]}")


if __name__ == "__main__":
    ws = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    verify_workspace(ws)
