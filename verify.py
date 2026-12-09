#!/usr/bin/env python3
"""Independent zero-dependency proof verifier for lenrek (implements LAW.md Schema v1).

Requires Python 3.11+ stdlib on POSIX systems with dir_fd (O_NOFOLLOW/O_DIRECTORY)
traversal (avoiding PATH_MAX and path-based TOCTOU); degrades safely without advisory
LOCK_SH when fcntl is unavailable.
"""

try:
    import fcntl
except ImportError:
    fcntl = None  # type: ignore[assignment]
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
LAW_KEYS = {
    "timeout_secs", "collapse", "protect", "ignore_names", "ignore_prefixes",
    "ignore_suffixes", "read_allow", "rw_allow", "env_allow",
}
NODE_REQ_KEYS = {
    "version", "kind", "parent", "w1", "w2", "l1", "l2", "before", "after",
    "confirmation", "delta", "node_hash",
}
BUF_SIZE = 65536
MAX_HEAD_BYTES = 256
MAX_CONFIG_BYTES = 1024 * 1024
MAX_METADATA_JSON_BYTES = 16 * 1024 * 1024
MAX_TOML_INT = (1 << 63) - 1
RUST_WS = (
    "\t\n\x0b\x0c\r \x85\xa0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006"
    "\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000"
)
RUST_BLANK = RUST_WS + "\x1c\x1d\x1e\x1f"
O_CLOEXEC = getattr(os, "O_CLOEXEC", 0)
O_DIRECTORY = getattr(os, "O_DIRECTORY", 0)
O_NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
O_NONBLOCK = getattr(os, "O_NONBLOCK", 0)


def fail(msg: str) -> None:
    print(f"TAMPERED: {msg}", file=sys.stderr)
    sys.exit(1)


def h256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_hex64(s: object) -> bool:
    return isinstance(s, str) and len(s) == 64 and all(c in "0123456789abcdef" for c in s)


def raw32(s: object) -> bytes:
    if not is_hex64(s):
        fail(f"invalid sha256 `{s}`")
    return bytes.fromhex(s)  # type: ignore[arg-type]


def norm_rel(raw: object) -> str:
    if not isinstance(raw, str) or not raw or raw.startswith("/") or raw.endswith("/") or "\0" in raw or "\n" in raw or "\\" in raw:
        fail(f"invalid path `{raw}`")
    if any(seg in ("", ".", "..") for seg in raw.split("/")):  # type: ignore[union-attr]
        fail(f"invalid path segment `{raw}`")
    return raw  # type: ignore[return-value]


def enc_str(s: str) -> bytes:
    b = s.encode("utf-8", "strict")
    return struct.pack(">Q", len(b)) + b


def enc_opt_e(e: dict | None) -> bytes:
    if e is None:
        return b"\x00"
    if not isinstance(e, dict):
        fail(f"invalid entry `{e}`")
    t = e.get("type")
    if t == "file" and set(e.keys()) == {"type", "sha256", "exec"}:
        if type(e.get("exec")) is not bool:
            fail(f"non-bool exec flag `{e.get('exec')}`")
        return b"\x01" + raw32(e.get("sha256")) + (b"\x01" if e["exec"] else b"\x00")
    if t == "symlink" and set(e.keys()) == {"type", "target"}:
        tgt = e.get("target")
        if not isinstance(tgt, str) or "\0" in tgt:
            fail(f"invalid symlink target `{tgt}`")
        return b"\x02" + enc_str(tgt)
    fail(f"unknown entry `{e}`")
    return b""


def hash_blob(data: bytes) -> str:
    return h256(b"lenrek:blob:v1\0" + data)


def hash_blob_fd(fd: int) -> str:
    h = hashlib.sha256(b"lenrek:blob:v1\0")
    while chunk := os.read(fd, BUF_SIZE):
        h.update(chunk)
    return h.hexdigest()


def hash_map(domain: bytes, m: dict[str, dict]) -> str:
    items = sorted(m.items(), key=lambda kv: kv[0].encode("utf-8"))
    return h256(domain + struct.pack(">Q", len(items)) + b"".join(enc_str(norm_rel(k)) + enc_opt_e(v) for k, v in items))


def hash_delta(delta: list[dict]) -> str:
    if not isinstance(delta, list):
        fail("delta must be list")
    prev = ""
    parts = [b"lenrek:delta:v1\0", struct.pack(">Q", len(delta))]
    for d in delta:
        if not isinstance(d, dict) or set(d.keys()) != {"path", "old", "new"}:
            fail(f"invalid delta entry fields `{d}`")
        p = norm_rel(d.get("path"))
        if d.get("old") == d.get("new") or (prev and prev >= p):
            fail(f"invalid delta entry `{p}`")
        prev = p
        parts.append(enc_str(p) + enc_opt_e(d.get("old")) + enc_opt_e(d.get("new")))
    return h256(b"".join(parts))


def enc_metrics(m: dict) -> bytes:
    if not isinstance(m, dict) or set(m.keys()) != {"energy", "passed"}:
        fail("invalid metrics fields")
    passed = m["passed"]
    if not isinstance(passed, list) or any(not isinstance(x, str) for x in passed) or passed != sorted(set(passed)):
        fail("unsorted/duplicate passed invariants")
    if type(m.get("energy")) is not int or m["energy"] < 0 or m["energy"] >= 2**64:
        fail("invalid energy")
    return struct.pack(">QQ", m["energy"], len(passed)) + b"".join(enc_str(x) for x in passed)


def node_canonical_hash(n: dict) -> str:
    if not isinstance(n, dict) or not NODE_REQ_KEYS.issubset(n.keys()) or not set(n.keys()).issubset(NODE_REQ_KEYS | {"message"}):
        fail("invalid ProofNode keys")
    if type(n.get("version")) is not int or n["version"] != 1:
        fail("invalid node version")
    if n.get("kind") not in KIND_CODES or n.get("confirmation") not in CONFIRM_CODES:
        fail("invalid node kind or confirmation")
    msg = n.get("message")
    if msg is not None and not isinstance(msg, str):
        fail("invalid node message")
    parts = [
        b"lenrek:node:v1\0",
        struct.pack(">IB", n["version"], KIND_CODES[n["kind"]]),
        b"\x00" if n["parent"] is None else b"\x01" + raw32(n["parent"]),
        b"\x00" if msg is None else b"\x01" + enc_str(msg),
        raw32(n["w1"]) + raw32(n["w2"]) + raw32(n["l1"]) + raw32(n["l2"]),
        b"\x00" if n["before"] is None else b"\x01" + enc_metrics(n["before"]),
        enc_metrics(n["after"]),
        bytes([CONFIRM_CODES[n["confirmation"]]]),
        raw32(hash_delta(n["delta"])),
    ]
    return h256(b"".join(parts))


def validate_law(spec: object) -> dict:
    if not isinstance(spec, dict) or not set(spec.keys()).issubset({"law", "invariant"}):
        fail("invalid top-level lenrek.toml keys")
    raw_law = spec.get("law", {})
    if not isinstance(raw_law, dict) or not set(raw_law.keys()).issubset(LAW_KEYS):
        fail("unknown fields in [law]")
    collapse = raw_law.get("collapse", "ask")
    if collapse not in ("ask", "auto", "never"):
        fail("invalid [law].collapse")
    ts = raw_law.get("timeout_secs", 120)
    if type(ts) is not int or ts < 0 or ts > MAX_TOML_INT:
        fail("invalid [law].timeout_secs")
    canon_law: dict[str, object] = {"timeout_secs": ts, "collapse": collapse}
    for k in LAW_KEYS - {"timeout_secs", "collapse"}:
        vals = raw_law.get(k, [])
        if not isinstance(vals, list):
            fail(f"invalid [law].{k}")
        if k in ("protect", "ignore_prefixes"):
            out = set()
            for x in vals:
                p = norm_rel(x)
                if matches_prefix(p, ".lenrek") or p == "lenrek.toml":
                    fail(f"{k} cannot contain `{p}`")
                out.add(p)
            canon_law[k] = sorted(out)
        elif k == "ignore_names":
            for n in vals:
                if not isinstance(n, str) or not n or "/" in n or "\0" in n or n in (".", "..", "lenrek.toml"):
                    fail(f"invalid ignore_names `{n}`")
            canon_law[k] = sorted(set(vals))
        elif k == "ignore_suffixes":
            for s in vals:
                if not isinstance(s, str) or not s or "/" in s or "\0" in s:
                    fail(f"invalid ignore_suffixes `{s}`")
            canon_law[k] = sorted(set(vals))
        elif k in ("read_allow", "rw_allow"):
            for p in vals:
                if not isinstance(p, str) or not p.strip(RUST_BLANK) or "\0" in p:
                    fail(f"invalid {k} `{p}`")
            canon_law[k] = list(vals)
        elif k == "env_allow":
            for e in vals:
                if not isinstance(e, str) or not e.strip(RUST_BLANK) or "=" in e or "\0" in e:
                    fail(f"invalid env_allow `{e}`")
            canon_law[k] = sorted(set(vals))
    invs = spec.get("invariant", [])
    if not isinstance(invs, list) or not invs:
        fail("at least one [[invariant]] is required")
    seen, total_w = set(), 0
    for inv in invs:
        if not isinstance(inv, dict) or set(inv.keys()) != {"name", "cmd", "weight"}:
            fail("invalid [[invariant]] fields")
        name, cmd, w = inv["name"], inv["cmd"], inv["weight"]
        if not isinstance(name, str) or not name.strip(RUST_BLANK) or "\0" in name or name in seen:
            fail(f"invalid or duplicate invariant `{name}`")
        seen.add(name)
        if not isinstance(cmd, list) or not cmd or any(not isinstance(c, str) or "\0" in c for c in cmd) or not cmd[0].strip(RUST_BLANK):
            fail(f"invalid cmd for `{name}`")
        if type(w) is not int or w <= 0:
            fail(f"invalid weight for `{name}`")
        total_w += w
        if total_w > MAX_TOML_INT:
            fail("invariant weight overflow")
    return {"law": canon_law, "invariant": invs}


def matches_prefix(path: str, prefix: str) -> bool:
    return path == prefix or path.startswith(prefix + "/")


def is_ignored(law: dict, path: str) -> bool:
    if path == "lenrek.toml":
        return False
    segs = path.split("/")
    if segs[0] == ".lenrek" or any(s in law.get("ignore_names", []) for s in segs):
        return True
    if any(matches_prefix(path, q) for q in law.get("ignore_prefixes", [])):
        return True
    return any(s.endswith(x) for s in segs for x in law.get("ignore_suffixes", []))


def is_protected(law: dict, path: str) -> bool:
    return path == "lenrek.toml" or any(matches_prefix(path, q) for q in law.get("protect", []))


def project(u: dict[str, dict], law: dict) -> tuple[dict[str, dict], dict[str, dict]]:
    w, p = {}, {}
    for k, v in u.items():
        (p if is_protected(law, k) else w)[k] = v
    return w, p


def apply_delta_in_place(u: dict[str, dict], delta: list[dict]) -> None:
    for d in delta:
        k, old, new = d["path"], d.get("old"), d.get("new")
        if u.get(k) != old:
            fail(f"pre-image mismatch `{k}`")
        if new is None:
            u.pop(k, None)
        else:
            u[k] = new
        if u.get(k) != new:
            fail(f"post-image unitarity mismatch `{k}`")


def verify_energy(spec: dict, m: dict) -> None:
    invs = {i["name"]: i["weight"] for i in spec["invariant"]}
    passed = set(m["passed"])
    if not passed.issubset(invs.keys()):
        fail("unknown passed invariant")
    expected = sum(w for name, w in invs.items() if name not in passed)
    if expected != m["energy"]:
        fail(f"energy mismatch: expected {expected}, got {m['energy']}")


def open_dir_segments(root_fd: int, segs: list[str], root_dev: int) -> int:
    dir_flags = os.O_RDONLY | O_DIRECTORY | O_CLOEXEC
    if not segs:
        fd = os.open(".", dir_flags, dir_fd=root_fd)
        try:
            if os.fstat(fd).st_dev != root_dev:
                fail("cross-device root directory")
            return fd
        except BaseException:
            os.close(fd)
            raise
    step_flags = dir_flags | O_NOFOLLOW
    cur: int | None = None
    try:
        for seg in segs:
            if seg in ("", ".", "..") or "/" in seg or "\0" in seg:
                fail(f"invalid path segment `{seg}`")
            nxt = os.open(seg, step_flags, dir_fd=root_fd if cur is None else cur)
            if cur is not None:
                os.close(cur)
            cur = nxt
            if os.fstat(cur).st_dev != root_dev:
                fail(f"cross-device dir `{'/'.join(segs)}`")
        assert cur is not None
        return cur
    except BaseException:
        if cur is not None:
            os.close(cur)
        raise


def scan_live_disk(ws: pathlib.Path, law: dict, expected_root_dev: int | None = None) -> dict[str, dict]:
    root_fd = os.open(ws, os.O_RDONLY | O_DIRECTORY | O_CLOEXEC)
    try:
        root_dev = os.fstat(root_fd).st_dev
        if expected_root_dev is not None and root_dev != expected_root_dev:
            fail("cross-device workspace root")
        out: dict[str, dict] = {}
        stack: list[list[str]] = [[]]
        while stack:
            segs = stack.pop()
            prefix = "/".join(segs)
            subdirs: list[list[str]] = []
            cur_fd = open_dir_segments(root_fd, segs, root_dev)
            try:
                for name in os.listdir(cur_fd):
                    try:
                        name.encode("utf-8", "strict")
                    except UnicodeEncodeError:
                        fail(f"non-UTF-8 filename in `{prefix or '.'}`")
                    rel = name if not prefix else f"{prefix}/{name}"
                    if is_ignored(law, rel):
                        continue
                    norm_rel(rel)
                    st = os.lstat(name, dir_fd=cur_fd)
                    if stat.S_ISLNK(st.st_mode):
                        if rel == "lenrek.toml":
                            fail("live lenrek.toml cannot be symlink")
                        tgt = os.readlink(name, dir_fd=cur_fd)
                        try:
                            tgt.encode("utf-8", "strict")
                        except UnicodeEncodeError:
                            fail(f"non-UTF-8 symlink target `{rel}`")
                        out[rel] = {"type": "symlink", "target": tgt}
                    elif stat.S_ISDIR(st.st_mode):
                        if st.st_dev != root_dev:
                            fail(f"cross-device dir `{rel}`")
                        subdirs.append(segs + [name])
                    elif stat.S_ISREG(st.st_mode):
                        if st.st_dev != root_dev:
                            fail(f"cross-device file `{rel}`")
                        ffd = os.open(
                            name,
                            os.O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC,
                            dir_fd=cur_fd,
                        )
                        try:
                            fst = os.fstat(ffd)
                            if not stat.S_ISREG(fst.st_mode) or fst.st_dev != root_dev:
                                fail(f"file changed during scan `{rel}`")
                            out[rel] = {
                                "type": "file",
                                "sha256": hash_blob_fd(ffd),
                                "exec": bool(fst.st_mode & 0o111),
                            }
                        finally:
                            os.close(ffd)
            finally:
                os.close(cur_fd)
            stack.extend(reversed(subdirs))
        return out
    finally:
        os.close(root_fd)


def no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            fail(f"duplicate json key `{k}`")
        out[k] = v
    return out


def parse_uint_only(s: str) -> int:
    if s.startswith("-"):
        fail(f"signed integer `{s}`")
    return int(s)


def load_json_strict(text: str) -> object:
    return json.loads(
        text,
        object_pairs_hook=no_dup_pairs,
        parse_constant=lambda c: fail(f"invalid json constant `{c}`"),
        parse_int=parse_uint_only,
    )


def validate_toml_1_0_syntax(text: str) -> None:
    """Reject TOML 1.1 syntax accepted by Python 3.15+ tomllib (LAW.md requires TOML 1.0.0)."""
    n = len(text)
    i = 0
    stack: list[list[object]] = []
    while i < n:
        ch = text[i]
        if ch == '"':
            if stack and stack[-1][0] == "{":
                stack[-1][1] = False
            if text.startswith('"""', i):
                i += 3
                while i < n:
                    if text[i] == "\\":
                        if i + 1 < n and text[i + 1] in ("e", "x"):
                            fail(f"TOML 1.1 escape \\{text[i + 1]} forbidden in TOML 1.0")
                        i += 2
                        continue
                    if text.startswith('"""', i):
                        q = 3
                        while i + q < n and text[i + q] == '"' and q < 5:
                            q += 1
                        i += q
                        break
                    i += 1
            else:
                i += 1
                while i < n:
                    c = text[i]
                    if c == "\\":
                        if i + 1 < n and text[i + 1] in ("e", "x"):
                            fail(f"TOML 1.1 escape \\{text[i + 1]} forbidden in TOML 1.0")
                        i += 2
                        continue
                    if c == '"':
                        i += 1
                        break
                    if c in ("\n", "\r"):
                        break
                    i += 1
        elif ch == "'":
            if stack and stack[-1][0] == "{":
                stack[-1][1] = False
            if text.startswith("'''", i):
                i += 3
                while i < n:
                    if text.startswith("'''", i):
                        q = 3
                        while i + q < n and text[i + q] == "'" and q < 5:
                            q += 1
                        i += q
                        break
                    i += 1
            else:
                i += 1
                while i < n:
                    c = text[i]
                    if c == "'":
                        i += 1
                        break
                    if c in ("\n", "\r"):
                        break
                    i += 1
        elif ch == "#":
            if stack and stack[-1][0] == "{":
                fail("TOML 1.1 comment inside inline table forbidden in TOML 1.0")
            while i < n and text[i] != "\n":
                i += 1
        elif ch in ("\n", "\r"):
            if stack and stack[-1][0] == "{":
                fail("TOML 1.1 multiline inline table forbidden in TOML 1.0")
            i += 1
        elif ch in (" ", "\t"):
            i += 1
        elif ch == "{":
            if stack and stack[-1][0] == "{":
                stack[-1][1] = False
            stack.append(["{", False])
            i += 1
        elif ch == "}":
            if stack and stack[-1][0] == "{":
                if stack[-1][1]:
                    fail("TOML 1.1 trailing comma in inline table forbidden in TOML 1.0")
                stack.pop()
            i += 1
        elif ch == "[":
            if stack and stack[-1][0] == "{":
                stack[-1][1] = False
            stack.append(["[", False])
            i += 1
        elif ch == "]":
            if stack and stack[-1][0] == "[":
                stack.pop()
            i += 1
        elif ch == ",":
            if stack and stack[-1][0] == "{":
                stack[-1][1] = True
            i += 1
        else:
            if stack and stack[-1][0] == "{":
                stack[-1][1] = False
            i += 1


def load_toml_strict(raw: bytes) -> object:
    text = raw.decode("utf-8", "strict")
    if text.startswith("\ufeff"):
        fail("UTF-8 BOM disallowed in lenrek.toml")
    if "\r" in text.replace("\r\n", ""):
        fail("bare CR in lenrek.toml")
    validate_toml_1_0_syntax(text)
    return tomllib.loads(text)


def read_bytes_limited(path: pathlib.Path, root_dev: int, max_bytes: int, label: str) -> bytes:
    flags = os.O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK
    try:
        fd = os.open(path, flags)
    except FileNotFoundError:
        fail(f"missing {label}")
    except OSError as exc:
        fail(f"invalid or symlinked {label}: {exc}")
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            fail(f"not regular file {label}")
        if st.st_dev != root_dev:
            fail(f"cross-device {label}")
        if st.st_size < 0 or st.st_size > max_bytes:
            fail(f"{label} exceeds {max_bytes}-byte limit")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, min(BUF_SIZE, max_bytes - total + 1))
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                fail(f"{label} exceeds {max_bytes}-byte limit")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def check_store_dir(path: pathlib.Path, root_dev: int, label: str) -> None:
    flags = os.O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC
    try:
        fd = os.open(path, flags)
    except FileNotFoundError:
        fail(f"missing {label}")
    except OSError as exc:
        fail(f"invalid or symlinked {label}: {exc}")
    try:
        st = os.fstat(fd)
        if not stat.S_ISDIR(st.st_mode):
            fail(f"invalid or symlinked {label}")
        if st.st_dev != root_dev:
            fail(f"cross-device {label}")
    finally:
        os.close(fd)


def acquire_shared_lock_existing(store: pathlib.Path, root_dev: int) -> int | None:
    lock_p = store / "LOCK"
    flags = os.O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK
    try:
        fd = os.open(lock_p, flags)
    except FileNotFoundError:
        return None
    except OSError as exc:
        fail(f"invalid .lenrek/LOCK: {exc}")
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            fail("non-regular .lenrek/LOCK")
        if st.st_dev != root_dev:
            fail("cross-device .lenrek/LOCK")
        if fcntl is not None:
            fcntl.flock(fd, fcntl.LOCK_SH)
        return fd
    except BaseException:
        os.close(fd)
        raise


def verify_workspace(ws: pathlib.Path) -> None:
    try:
        ws_fd = os.open(ws, os.O_RDONLY | O_DIRECTORY | O_CLOEXEC)
    except OSError as exc:
        fail(f"invalid workspace: {exc}")
    try:
        root_dev = os.fstat(ws_fd).st_dev
    finally:
        os.close(ws_fd)
    store = ws / ".lenrek"
    check_store_dir(store, root_dev, ".lenrek/")
    lock_fd = acquire_shared_lock_existing(store, root_dev)
    try:
        _verify_workspace_locked(ws, store, root_dev)
    finally:
        if lock_fd is not None:
            os.close(lock_fd)


def _verify_workspace_locked(ws: pathlib.Path, store: pathlib.Path, root_dev: int) -> None:
    if os.path.lexists(store / "WAL"):
        fail("unresolved .lenrek/WAL")
    head_raw = read_bytes_limited(store / "HEAD", root_dev, MAX_HEAD_BYTES, ".lenrek/HEAD")
    cur: str | None = head_raw.decode("utf-8", "strict").strip(RUST_WS)
    if not is_hex64(cur):
        fail("corrupt HEAD")

    nodes_dir = store / "nodes"
    check_store_dir(nodes_dir, root_dev, ".lenrek/nodes/")
    objs_dir = store / "objects"
    check_store_dir(objs_dir, root_dev, ".lenrek/objects/")

    chain, seen = [], set()
    while cur is not None:
        if cur in seen:
            fail("cycle in chain")
        seen.add(cur)
        np = nodes_dir / f"{cur}.json"
        node_raw = read_bytes_limited(np, root_dev, MAX_METADATA_JSON_BYTES, f"node {cur[:12]}")
        n = load_json_strict(node_raw.decode("utf-8", "strict"))
        if type(n.get("node_hash")) is not str or n.get("node_hash") != cur or node_canonical_hash(n) != cur:
            fail(f"node hash mismatch {cur[:12]}")
        chain.append(n)
        cur = n.get("parent")
    chain.reverse()

    verified_blobs: set[str] = set()

    def check_blob(sha: str) -> pathlib.Path:
        bp = objs_dir / raw32(sha).hex()
        flags = os.O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC
        try:
            fd = os.open(bp, flags)
        except FileNotFoundError:
            fail(f"missing blob {sha[:12]}")
        except OSError as exc:
            fail(f"invalid or symlinked blob {sha[:12]}: {exc}")
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                fail(f"non-regular blob {sha[:12]}")
            if st.st_dev != root_dev:
                fail(f"cross-device blob {sha[:12]}")
            if sha not in verified_blobs:
                if hash_blob_fd(fd) != sha:
                    fail(f"corrupt blob {sha[:12]}")
                verified_blobs.add(sha)
        finally:
            os.close(fd)
        return bp

    u: dict[str, dict] = {}
    prev: tuple[dict, dict, str, str] | None = None
    empty_w = hash_map(b"lenrek:world:v1\0", {})
    empty_l = hash_map(b"lenrek:law:v1\0", {})

    for i, n in enumerate(chain):
        for d in n["delta"]:
            for st in (d.get("old"), d.get("new")):
                if st and st.get("type") == "file":
                    check_blob(st["sha256"])
        apply_delta_in_place(u, n["delta"])
        cfg_e = u.get("lenrek.toml")
        if not cfg_e or cfg_e.get("type") != "file":
            fail("missing regular lenrek.toml")
        cfg_bp = check_blob(cfg_e["sha256"])
        cfg_raw = read_bytes_limited(cfg_bp, root_dev, MAX_CONFIG_BYTES, f"config blob {cfg_e['sha256'][:12]}")
        if hash_blob(cfg_raw) != cfg_e["sha256"]:
            fail(f"corrupt config blob {cfg_e['sha256'][:12]}")
        spec = validate_law(load_toml_strict(cfg_raw))
        law_next = spec.get("law", {})
        for k in u:
            if is_ignored(law_next, k):
                fail(f"ignored path `{k}` in historical state")
        verify_energy(spec, n["after"])
        w_next, p_next = project(u, law_next)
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
                if any(is_ignored(law_prev, d["path"]) for d in n["delta"]):
                    fail("WorldStep touched ignored path")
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
                    ok = (
                        k == "lenrek.toml"
                        or (is_protected(law_prev, k) and is_protected(law_next, k))
                        or (is_ignored(law_prev, k) and d.get("old") is None)
                        or (is_ignored(law_next, k) and d.get("new") is None)
                    )
                    if not ok:
                        fail(f"LawStep cannot modify or reclassify-and-edit `{k}`")
            else:
                fail(f"unknown step kind `{n['kind']}`")
        prev = (n, spec, wh_next, lh_next)

    head, head_spec, head_w, head_l = prev  # type: ignore[misc]
    cfg_live_raw = read_bytes_limited(ws / "lenrek.toml", root_dev, MAX_CONFIG_BYTES, "live lenrek.toml")
    live_spec = validate_law(load_toml_strict(cfg_live_raw))
    live_law = live_spec.get("law", {})
    live_u = scan_live_disk(ws, live_law, expected_root_dev=root_dev)
    lw, lp = project(live_u, live_law)
    if live_u != u or hash_map(b"lenrek:world:v1\0", lw) != head_w or hash_map(b"lenrek:law:v1\0", lp) != head_l or live_spec != head_spec:
        fail("live workspace diverged from HEAD")
    print(f"VERIFIED {len(chain)} nodes HEAD={head['node_hash'][:12]} W={head_w[:12]} L={head_l[:12]}")


if __name__ == "__main__":
    try:
        verify_workspace(pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve())
    except SystemExit:
        raise
    except Exception as exc:
        fail(f"{type(exc).__name__}: {exc}")
