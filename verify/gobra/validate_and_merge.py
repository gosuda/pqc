#!/usr/bin/env python3
"""Declarative Gobra shard validator, anti-drift mirror checker, and manifest merger."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

SHARD_NAMES = ("core", "stateful", "cascade_exp")
MODULE_PATH = "gosuda.org/pqc"
UNSIGNED_TYPES: set[str] = {
    "byte",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "uint",
    "uintptr",
}
UNSIGNED_TYPE_MAX: dict[str, int] = {
    "byte": 255,
    "uint8": 255,
    "uint16": 65535,
    "uint32": 4294967295,
    "uint64": 18446744073709551615,
}
SIGNED_TYPE_BOUNDS: dict[str, tuple[int, int]] = {
    "int8": (-128, 127),
    "int16": (-32768, 32767),
    "int32": (-2147483648, 2147483647),
    "int64": (-(1 << 63), (1 << 63) - 1),
}
SKIP_CALLER_DIRS = {".git", ".lake", "tools", "test", "verify", "spec", "docs", "scripts", "testdata", "vendor"}
VALID_PRECOND_KINDS = {
    "non_nil",
    "len_eq",
    "len_ge",
    "len_le",
    "len_eq_param",
    "disjoint",
    "scalar_range",
    "scalar_enum",
}

MULTI_RET_PURE_RE = re.compile(
    r"^\s*pure\s+func\s+[^(\n]+\([^)]*\)\s*\([^)]*,[^)]*\)", re.M
)
RESERVED_IDENT_RE = re.compile(
    r"(?:\bvar\s+(?:[A-Za-z0-9_]+\s*,\s*)*(?:acc|in|seq|set|mset|dict|low)\b"
    r"|(?:\(|,\s*)(?:acc|in|seq|set|mset|dict|low)(?:\s*,|\s+(?:\*|\[|\w))"
    r"|\b(?:acc|in|seq|set|mset|dict|low)\s*(?:,\s*[A-Za-z0-9_]+\s*)*:="
    r"|^\s*(?:acc|in|seq|set|mset|dict|low)(?:\s*,|\s+(?:\*|\[|\w)))"
)
LOCAL_CONST_RE = re.compile(r"^[ \t]+const\b", re.M)
FUNC_RE = re.compile(r"^func\s+(?:\([^)]+\)\s+)?([A-Za-z0-9_]+)\(")
FOR_RE = re.compile(r"^\s*for\b")
TRUSTED_RE = re.compile(r"(?:^|\s)(?:trusted|assume|inhale|exhale)(?:\s|$|\()")
VACUOUS_ENSURES_RE = re.compile(
    r"ensures\s+(?:true\b|.*==>\s*true\b)"
)
FORBIDDEN_GO_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("slice-to-array-pointer cast", re.compile(r"\(\*\[\d+\][A-Za-z0-9_]+\)\([^&][^)]*\[")),
    ("builtin min/max", re.compile(r"\b(?:min|max)\(")),
    ("defer statement", re.compile(r"\bdefer\b")),
    ("append builtin", re.compile(r"\bappend\(")),
    ("make builtin", re.compile(r"\bmake\(")),
    ("panic builtin", re.compile(r"\bpanic\(")),
    ("slices.Backward", re.compile(r"slices\.Backward")),
    ("floating-point/complex type", re.compile(r"\b(?:float32|float64|complex64|complex128)\b")),
    ("for range loop", re.compile(r"\bfor\s+range\b|:=\s*range\b")),
    ("package-level var array", re.compile(r"^var\s+[A-Za-z0-9_]+\s*=\s*\[", re.M)),
    ("unary bitwise complement ^", re.compile(r"(?:=|[(,\s])\^[A-Za-z0-9_]")),
)
FORBIDDEN_GO_SUBSTRINGS = ('"runtime"', '"sync"', '"crypto/subtle"', "clear(")


def extract_struct_fields(text: str, name: str) -> list[str]:
    m = re.search(rf"type\s+{re.escape(name)}\s+struct\s*\{{([^}}]*)\}}", text, re.S)
    if not m:
        raise SystemExit(f"struct {name} not found")
    fields: list[str] = []
    for line in m.group(1).splitlines():
        s = line.split("//", 1)[0].strip()
        if not s:
            continue
        names_part = s.split()[0]
        for nm in names_part.split(","):
            nm = nm.strip()
            if nm:
                fields.append(nm)
    return fields


def parse_go_proved_decls(
    go_texts: list[tuple[str, str]],
) -> tuple[
    dict[str, str],
    dict[str, str],
    dict[str, list[str]],
    dict[str, tuple[list[str], str]],
]:
    consts: dict[str, str] = {}
    type_aliases: dict[str, str] = {}
    structs: dict[str, list[str]] = {}
    funcs: dict[str, tuple[list[str], str]] = {}
    for src_rel, txt in go_texts:
        lines = txt.splitlines()
        i = 0
        while i < len(lines):
            raw = lines[i]
            s = raw.strip()
            m_const_one = re.match(r"^const\s+([A-Za-z0-9_]+)\s*=\s*(.+)$", s)
            if m_const_one:
                consts[m_const_one.group(1)] = m_const_one.group(2).strip()
                i += 1
                continue
            if s == "const (":
                i += 1
                while i < len(lines) and lines[i].strip() != ")":
                    cs = lines[i].split("//", 1)[0].strip()
                    if cs:
                        mc = re.match(r"^([A-Za-z0-9_]+)\s*=\s*(.+)$", cs)
                        if mc:
                            consts[mc.group(1)] = mc.group(2).strip()
                    i += 1
                i += 1
                continue
            m_alias = re.match(r"^type\s+([A-Za-z0-9_]+)\s*=\s*(.+)$", s)
            if m_alias:
                type_aliases[m_alias.group(1)] = m_alias.group(2).strip()
                i += 1
                continue
            m_struct = re.match(r"^type\s+([A-Za-z0-9_]+)\s+struct\s*\{$", s)
            if m_struct:
                sname = m_struct.group(1)
                body: list[str] = []
                i += 1
                while i < len(lines) and lines[i].strip() != "}":
                    fs = lines[i].split("//", 1)[0].strip()
                    if fs:
                        body.append(re.sub(r"\s+", " ", fs))
                    i += 1
                structs[sname] = body
                i += 1
                continue
            if raw.startswith("func "):
                sig_parts = [raw.rstrip()]
                j_sig = i
                while not sig_parts[-1].endswith("{") and j_sig + 1 < len(lines):
                    j_sig += 1
                    sig_parts.append(lines[j_sig].strip())
                if not sig_parts[-1].endswith("{"):
                    i += 1
                    continue
                sig = " ".join(sig_parts)[:-1].rstrip()
                k = i - 1
                while k >= 0 and (
                    lines[k].strip() == "" or lines[k].lstrip().startswith("//")
                ):
                    k -= 1
                spec_lines: list[str] = []
                if k >= 0 and lines[k].strip() == "@*/":
                    end_k = k
                    k -= 1
                    while k >= 0 and lines[k].strip() != "/*@":
                        k -= 1
                    if k < 0:
                        raise SystemExit(
                            f"unterminated /*@ contract before {sig!r} in {src_rel}"
                        )
                    spec_lines = [
                        ln.rstrip() for ln in lines[k + 1 : end_k] if ln.strip() != ""
                    ]
                m_fn = re.match(r"^func\s+(?:\([^)]+\)\s+)?([A-Za-z0-9_]+)\(", sig)
                if m_fn:
                    key = m_fn.group(1)
                    if sig.startswith("func ("):
                        m_meth = re.match(
                            r"^func\s+\([^)]+\s+(\*?[A-Za-z0-9_]+)\)\s+([A-Za-z0-9_]+)\(",
                            sig,
                        )
                        if m_meth:
                            key = f"({m_meth.group(1)}).{m_meth.group(2)}"
                    funcs[key] = (spec_lines, sig)
            i += 1
    return consts, type_aliases, structs, funcs


def verify_gobra_mirror(root: Path, mirror_rel: str, source_rels: list[str]) -> None:
    go_texts = [(s, (root / s).read_text(encoding="utf-8")) for s in source_rels]
    src_consts, src_aliases, src_structs, src_funcs = parse_go_proved_decls(go_texts)
    lines = (root / mirror_rel).read_text(encoding="utf-8").splitlines()
    i = 0
    pending_spec: list[str] = []
    seen_any = False
    while i < len(lines):
        raw = lines[i]
        s = raw.strip()
        if s == "" or s.startswith("//") or s.startswith("package "):
            if s == "" and pending_spec:
                raise SystemExit(
                    f"orphan contract block before blank line in {mirror_rel}:{i + 1}"
                )
            i += 1
            continue
        m_const_one = re.match(r"^const\s+([A-Za-z0-9_]+)\s*=\s*(.+)$", s)
        if m_const_one:
            if pending_spec:
                raise SystemExit(
                    f"unexpected contract before const in {mirror_rel}:{i + 1}"
                )
            name, val = m_const_one.group(1), m_const_one.group(2).strip()
            if src_consts.get(name) != val:
                raise SystemExit(
                    f"mirror const drift in {mirror_rel}: const {name} = {val!r} != {src_consts.get(name)!r}"
                )
            seen_any = True
            i += 1
            continue
        if s == "const (":
            if pending_spec:
                raise SystemExit(
                    f"unexpected contract before const block in {mirror_rel}:{i + 1}"
                )
            i += 1
            while i < len(lines) and lines[i].strip() != ")":
                cs = lines[i].split("//", 1)[0].strip()
                if cs:
                    mc = re.match(r"^([A-Za-z0-9_]+)\s*=\s*(.+)$", cs)
                    if not mc:
                        raise SystemExit(
                            f"unparsed const line in {mirror_rel}:{i + 1}: {lines[i]!r}"
                        )
                    name, val = mc.group(1), mc.group(2).strip()
                    if src_consts.get(name) != val:
                        raise SystemExit(
                            f"mirror const drift in {mirror_rel}: {name} = {val!r} != {src_consts.get(name)!r}"
                        )
                    seen_any = True
                i += 1
            if i >= len(lines):
                raise SystemExit(f"unterminated const block in {mirror_rel}")
            i += 1
            continue
        m_alias = re.match(r"^type\s+([A-Za-z0-9_]+)\s*=\s*(.+)$", s)
        if m_alias:
            if pending_spec:
                raise SystemExit(
                    f"unexpected contract before type alias in {mirror_rel}:{i + 1}"
                )
            name, rhs = m_alias.group(1), m_alias.group(2).strip()
            if src_aliases.get(name) != rhs:
                raise SystemExit(
                    f"mirror type alias drift in {mirror_rel}: type {name} = {rhs!r} != {src_aliases.get(name)!r}"
                )
            seen_any = True
            i += 1
            continue
        m_struct = re.match(r"^type\s+([A-Za-z0-9_]+)\s+struct\s*\{$", s)
        if m_struct:
            if pending_spec:
                raise SystemExit(
                    f"unexpected contract before struct in {mirror_rel}:{i + 1}"
                )
            sname = m_struct.group(1)
            body: list[str] = []
            i += 1
            while i < len(lines) and lines[i].strip() != "}":
                fs = lines[i].split("//", 1)[0].strip()
                if fs:
                    body.append(re.sub(r"\s+", " ", fs))
                i += 1
            if i >= len(lines):
                raise SystemExit(f"unterminated struct {sname} in {mirror_rel}")
            if src_structs.get(sname) != body:
                raise SystemExit(
                    f"mirror struct drift in {mirror_rel} for {sname}: {body!r} != {src_structs.get(sname)!r}"
                )
            seen_any = True
            i += 1
            continue
        if s.startswith(("requires", "ensures", "decreases", "preserves", "pure")):
            if s.startswith("pure func "):
                raise SystemExit(
                    f"pure func in mirror {mirror_rel}:{i + 1} must put pure on its own line to match Go /*@ pure @*/"
                )
            pending_spec.append(raw.rstrip())
            i += 1
            continue
        if raw.startswith("func "):
            sig = raw.rstrip()
            if not pending_spec:
                raise SystemExit(
                    f"mirror func {sig!r} in {mirror_rel}:{i + 1} has empty contract"
                )
            m_meth = re.match(
                r"^func\s+\([^)]+\s+(\*?[A-Za-z0-9_]+)\)\s+([A-Za-z0-9_]+)\(", sig
            )
            if m_meth:
                key = f"({m_meth.group(1)}).{m_meth.group(2)}"
            else:
                m_fn = re.match(r"^func\s+([A-Za-z0-9_]+)\(", sig)
                if not m_fn:
                    raise SystemExit(
                        f"unparsed func signature in {mirror_rel}:{i + 1}: {sig!r}"
                    )
                key = m_fn.group(1)
            if key not in src_funcs:
                raise SystemExit(
                    f"mirror func {key!r} in {mirror_rel} not found in proved sources {source_rels}"
                )
            src_spec, src_sig = src_funcs[key]
            if sig != src_sig:
                raise SystemExit(
                    f"mirror signature drift for {key} in {mirror_rel}:\n  mirror: {sig!r}\n  source: {src_sig!r}"
                )
            if pending_spec != src_spec:
                raise SystemExit(
                    f"mirror contract drift for {key} in {mirror_rel}:\n  mirror: {pending_spec!r}\n  source: {src_spec!r}"
                )
            pending_spec = []
            seen_any = True
            i += 1
            continue
        raise SystemExit(
            f"unrecognized declaration in mirror {mirror_rel}:{i + 1}: {raw!r}"
        )
    if pending_spec:
        raise SystemExit(f"trailing orphan contract in {mirror_rel}: {pending_spec!r}")
    if not seen_any:
        raise SystemExit(f"empty mirror file {mirror_rel}")


def load_shard(root: Path, shard_name: str) -> dict[str, Any]:
    path = root / "verify" / "gobra" / "shards" / f"{shard_name}.json"
    if not path.is_file():
        raise SystemExit(f"missing Gobra shard file: {path.relative_to(root)}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema_version") != 1:
        raise SystemExit(f"unsupported schema_version in {path.relative_to(root)}")
    if data.get("shard") != shard_name:
        raise SystemExit(
            f"shard mismatch in {path.relative_to(root)}: {data.get('shard')!r} != {shard_name!r}"
        )
    if not isinstance(data.get("module"), str) or not data["module"]:
        raise SystemExit(f"missing module in {path.relative_to(root)}")
    inc = data.get("include_dirs")
    if not isinstance(inc, list) or not inc:
        raise SystemExit(f"missing include_dirs in {path.relative_to(root)}")
    if not isinstance(data.get("targets"), list) or not data["targets"]:
        raise SystemExit(f"empty targets in {path.relative_to(root)}")
    return data


def validate_entrypoint(target_id: str, ep: dict[str, Any]) -> None:
    sym = ep.get("symbol")
    if not isinstance(sym, str) or "." not in sym:
        raise SystemExit(f"invalid entrypoint symbol in target {target_id}: {ep!r}")
    self_val = ep.get("self_validates_scalars")
    if not isinstance(self_val, bool):
        raise SystemExit(
            f"entrypoint {sym} in target {target_id} missing bool self_validates_scalars"
        )
    preconds = ep.get("caller_preconds")
    if not isinstance(preconds, list):
        raise SystemExit(
            f"entrypoint {sym} in target {target_id} missing caller_preconds list"
        )
    has_scalar_precond = False
    for pc in preconds:
        kind = pc.get("kind")
        if kind not in VALID_PRECOND_KINDS:
            raise SystemExit(
                f"invalid caller_precond kind {kind!r} in {target_id}/{sym}"
            )
        if kind in ("scalar_range", "scalar_enum"):
            has_scalar_precond = True
        if kind == "disjoint":
            params = pc.get("params")
            if not isinstance(params, list) or len(params) != 2:
                raise SystemExit(
                    f"disjoint precond must specify 2-element params list in {target_id}/{sym}"
                )
        else:
            if not isinstance(pc.get("param"), int) or pc["param"] < 0:
                raise SystemExit(
                    f"precond {kind} must specify non-negative int param in {target_id}/{sym}"
                )
    if not self_val and not has_scalar_precond:
        raise SystemExit(
            f"boundary rule violation in {target_id}/{sym}: self_validates_scalars=false requires scalar_range or scalar_enum caller_precond"
        )


def validate_stub_file(root: Path, rel: str) -> None:
    p = root / rel
    if not p.is_file() or p.stat().st_size == 0:
        raise SystemExit(f"missing or empty Gobra stub file: {rel}")
    stxt = p.read_text(encoding="utf-8")
    if "<==>" in stxt:
        raise SystemExit(f"unsupported Gobra operator '<==>' in {rel}")
    if "===" in stxt:
        raise SystemExit(f"unsupported Gobra slice operator '===' in {rel}")
    if MULTI_RET_PURE_RE.search(stxt):
        raise SystemExit(f"invalid multi-return pure func in {rel}")
    if VACUOUS_ENSURES_RE.search(stxt):
        raise SystemExit(f"vacuous Gobra ensures postcondition in {rel}")
    for line_no, line in enumerate(stxt.splitlines(), 1):
        stripped = line.lstrip()
        if stripped.startswith(("// requires", "// ensures", "//@", "// pure")):
            raise SystemExit(
                f"invalid commented Gobra annotation in {rel}:{line_no}: {line.strip()}"
            )
        code_part = line.split("//", 1)[0]
        if TRUSTED_RE.search(code_part):
            raise SystemExit(f"forbidden trusted/assume/inhale/exhale annotation in {rel}:{line_no}")
        if not stripped.startswith(("requires", "ensures")) and RESERVED_IDENT_RE.search(
            code_part
        ):
            raise SystemExit(
                f"reserved Gobra keyword (acc/in/seq/set/mset/dict) used as identifier in {rel}:{line_no}: {line.strip()}"
            )


def validate_go_file(root: Path, rel: str) -> tuple[int, int, set[str]]:
    p = root / rel
    if not p.is_file() or p.stat().st_size == 0:
        raise SystemExit(f"missing or empty verified Go file: {rel}")
    txt = p.read_text(encoding="utf-8")
    if "===" in txt:
        raise SystemExit(f"unsupported Gobra slice operator '===' in {rel}")
    if "<==>" in txt:
        raise SystemExit(f"unsupported Gobra operator '<==>' in {rel}")
    if VACUOUS_ENSURES_RE.search(txt):
        raise SystemExit(f"vacuous Gobra ensures postcondition in {rel}")
    # Check Gobra /*@ ... @*/ contract blocks and single-line //@ annotations for forbidden trusted/assume/inhale/exhale.
    for m in re.finditer(r"/\*@(.*?)@\*/", txt, re.S):
        if TRUSTED_RE.search(m.group(1)):
            raise SystemExit(f"forbidden Gobra trusted/assume/inhale/exhale annotation in {rel}")
    for line_no, raw_ln in enumerate(txt.splitlines(), 1):
        s_ln = raw_ln.lstrip()
        if s_ln.startswith("//@"):
            body_at = s_ln[3:].lstrip()
            if TRUSTED_RE.search(body_at):
                raise SystemExit(f"forbidden single-line Gobra trusted/assume/inhale/exhale annotation in {rel}:{line_no}")
            if re.match(r"^(?:requires|preserves)(?:\s+|\(|$)", body_at):
                raise SystemExit(
                    f"single-line //@ requires/preserves forbidden in {rel}:{line_no} (use /*@ ... @*/ contract block)"
                )
    code = "\n".join(line.split("//", 1)[0] for line in txt.splitlines())
    for bad in FORBIDDEN_GO_SUBSTRINGS:
        if bad in code:
            raise SystemExit(f"gobra subset violation in {rel}: contains {bad!r}")
    for desc, pat in FORBIDDEN_GO_PATTERNS:
        m = pat.search(code)
        if m:
            raise SystemExit(
                f"gobra subset violation ({desc}) in {rel}: matched {m.group(0)!r}"
            )
    if LOCAL_CONST_RE.search(code):
        raise SystemExit(
            f"gobra subset violation (function-local const crashes Gobra Desugar) in {rel}: hoist const to package level"
        )
    for line_no, cl in enumerate(code.splitlines(), 1):
        if RESERVED_IDENT_RE.search(cl):
            raise SystemExit(
                f"reserved Gobra keyword (acc/in/seq/set/mset/dict) used as Go identifier in {rel}:{line_no}: {cl.strip()}"
            )
    lines = txt.splitlines()
    fn_count = 0
    loop_count = 0
    for idx, line in enumerate(lines):
        m = FUNC_RE.match(line)
        if m:
            fn_count += 1
            fn = m.group(1)
            k = idx - 1
            saw_doc_comment = False
            while k >= 0 and (lines[k].strip() == "" or lines[k].lstrip().startswith("//")):
                st = lines[k].lstrip()
                if st.startswith("//") and not st.startswith(("//ct:", "//go:")):
                    saw_doc_comment = True
                k -= 1
            header = ""
            if k >= 0 and lines[k].strip().endswith("@*/"):
                if saw_doc_comment:
                    raise SystemExit(
                        f"doc comment between /*@ ... @*/ contract and func {fn} in {rel}:{idx + 1} (move doc comment above /*@)"
                    )
                end_k = k
                while k >= 0 and "/*@" not in lines[k]:
                    k -= 1
                if k >= 0:
                    header = "\n".join(lines[k : end_k + 1])
            has_pure = (
                ("/*@ pure @*/" in header)
                or ("/*@\npure\n" in header and "@*/" in header)
                or ("/*@ pure\n" in header and "@*/" in header)
                or bool(re.search(r"^\s*pure\s*$", header, re.M))
            )
            has_req_ens = (
                "/*@" in header
                and "requires" in header
                and "ensures" in header
                and "@*/" in header
            )
            if not (has_pure or has_req_ens):
                raise SystemExit(f"missing /*@ ... @*/ Gobra contract on {fn} in {rel}")
            if has_pure:
                body_lines: list[str] = []
                bidx = idx + 1
                while bidx < len(lines) and lines[bidx] != "}":
                    body_lines.append(lines[bidx].split("//", 1)[0])
                    bidx += 1
                body_txt = "\n".join(body_lines)
                if re.search(r"\b(?:if|for|switch)\b", body_txt) or len(
                    re.findall(r"\breturn\b", body_txt)
                ) != 1:
                    raise SystemExit(
                        f"gobra pure function {fn} in {rel}:{idx + 1} must have a single return expression body (no if/for/switch)"
                    )
        if FOR_RE.match(line):
            loop_count += 1
            prev = lines[idx - 1].lstrip() if idx > 0 else ""
            if not prev.startswith("//@ invariant "):
                raise SystemExit(
                    f"missing //@ invariant before for loop at {rel}:{idx + 1}: {line.strip()}"
                )
    _, _, _, funcs = parse_go_proved_decls([(rel, txt)])
    return fn_count, loop_count, set(funcs.keys())


def build_merged_manifest(root: Path) -> dict[str, Any]:
    shards: dict[str, dict[str, Any]] = {}
    all_targets: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for sname in SHARD_NAMES:
        sdata = load_shard(root, sname)
        shards[sname] = sdata
        for t in sdata["targets"]:
            tid = t.get("id")
            if not isinstance(tid, str) or not tid:
                raise SystemExit(f"target missing id in shard {sname}")
            if tid in seen_ids:
                raise SystemExit(f"duplicate Gobra target id {tid!r}")
            seen_ids.add(tid)
            entry = dict(t)
            entry["shard"] = sname
            entry["module"] = sdata["module"]
            entry["include_dirs"] = sdata["include_dirs"]
            all_targets.append(entry)
    return {
        "schema_version": 1,
        "generated_from": [f"verify/gobra/shards/{s}.json" for s in SHARD_NAMES],
        "targets": all_targets,
    }


def validate_repo_invariants(root: Path) -> None:
    stubs = root / "verify" / "gobra" / "stubs"
    for marker in ("go.mod",):
        if not (stubs / marker).is_file():
            raise SystemExit(f"missing Gobra module marker: verify/gobra/stubs/{marker}")

    # Validate EVERY .gobra stub file under verify/gobra/stubs.
    stub_files = sorted(p.relative_to(root).as_posix() for p in stubs.rglob("*.gobra"))
    if not stub_files:
        raise SystemExit("no .gobra stub files found under verify/gobra/stubs")
    for rel in stub_files:
        validate_stub_file(root, rel)

    # Check keccak.gobra struct layouts and slice permission balance.
    keccak_stub = (stubs / "internal/keccak/keccak.gobra").read_text(encoding="utf-8")
    keccak_go = (root / "internal/keccak/keccak.go").read_text(encoding="utf-8")
    shake4x_go = (root / "internal/keccak/shake4x.go").read_text(encoding="utf-8")
    if extract_struct_fields(keccak_stub, "Sponge") != extract_struct_fields(
        keccak_go, "Sponge"
    ):
        raise SystemExit("keccak.gobra Sponge struct fields do not match internal/keccak/keccak.go")
    if extract_struct_fields(keccak_stub, "Sponge4x") != extract_struct_fields(
        shake4x_go, "Sponge4x"
    ):
        raise SystemExit(
            "keccak.gobra Sponge4x struct fields do not match internal/keccak/shake4x.go"
        )
    if "ensures acc(&s)" in keccak_stub:
        raise SystemExit("invalid acc(&s) on value return in keccak.gobra")
    for block in keccak_stub.split("\n\n"):
        if "func (" not in block and "func " not in block:
            continue
        req_slices = set(re.findall(r"requires\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
        ens_slices = set(re.findall(r"ensures\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
        missing = req_slices - ens_slices
        if missing:
            raise SystemExit(
                f"keccak.gobra leaks slice permissions {sorted(missing)} in:\n{block}"
            )

    # Check ExportGobra.lean and ExportPhase2.lean sync with scalar.gobra stubs.
    export_lean = (root / "spec/lean4/Spec/ExportGobra.lean").read_text(encoding="utf-8")
    scalar_gobra = (stubs / "internal/kernels/scalar.gobra").read_text(encoding="utf-8")
    for must_have in (
        "-16383 <= f[i] && f[i] <= 16383",
        "-16383 <= dst[i] && dst[i] <= 16383",
        "-4095 <= a[i] && a[i] <= 4095",
        "0 <= dst[i] && dst[i] < 4096",
        "-2139095040 <= dst[i] && dst[i] <= 2139095040",
    ):
        if must_have not in export_lean or must_have not in scalar_gobra:
            raise SystemExit(f"ExportGobra.lean / scalar.gobra missing bound {must_have!r}")

    export_p2 = (root / "spec/lean4/Spec/ExportPhase2.lean").read_text(encoding="utf-8")
    p2_gobra = (stubs / "internal/kernels/phase2_scalar.gobra").read_text(
        encoding="utf-8"
    )
    for must_have in (
        "ensures -1 <= r && r <= 1",
        "ensures  -2295 <= r && r <= 2295",
        "ensures  r < 17669",
    ):
        if must_have not in export_p2 or must_have not in p2_gobra:
            raise SystemExit(
                f"ExportPhase2.lean / phase2_scalar.gobra missing bound {must_have!r}"
            )

    # Check ExportBitopsRoot.lean sync with generated SMT and Gobra stubs.
    export_br = (root / "spec/lean4/Spec/ExportBitopsRoot.lean").read_text(encoding="utf-8")
    for stub_rel, must_have in (
        ("spec/generated/root_bitops.smt2", "spec_subtle_is_zero_u8"),
        ("spec/generated/root_bitops.smt2", "spec_subtle_to_i8"),
        ("spec/generated/root_bitops.smt2", "spec_subtle_eq_mask_u16"),
        ("spec/generated/root_bitops.smt2", "spec_mlkem_unpack11_pair3"),
        ("spec/generated/root_bitops.smt2", "spec_mldsa_unpack_z20_lane1"),
        ("verify/gobra/stubs/internal/subtleext/scalar_leaves.gobra", "pure func SelectMaskU8(cond uint8) (res uint8)"),
        ("verify/gobra/stubs/internal/subtleext/scalar_leaves.gobra", "pure func ToI8(u uint8) (res int8)"),
        ("verify/gobra/stubs/internal/subtleext/scalar_leaves.gobra", "pure func EqMaskU16(a, b uint16) (res uint16)"),
        ("verify/gobra/stubs/kem/mlkem/bitpack_leaves.gobra", "pure func unpack11Pair3(b8, b9, b10 uint8) (packed uint32)"),
        ("verify/gobra/stubs/sign/mldsa/pack_leaves.gobra", "pure func unpackZ20Lane1(b2, b3, b4 uint8) (val uint32)"),
    ):
        stxt = (root / stub_rel).read_text(encoding="utf-8")
        if must_have not in export_br or must_have not in stxt:
            raise SystemExit(f"ExportBitopsRoot.lean / {stub_rel} missing synced decl {must_have!r}")

    # Check promoted ML-KEM and ML-DSA samplers/verifiers remain proved in real Go code.
    mlkem_sib = (stubs / "kem/mlkem/siblings.gobra").read_text(encoding="utf-8")
    for forbidden in (
        "func sampleNTT(",
        "func prfCBD(",
        "func (mb *matBatch) push(",
        "func (mb *matBatch) flush4(",
    ):
        if forbidden in mlkem_sib:
            raise SystemExit(
                f"kem/mlkem/siblings.gobra must not stub promoted sampler {forbidden!r}"
            )
    mlkem_sample = (root / "kem/mlkem/core_verified_sample.go").read_text(encoding="utf-8")
    for must in (
        "0 <= res[n] && res[n] < 3329",
        "0 <= mat[i][j][n] && mat[i][j][n] < 3329",
        "-2 <= res[n] && res[n] <= 2",
        "-3 <= res[n] && res[n] <= 3",
    ):
        if must not in mlkem_sample:
            raise SystemExit(f"kem/mlkem/core_verified_sample.go missing bound {must!r}")

    mldsa_sib = (stubs / "sign/mldsa/siblings.gobra").read_text(encoding="utf-8")
    for forbidden in (
        "func rejNTTPoly(",
        "func rejNTTPoly4x(",
        "func rejBoundedPoly(",
        "func sampleInBall(",
        "func expandMaskVec(",
    ):
        if forbidden in mldsa_sib:
            raise SystemExit(
                f"sign/mldsa/siblings.gobra must not stub promoted sampler {forbidden!r}"
            )
    mldsa_sample = (root / "sign/mldsa/core_verified_sample.go").read_text(encoding="utf-8")
    for must in (
        "0 <= res[n] && res[n] < 8380417",
        "0 <= out[lane][n] && out[lane][n] < 8380417",
        "-eta <= res[n] && res[n] <= eta",
        "-1 <= res[n] && res[n] <= 1",
        "-spec.gamma1 < y[j][n] && y[j][n] <= spec.gamma1",
    ):
        if must not in mldsa_sample:
            raise SystemExit(f"sign/mldsa/core_verified_sample.go missing bound {must!r}")

    mldsa_verify = (root / "sign/mldsa/core_verified_verify.go").read_text(encoding="utf-8")
    for must in (
        "ok ==> forall n int :: 0 <= n && n < 256 ==> -bound < p[n] && p[n] < bound",
        "!ok ==> exists n int :: 0 <= n && n < 256 && (p[n] <= -bound || p[n] >= bound)",
        "gamma2 == 95232 ==> forall m int :: 0 <= m && m < 256 ==> 0 <= w1Out[m] && w1Out[m] < 44",
        "gamma2 == 261888 ==> forall m int :: 0 <= m && m < 256 ==> 0 <= w1Out[m] && w1Out[m] < 16",
        "ok ==> validVerifySpec(spec) && len(pkBytes) == spec.pkSize && len(sig) == spec.sigSize",
    ):
        if must not in mldsa_verify:
            raise SystemExit(
                f"sign/mldsa/core_verified_verify.go missing contract {must!r}"
            )

    res_txt = (
        root / "sign/stateful/internal/statecore/reservation_core.go"
    ).read_text(encoding="utf-8")
    for must in (
        "next.NextIndex > st.NextIndex && next.NextIndex <= st.MaxIndex",
        "newParent.MaxIndex <= child.NextIndex && child.NextIndex < child.MaxIndex",
    ):
        if must not in res_txt:
            raise SystemExit(f"reservation_core.go missing contract {must!r}")

    auth_sm = (root / "authbox/statemachine_core.go").read_text(encoding="utf-8")
    for must in (
        "!aeadOK ==> (!res.CallVerify && res.ZeroizePT && res.ErrCode == errCodeOpenFailed)",
        "next.ChunkSeq == st.ChunkSeq + 1",
        "next.ChunkSeq == st.ChunkSeq",
    ):
        if must not in auth_sm:
            raise SystemExit(f"authbox/statemachine_core.go missing contract {must!r}")

    mlkem_txt = (root / "kem/mlkem/core_verified.go").read_text(encoding="utf-8")
    if "-16383 <= a[i] && a[i] <= 16383" not in mlkem_txt:
        raise SystemExit("kem/mlkem/core_verified.go missing polyAdd overflow precondition")
    if "//@ invariant 0 <= r && r <= k" not in mlkem_txt:
        raise SystemExit("kem/mlkem/core_verified.go missing sampleMatrixA loop invariant")

    prospective_path = root / "internal/slicealias/prospective.go"
    if not prospective_path.is_file() or prospective_path.stat().st_size == 0:
        raise SystemExit("missing or empty internal/slicealias/prospective.go")
    alias_stub = (stubs / "internal/slicealias/alias.gobra").read_text(encoding="utf-8")
    for must in ("acc(&x[i], 1/8)", "acc(&y[j], 1/8)", "&x[i] != &y[j]", "&x[0] == &y[0]"):
        if must not in alias_stub:
            raise SystemExit(
                f"internal/slicealias/alias.gobra missing strengthened contract {must!r}"
            )
    for block in alias_stub.split("\n\n"):
        if "func " not in block:
            continue
        req_slices = set(re.findall(r"requires\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
        ens_slices = set(re.findall(r"ensures\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
        missing = req_slices - ens_slices
        if missing:
            raise SystemExit(
                f"alias.gobra leaks slice permissions {sorted(missing)} in:\n{block}"
            )


def _split_go_params(param_str: str) -> list[tuple[str, str]]:
    s = param_str.strip()
    if not s:
        return []
    parts = [p.strip() for p in s.split(",") if p.strip()]
    out: list[tuple[str, str]] = []
    pending: list[str] = []
    for part in parts:
        toks = part.split(None, 1)
        if len(toks) == 1:
            pending.append(toks[0])
        else:
            name, typ = toks[0], toks[1].strip()
            for pn in pending:
                out.append((pn, typ))
            pending = []
            out.append((name, typ))
    return out


def _param_alias_key(typ: str) -> tuple[str, str] | None:
    if typ.startswith("[]"):
        return ("slice_or_arr", typ[2:])
    m = re.match(r"^\*\[[^\]]+\](.+)$", typ)
    if m:
        return ("slice_or_arr", m.group(1))
    if typ.startswith("*"):
        return ("ptr", typ[1:])
    return None


def _params_can_alias(t1: str, t2: str) -> bool:
    k1, k2 = _param_alias_key(t1), _param_alias_key(t2)
    if not k1 or not k2 or k1[1] != k2[1]:
        return False
    if t1 == t2:
        return True
    return (t1.startswith("[]") and k2[0] == "slice_or_arr") or (
        t2.startswith("[]") and k1[0] == "slice_or_arr"
    )


def _extract_entrypoint_aliasing(
    gobra_funcs: dict[str, dict[str, Any]],
) -> dict[str, tuple[list[int], list[tuple[int, int]]]]:
    out: dict[str, tuple[list[int], list[tuple[int, int]]]] = {}
    for key, fn in gobra_funcs.items():
        params = fn["params"]
        req = "\n".join(fn["requires_lines"])
        writes: set[int] = set()
        reads: set[int] = set()
        ptrs: set[int] = set()
        for pi, (pn, pt) in enumerate(params):
            if pt.startswith("*"):
                ptrs.add(pi)
            if re.search(rf"acc\(&?{re.escape(pn)}(?:\[[^\]]+\])?\s*(?:,\s*write\s*)?\)", req):
                writes.add(pi)
            elif re.search(rf"acc\(&?{re.escape(pn)}(?:\[[^\]]+\])?\s*,", req):
                reads.add(pi)
        pairs: list[tuple[int, int]] = []
        for i in range(len(params)):
            for j in range(i + 1, len(params)):
                if (
                    (i in writes or j in writes)
                    and (i in writes or i in reads)
                    and (j in writes or j in reads)
                    and _params_can_alias(params[i][1], params[j][1])
                ):
                    pairs.append((i, j))
        out[key] = (sorted(ptrs & (writes | reads)), pairs)
        out[fn["name"]] = (sorted(ptrs & (writes | reads)), pairs)
    return out


def _strip_go_comments(src: str, strip_strings: bool = False) -> str:
    """Replace Go comments (and optionally string/rune literals) with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            out.append(" ")
            i += 2
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "*":
            out.append(" ")
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            i += 2
        elif ch == "`":
            out.append(" " if strip_strings else ch)
            i += 1
            while i < n and src[i] != "`":
                if not strip_strings or src[i] == "\n":
                    out.append(src[i])
                i += 1
            if i < n:
                if not strip_strings:
                    out.append(src[i])
                i += 1
        elif ch in ('"', "'"):
            quote = ch
            out.append(" " if strip_strings else ch)
            i += 1
            while i < n and src[i] != quote:
                if src[i] == "\\" and i + 1 < n:
                    if not strip_strings:
                        out.append(src[i])
                        out.append(src[i + 1])
                    i += 2
                    continue
                if not strip_strings or src[i] == "\n":
                    out.append(src[i])
                i += 1
            if i < n:
                if not strip_strings:
                    out.append(src[i])
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _split_top_level_and(expr: str) -> list[str]:
    """Split a Gobra predicate on top-level '&&', preserving parens/brackets and forall bodies."""
    parts: list[str] = []
    depth = 0
    buf: list[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and expr[i : i + 2] == "&&":
            piece = "".join(buf).strip()
            if piece:
                parts.append(piece)
            buf = []
            i += 2
        elif (
            depth == 0
            and expr[i : i + 6] == "forall"
            and (i == 0 or not (expr[i - 1].isalnum() or expr[i - 1] == "_"))
            and (i + 6 == n or expr[i + 6].isspace())
        ):
            buf.append(expr[i:])
            break
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx != len(s) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _collect_pkg_type_info(
    pkg_dir: Path, cache: dict[Path, tuple[dict[str, dict[str, str]], dict[str, str], dict[str, int]]]
) -> tuple[dict[str, dict[str, str]], dict[str, str], dict[str, int]]:
    """Parse and cache struct field types, type aliases, and integer constants in pkg_dir."""
    if pkg_dir in cache:
        return cache[pkg_dir]
    structs: dict[str, dict[str, str]] = {}
    aliases: dict[str, str] = {}
    consts: dict[str, int] = {}
    if pkg_dir.is_dir():
        for go_file in sorted(pkg_dir.glob("*.go")):
            if go_file.name.endswith("_test.go"):
                continue
            lines = go_file.read_text(encoding="utf-8").splitlines()
            i = 0
            in_const = False
            while i < len(lines):
                raw = lines[i].split("//", 1)[0].strip()
                if re.match(r"^const\s*\($", raw):
                    in_const = True
                    i += 1
                    continue
                if in_const and raw == ")":
                    in_const = False
                    i += 1
                    continue
                cm = re.match(r"^(?:const\s+)?([A-Za-z0-9_]+)(?:\s+[A-Za-z0-9_]+)?\s*=\s*(-?\d+)$", raw)
                if cm and (in_const or raw.startswith("const ")):
                    consts[cm.group(1)] = int(cm.group(2))
                    i += 1
                    continue
                am = re.match(r"^type\s+([A-Za-z0-9_]+)\s+=?\s*(\[[^\]]+\][A-Za-z0-9_\[\]]+)$", raw)
                if am:
                    aliases[am.group(1)] = am.group(2).strip()
                    i += 1
                    continue
                m = re.match(r"^type\s+([A-Za-z0-9_]+)\s+struct\s*\{$", raw)
                if not m:
                    i += 1
                    continue
                sname = m.group(1)
                fields = structs.setdefault(sname, {})
                i += 1
                while i < len(lines) and lines[i].strip() != "}":
                    frow = lines[i].split("//", 1)[0].strip()
                    if frow and not frow.startswith("/*"):
                        raw_notag = frow.split("`", 1)[0].strip()
                        fm = re.match(r"^([A-Za-z0-9_]+(?:\s*,\s*[A-Za-z0-9_]+)*)\s+(.+)$", raw_notag)
                        if fm:
                            names_part, ftype = fm.group(1), fm.group(2).strip()
                            for fn in names_part.split(","):
                                fn = fn.strip()
                                if fn:
                                    fields[fn] = ftype
                    i += 1
                i += 1
    result = (structs, aliases, consts)
    cache[pkg_dir] = result
    return result


def _collect_func_param_str(lines: list[str], start_idx: int, open_paren_col: int) -> str:
    """Extract parameter substring between matching '(' and ')' across single or multiple lines."""
    depth = 0
    buf: list[str] = []
    idx = start_idx
    col = open_paren_col
    while idx < len(lines):
        ln = lines[idx].split("//", 1)[0]
        for ch in ln[col:]:
            if ch == "(":
                depth += 1
                if depth > 1:
                    buf.append(ch)
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return " ".join("".join(buf).split())
                buf.append(ch)
            elif depth >= 1:
                buf.append(ch)
        if depth >= 1:
            buf.append(" ")
        idx += 1
        col = 0
    return " ".join("".join(buf).split())


def _parse_gobra_header_requires(hdr_lines: list[str]) -> tuple[bool, list[str]]:
    """Extract (is_pure, requires_lines) from a /*@ ... @*/ contract block."""
    hdr_text = "\n".join(hdr_lines)
    is_pure = (
        ("/*@ pure @*/" in hdr_text)
        or bool(re.search(r"^\s*pure\s*$", hdr_text, re.M))
        or ("/*@ pure\n" in hdr_text)
    )
    req_lines: list[str] = []
    in_req = False
    for hln in hdr_lines:
        hs = hln.split("//", 1)[0].strip()
        if hs.startswith("/*@"):
            hs = hs[3:].strip()
        if hs.endswith("@*/"):
            hs = hs[:-3].strip()
        if not hs:
            continue
        for seg in hs.split(";"):
            part = seg.strip()
            if not part:
                continue
            m_req = re.match(r"^(?:requires|preserves)(?:\s+(.*)|(\(.*)|$)", part)
            if m_req:
                rest = (m_req.group(1) or m_req.group(2) or "").strip()
                req_lines.append(rest)
                in_req = True
            elif re.match(r"^(?:ensures|decreases|pure|invariant|trusted|outline)\b", part):
                in_req = False
            elif in_req:
                req_lines[-1] = (req_lines[-1] + " " + part).strip()
    return is_pure, [r for r in req_lines if r]


def _extract_target_gobra_funcs(
    root: Path, files: list[str]
) -> dict[str, dict[str, Any]]:
    """Extract function signature, params, purity, and requires lines for every func in files."""
    out: dict[str, dict[str, Any]] = {}
    func_head_re = re.compile(r"^func\s+(?:\(([^)]+)\)\s+)?([A-Za-z0-9_]+)(?:\[[^\]]+\])?\(")
    for rel in files:
        lines = (root / rel).read_text(encoding="utf-8").splitlines()
        for idx, line in enumerate(lines):
            m = func_head_re.match(line)
            if not m:
                continue
            recv, name = m.group(1), m.group(2)
            pstr = _collect_func_param_str(lines, idx, m.end() - 1)
            k = idx - 1
            hdr_blocks: list[list[str]] = []
            while True:
                while k >= 0 and (lines[k].strip() == "" or lines[k].lstrip().startswith("//")):
                    k -= 1
                if k >= 0 and lines[k].strip().endswith("@*/"):
                    ek = k
                    while k >= 0 and "/*@" not in lines[k]:
                        k -= 1
                    if k >= 0:
                        hdr_blocks.append(lines[k : ek + 1])
                        k -= 1
                        continue
                break
            hdr_lines = [ln for blk in reversed(hdr_blocks) for ln in blk]
            is_pure, req_lines = _parse_gobra_header_requires(hdr_lines)
            params: list[tuple[str, str]] = []
            key = name
            if recv:
                rt = recv.strip().split(None, 1)
                if len(rt) == 2:
                    params.append((rt[0], rt[1]))
                    key = f"({rt[1]}).{name}"
            params.extend(_split_go_params(pstr))
            out[key] = {
                "key": key,
                "name": name,
                "is_method": bool(recv),
                "is_pure": is_pure,
                "params": params,
                "requires_lines": req_lines,
                "file": rel,
                "line": idx + 1,
            }
    return out


def _resolve_type_alias(typ: str | None, aliases: dict[str, str]) -> str | None:
    if not typ:
        return None
    seen: set[str] = set()
    cur = typ.strip()
    while cur in aliases and cur not in seen:
        seen.add(cur)
        cur = aliases[cur]
    return cur


def _resolve_expr_type(
    expr: str,
    param_types: dict[str, str],
    struct_fields: dict[str, dict[str, str]],
    aliases: dict[str, str],
) -> str | None:
    expr = expr.strip()
    if "." not in expr:
        return _resolve_type_alias(param_types.get(expr), aliases)
    parts = expr.split(".")
    cur = _resolve_type_alias(param_types.get(parts[0]), aliases)
    if not cur:
        return None
    for fld in parts[1:]:
        base = cur.lstrip("*")
        cur = _resolve_type_alias(struct_fields.get(base, {}).get(fld), aliases)
        if not cur:
            return None
    return cur


def _split_container_type(
    typ: str | None, aliases: dict[str, str], consts: dict[str, int]
) -> tuple[str, int | None, str] | None:
    """Return ('slice', None, elem) or ('array', length, elem) for slice/array/ptr-to-array types."""
    t = _resolve_type_alias(typ, aliases)
    if not t:
        return None
    if t.startswith("*"):
        t = _resolve_type_alias(t[1:], aliases) or ""
    if t.startswith("[]"):
        et = _resolve_type_alias(t[2:], aliases) or t[2:].strip()
        return ("slice", None, et)
    m = re.match(r"^\[([^\]]+)\](.+)$", t)
    if m:
        len_tok = m.group(1).strip()
        arr_len = int(len_tok) if re.fullmatch(r"\d+", len_tok) else consts.get(len_tok)
        et = _resolve_type_alias(m.group(2), aliases) or m.group(2).strip()
        return ("array", arr_len, et)
    return None


def _parse_int_lit(tok: str) -> int | None:
    s = tok.strip()
    m = re.fullmatch(r"(?:u?int(?:8|16|32|64)?|byte)\((-?\d+)\)", s)
    if m:
        s = m.group(1)
    if re.fullmatch(r"-?\d+", s):
        return int(s)
    return None


def _matches_full_int_type_bound(body: str, target_expr: str, et: str | None) -> bool:
    """Return True iff body states ONLY Go's exact full-type range for integer type et."""
    if not et:
        return False
    b = _strip_outer_parens(body)
    esc = re.escape(target_expr)
    if et in UNSIGNED_TYPES and re.fullmatch(rf"(?:0\s*<=\s*{esc}|{esc}\s*>=\s*0)", b):
        return True
    if et in UNSIGNED_TYPE_MAX:
        mx = UNSIGNED_TYPE_MAX[et]
        m = re.fullmatch(rf"0\s*<=\s*{esc}\s*&&\s*{esc}\s*<=\s*(\d+)", b)
        if m and int(m.group(1)) == mx:
            return True
    if et in SIGNED_TYPE_BOUNDS:
        lo, hi = SIGNED_TYPE_BOUNDS[et]
        m = re.fullmatch(rf"(-?\d+)\s*<=\s*{esc}\s*&&\s*{esc}\s*<=\s*(-?\d+)", b)
        if m and int(m.group(1)) == lo and int(m.group(2)) == hi:
            return True
    return False


def _bound_matches_container(
    bound_tok: str, expr: str, kind: str, arr_len: int | None, consts: dict[str, int], allow_subrange: bool = False
) -> bool:
    bt = bound_tok.strip()
    if bt == f"len({expr})":
        return True
    if kind != "array" or arr_len is None:
        return False
    val = int(bt) if re.fullmatch(r"\d+", bt) else consts.get(bt)
    if val is None:
        return False
    return (0 <= val <= arr_len) if allow_subrange else (val == arr_len)


def _is_trivial_forall_clause(
    c: str,
    param_types: dict[str, str],
    struct_fields: dict[str, dict[str, str]],
    aliases: dict[str, str],
    consts: dict[str, int],
) -> bool:
    # 1D forall: forall v int :: LO <= v && v < HI ==> <acc(&expr[v]...) | full-type-bound>
    m1 = re.fullmatch(
        r"forall\s+([A-Za-z0-9_]+)\s+int\s*::\s*(\d+)\s*<=\s*\1\s*&&\s*\1\s*<\s*([A-Za-z0-9_.()]+)\s*==>\s*(.+)",
        c,
    )
    if m1:
        iv, lo_s, bound_tok, body = m1.group(1), m1.group(2), m1.group(3), _strip_outer_parens(m1.group(4))
        lo_val = int(lo_s)
        m_acc = re.fullmatch(
            rf"acc\(&([A-Za-z0-9_.]+)\[{re.escape(iv)}\](?:\s*,\s*(?:write|\d+/\d+))?\)",
            body,
        )
        if m_acc:
            if lo_val != 0:
                return False
            expr = m_acc.group(1)
            if expr.split(".", 1)[0] not in param_types:
                return False
            cinfo = _split_container_type(
                _resolve_expr_type(expr, param_types, struct_fields, aliases), aliases, consts
            )
            return cinfo is not None and _bound_matches_container(
                bound_tok, expr, cinfo[0], cinfo[1], consts
            )
        # Quantified full Go integer type bound over 1D slice/array (fixed-array sub-range allowed).
        m_elem = re.search(rf"([A-Za-z0-9_.]+)\[{re.escape(iv)}\]", body)
        if m_elem:
            expr = m_elem.group(1)
            if expr.split(".", 1)[0] not in param_types:
                return False
            cinfo = _split_container_type(
                _resolve_expr_type(expr, param_types, struct_fields, aliases), aliases, consts
            )
            if cinfo is None:
                return False
            if cinfo[0] == "slice" and lo_val != 0:
                return False
            if _bound_matches_container(
                bound_tok, expr, cinfo[0], cinfo[1], consts, allow_subrange=(cinfo[0] == "array")
            ):
                return _matches_full_int_type_bound(body, f"{expr}[{iv}]", cinfo[2])
        return False

    # 2D forall: forall v1 int, v2 int :: 0 <= v1 && v1 < B1 && 0 <= v2 && v2 < B2 ==> full-type-bound
    m2 = re.fullmatch(
        r"forall\s+([A-Za-z0-9_]+)\s+int\s*,\s*([A-Za-z0-9_]+)\s+int\s*::\s*"
        r"0\s*<=\s*\1\s*&&\s*\1\s*<\s*([A-Za-z0-9_]+)\s*&&\s*0\s*<=\s*\2\s*&&\s*\2\s*<\s*([A-Za-z0-9_]+)\s*==>\s*(.+)",
        c,
    )
    if m2:
        v1, v2, b1, b2, body = m2.group(1), m2.group(2), m2.group(3), m2.group(4), _strip_outer_parens(m2.group(5))
        m_e2 = re.search(rf"([A-Za-z0-9_.]+)\[{re.escape(v1)}\]\[{re.escape(v2)}\]", body)
        if not m_e2:
            return False
        expr = m_e2.group(1)
        if expr.split(".", 1)[0] not in param_types:
            return False
        outer = _split_container_type(
            _resolve_expr_type(expr, param_types, struct_fields, aliases), aliases, consts
        )
        if outer is None or not _bound_matches_container(b1, expr, outer[0], outer[1], consts):
            return False
        inner = _split_container_type(outer[2], aliases, consts)
        if inner is None or not _bound_matches_container(b2, f"{expr}[{v1}]", inner[0], inner[1], consts):
            return False
        return _matches_full_int_type_bound(body, f"{expr}[{v1}][{v2}]", inner[2])
    return False


def _is_trivial_requires_clause(
    clause: str,
    param_types: dict[str, str],
    struct_fields: dict[str, dict[str, str]],
    aliases: dict[str, str],
    consts: dict[str, int],
) -> bool:
    c = _strip_outer_parens(clause)
    if c == "true":
        return True
    # Strict parameter/field permission: acc(p[, perm]) or acc(&p[.f...][, perm]) with no indexing.
    # Dereferencing a pointer field acc(st.Ptr) without '&' requires st.Ptr != nil and is non-trivial.
    m_acc = re.fullmatch(r"acc\((&?)([A-Za-z0-9_.]+)(?:\s*,\s*(?:write|\d+/\d+))?\)", c)
    if m_acc:
        amp, expr = m_acc.group(1), m_acc.group(2)
        if expr.split(".", 1)[0] not in param_types:
            return False
        if "." in expr and not amp:
            ft = _resolve_expr_type(expr, param_types, struct_fields, aliases)
            if ft is None or ft.startswith("*"):
                return False
        return True
    if c.startswith("forall"):
        return _is_trivial_forall_clause(c, param_types, struct_fields, aliases, consts)
    # Go slice/array builtin length/capacity invariants.
    if re.fullmatch(
        r"(?:0\s*<=\s*(?:len|cap)\([A-Za-z0-9_.]+\)|(?:len|cap)\([A-Za-z0-9_.]+\)\s*>=\s*0|"
        r"len\(([A-Za-z0-9_.]+)\)\s*<=\s*cap\(\1\)|cap\(([A-Za-z0-9_.]+)\)\s*>=\s*len\(\1\))",
        c,
    ):
        return True
    # Unsigned integer lower bound: 0 <= u or u >= 0 (only when Go type is unsigned).
    m_lo = re.fullmatch(
        r"(?:0|(?:u?int(?:8|16|32|64)?|byte)\(0\))\s*<=\s*([A-Za-z0-9_.]+)", c
    ) or re.fullmatch(
        r"([A-Za-z0-9_.]+)\s*>=\s*(?:0|(?:u?int(?:8|16|32|64)?|byte)\(0\))", c
    )
    if m_lo:
        t = _resolve_expr_type(m_lo.group(1), param_types, struct_fields, aliases)
        if t in UNSIGNED_TYPES:
            return True
    # Fixed-width unsigned integer full-type upper bound: u <= MAX(type).
    m_hi = re.fullmatch(r"([A-Za-z0-9_.]+)\s*<=\s*([0-9]+)", c)
    if m_hi:
        t = _resolve_expr_type(m_hi.group(1), param_types, struct_fields, aliases)
        if t in UNSIGNED_TYPE_MAX and int(m_hi.group(2)) == UNSIGNED_TYPE_MAX[t]:
            return True
    return False


def _expr_to_param_field(
    expr: str, param_index: dict[str, int]
) -> tuple[int, str] | None:
    s = expr.strip()
    if "." not in s:
        if s in param_index:
            return param_index[s], ""
        return None
    base, field = s.split(".", 1)
    if base in param_index and "." not in field:
        return param_index[base], field
    return None


def _precond_int(pc: dict[str, Any], *keys: str) -> int | None:
    for k in keys:
        if isinstance(pc.get(k), int):
            return pc[k]
    return None


def _match_len_cmp(
    c: str, left_op: str, right_op: str, param_index: dict[str, int]
) -> tuple[tuple[int, str], int] | None:
    m = re.fullmatch(rf"len\(([A-Za-z0-9_.]+)\)\s*{re.escape(left_op)}\s*([A-Za-z0-9_()]+)", c)
    if m:
        pf = _expr_to_param_field(m.group(1), param_index)
        val = _parse_int_lit(m.group(2))
        return (pf, val) if (pf and val is not None) else None
    m = re.fullmatch(rf"([A-Za-z0-9_()]+)\s*{re.escape(right_op)}\s*len\(([A-Za-z0-9_.]+)\)", c)
    if m:
        val = _parse_int_lit(m.group(1))
        pf = _expr_to_param_field(m.group(2), param_index)
        return (pf, val) if (pf and val is not None) else None
    return None


def _is_scalar_bound_covered(
    c: str,
    param_index: dict[str, int],
    preconds: list[dict[str, Any]],
) -> bool:
    specs = (
        (r"([A-Za-z0-9_()+-]+)\s*<=\s*([A-Za-z0-9_.]+)", False, False, True),
        (r"([A-Za-z0-9_.]+)\s*>=\s*([A-Za-z0-9_()+-]+)", True, False, True),
        (r"([A-Za-z0-9_()+-]+)\s*<\s*([A-Za-z0-9_.]+)", False, True, True),
        (r"([A-Za-z0-9_.]+)\s*>\s*([A-Za-z0-9_()+-]+)", True, True, True),
        (r"([A-Za-z0-9_.]+)\s*<=\s*([A-Za-z0-9_()+-]+)", False, False, False),
        (r"([A-Za-z0-9_()+-]+)\s*>=\s*([A-Za-z0-9_.]+)", True, False, False),
        (r"([A-Za-z0-9_.]+)\s*<\s*([A-Za-z0-9_()+-]+)", False, True, False),
        (r"([A-Za-z0-9_()+-]+)\s*>\s*([A-Za-z0-9_.]+)", True, True, False),
    )
    for pat, swap, strict, is_lower in specs:
        mr = re.fullmatch(pat, c)
        if not mr:
            continue
        if is_lower:
            val_s, expr_s = (mr.group(2), mr.group(1)) if swap else (mr.group(1), mr.group(2))
        else:
            expr_s, val_s = (mr.group(2), mr.group(1)) if swap else (mr.group(1), mr.group(2))
        val = _parse_int_lit(val_s)
        pf = _expr_to_param_field(expr_s, param_index)
        if not pf or val is None:
            continue
        need = (val + 1 if strict else val) if is_lower else (val - 1 if strict else val)
        for pc in preconds:
            if pc.get("param") != pf[0] or pc.get("field", "") != pf[1]:
                continue
            if pc["kind"] == "scalar_range":
                bound = _precond_int(pc, "min" if is_lower else "max")
                if bound is not None and ((bound >= need) if is_lower else (bound <= need)):
                    return True
            elif pc["kind"] == "scalar_enum":
                vals = pc.get("values")
                if isinstance(vals, list) and vals and all(
                    (v >= need) if is_lower else (v <= need) for v in vals
                ):
                    return True
    return False


def _is_covered_by_caller_preconds(
    clause: str,
    param_index: dict[str, int],
    preconds: list[dict[str, Any]],
) -> bool:
    c = _strip_outer_parens(clause)
    # len(x) <= N / N >= len(x)
    hit = _match_len_cmp(c, "<=", ">=", param_index)
    if hit:
        pf, val = hit
        for pc in preconds:
            if pc.get("param") == pf[0] and pc.get("field", "") == pf[1]:
                if pc["kind"] == "len_le":
                    mx = _precond_int(pc, "max", "len", "value", "n")
                    if mx is not None and mx <= val:
                        return True
                elif pc["kind"] == "len_eq":
                    ex = _precond_int(pc, "len", "value", "n")
                    if ex is not None and ex <= val:
                        return True
    # len(x) >= N / N <= len(x)
    hit = _match_len_cmp(c, ">=", "<=", param_index)
    if hit:
        pf, val = hit
        for pc in preconds:
            if pc.get("param") == pf[0] and pc.get("field", "") == pf[1]:
                if pc["kind"] == "len_ge":
                    mn = _precond_int(pc, "min", "len", "value", "n")
                    if mn is not None and mn >= val:
                        return True
                elif pc["kind"] == "len_eq":
                    ex = _precond_int(pc, "len", "value", "n")
                    if ex is not None and ex >= val:
                        return True
    # len(x) == N / N == len(x)
    hit = _match_len_cmp(c, "==", "==", param_index)
    if hit:
        pf, val = hit
        for pc in preconds:
            if pc["kind"] == "len_eq" and pc.get("param") == pf[0] and pc.get("field", "") == pf[1]:
                if _precond_int(pc, "len", "value", "n") == val:
                    return True
    # len(x) == len(y)
    m = re.fullmatch(r"len\(([A-Za-z0-9_]+)\)\s*==\s*len\(([A-Za-z0-9_]+)\)", c)
    if m and m.group(1) in param_index and m.group(2) in param_index:
        p1, p2 = param_index[m.group(1)], param_index[m.group(2)]
        for pc in preconds:
            if pc["kind"] == "len_eq_param" and {pc.get("param"), pc.get("other")} == {p1, p2}:
                return True
    # x != nil or pointer-field permission acc(p.Field[, perm])
    m = re.fullmatch(r"([A-Za-z0-9_.]+)\s*!=\s*nil", c) or re.fullmatch(
        r"acc\(([A-Za-z0-9_]+\.[A-Za-z0-9_]+)(?:\s*,\s*(?:write|\d+/\d+))?\)", c
    )
    if m:
        pf = _expr_to_param_field(m.group(1), param_index)
        if pf:
            for pc in preconds:
                if pc["kind"] == "non_nil" and pc.get("param") == pf[0] and pc.get("field", "") == pf[1]:
                    return True
    # Scalar enum disjunction: x == v1 || x == v2 || ...
    if "||" in c:
        disj = [_strip_outer_parens(p) for p in c.split("||")]
        enum_pf: tuple[int, str] | None = None
        enum_vals: set[int] = set()
        valid_disj = True
        for d in disj:
            md = re.fullmatch(r"([A-Za-z0-9_.]+)\s*==\s*([A-Za-z0-9_()+-]+)", d)
            if not md:
                valid_disj = False
                break
            pf = _expr_to_param_field(md.group(1), param_index)
            val = _parse_int_lit(md.group(2))
            if not pf or val is None or (enum_pf is not None and enum_pf != pf):
                valid_disj = False
                break
            enum_pf = pf
            enum_vals.add(val)
        if valid_disj and enum_pf is not None:
            for pc in preconds:
                if pc["kind"] == "scalar_enum" and pc.get("param") == enum_pf[0] and pc.get("field", "") == enum_pf[1]:
                    vals = pc.get("values")
                    if isinstance(vals, list) and vals and set(vals).issubset(enum_vals):
                        return True
    return _is_scalar_bound_covered(c, param_index, preconds)


def validate_entrypoint_requires(
    root: Path,
    target: dict[str, Any],
    gobra_funcs: dict[str, dict[str, Any]],
    type_cache: dict[Path, tuple[dict[str, dict[str, str]], dict[str, str], dict[str, int]]],
) -> None:
    """Rule 2: reject any non-trivial requires clause not covered by Go type bounds or caller_preconds."""
    tid = target["id"]
    pkg_rel = target["pkg"].removeprefix(MODULE_PATH).lstrip("/")
    pkg_dir = root / pkg_rel if pkg_rel else root
    struct_fields, aliases, consts = _collect_pkg_type_info(pkg_dir, type_cache)
    for ep in target.get("entrypoints") or []:
        ep_key = ep["symbol"].removeprefix(target["pkg"] + ".")
        fn = gobra_funcs.get(ep_key)
        if fn is None:
            fn = gobra_funcs.get(ep["symbol"].rsplit(".", 1)[-1])
        if fn is None:
            raise SystemExit(
                f"entrypoint {ep['symbol']} in target {tid} could not be parsed for requires validation"
            )
        param_types = {pn: pt for pn, pt in fn["params"]}
        param_index = {pn: idx for idx, (pn, _) in enumerate(fn["params"])}
        preconds = ep.get("caller_preconds") or []
        for req_line in fn["requires_lines"]:
            for clause in _split_top_level_and(req_line):
                if _is_trivial_requires_clause(clause, param_types, struct_fields, aliases, consts):
                    continue
                if _is_covered_by_caller_preconds(clause, param_index, preconds):
                    continue
                raise SystemExit(
                    f"entrypoint {ep['symbol']} in target {tid} ({fn['file']}:{fn['line']}) "
                    f"has uncovered non-trivial requires clause: {clause!r}"
                )


def _extract_imports_for_pkg(clean_src: str, target_pkg: str) -> list[str]:
    """Return local identifier aliases under which comment-stripped clean_src imports target_pkg."""
    aliases: list[str] = []
    default_alias = target_pkg.rsplit("/", 1)[-1]
    for m in re.finditer(
        r'(?:^|[\n;(])\s*(?:import\s+(?:\(\s*)?)?(?:([A-Za-z0-9_.]+)\s+)?"([^"]+)"', clean_src
    ):
        alias, imp_path = m.group(1), m.group(2)
        if imp_path != target_pkg or alias == "_":
            continue
        aliases.append(alias if alias else default_alias)
    return aliases


def _collect_prod_go_files(root: Path) -> dict[str, str]:
    """Read and cache all non-test production Go files under root."""
    cache: dict[str, str] = {}
    for p in sorted(root.rglob("*.go")):
        if p.name.endswith("_test.go"):
            continue
        parts = set(p.relative_to(root).parts[:-1])
        if parts & SKIP_CALLER_DIRS:
            continue
        cache[p.relative_to(root).as_posix()] = p.read_text(encoding="utf-8")
    return cache


def _mirrored_caller_files(manifest: dict[str, Any], target_files: set[str]) -> set[str]:
    """Return files of other Gobra targets that explicitly mirror at least one file in target_files."""
    allowed: set[str] = set()
    for other in manifest["targets"]:
        for mirror in other.get("mirrors") or []:
            if set(mirror.get("sources") or []) & target_files:
                allowed.update(other.get("files") or [])
    return allowed


def _is_same_pkg_func_ref(line: str, name: str, is_method: bool) -> bool:
    if is_method:
        if re.match(rf"^\s*func\s+\([^)]+\)\s+{re.escape(name)}\s*\(", line):
            return False
        return bool(re.search(rf"\.{re.escape(name)}\s*\(", line))
    if re.match(rf"^\s*func\s+{re.escape(name)}\s*\(", line):
        return False
    # Match direct call or function-value use (call, assignment RHS, argument, composite literal, return).
    if re.search(rf"(?<![.\w]){re.escape(name)}\s*\(", line):
        return True
    return bool(
        re.search(
            rf"(?:(?:=|:=|,|\(|\{{|:|return)\s*{re.escape(name)}(?![\w(]))",
            line,
        )
    )


def validate_unregistered_gobra_calls(
    root: Path,
    manifest: dict[str, Any],
    funcs_by_target: dict[str, dict[str, dict[str, Any]]],
) -> None:
    """Rule 1: block unverified production callers from invoking unregistered non-total Gobra functions."""
    prod_sources = _collect_prod_go_files(root)
    comment_stripped_cache = {
        rel: _strip_go_comments(txt, strip_strings=False)
        for rel, txt in prod_sources.items()
    }
    stripped_cache = {
        rel: _strip_go_comments(txt, strip_strings=True)
        for rel, txt in prod_sources.items()
    }
    for t in manifest["targets"]:
        tid = t["id"]
        pkg = t["pkg"]
        pkg_rel = pkg.removeprefix(MODULE_PATH).lstrip("/")
        own_files = set(t.get("files") or [])
        exempt_files = own_files | _mirrored_caller_files(manifest, own_files)
        registered = {ep["symbol"] for ep in (t.get("entrypoints") or [])}
        unreg = [
            fn
            for key, fn in funcs_by_target[tid].items()
            if (not fn["is_pure"] or fn["requires_lines"])
            and f"{pkg}.{key}" not in registered
        ]
        if not unreg:
            continue
        same_pkg_files = [
            rel
            for rel in prod_sources
            if rel not in exempt_files
            and (rel.rsplit("/", 1)[0] if "/" in rel else "") == pkg_rel
        ]
        for fn in unreg:
            name = fn["name"]
            full_sym = f"{pkg}.{fn['key']}"
            for rel in same_pkg_files:
                for lno, line in enumerate(stripped_cache[rel].splitlines(), 1):
                    if _is_same_pkg_func_ref(line, name, fn["is_method"]):
                        raise SystemExit(
                            f"unregistered Gobra entrypoint {full_sym} (target {tid}) "
                            f"referenced from unverified file {rel}:{lno}"
                        )
            if name[0].isupper():
                for rel, clean_src in comment_stripped_cache.items():
                    if rel in exempt_files or rel in same_pkg_files:
                        continue
                    aliases = _extract_imports_for_pkg(clean_src, pkg)
                    if not aliases:
                        continue
                    code_lines = stripped_cache[rel].splitlines()
                    if fn["is_method"]:
                        mpat = re.compile(rf"\.{re.escape(name)}\s*\(")
                        for lno, line in enumerate(code_lines, 1):
                            if mpat.search(line) and not re.match(
                                rf"^\s*func\s+\([^)]+\)\s+{re.escape(name)}\s*\(", line
                            ):
                                raise SystemExit(
                                    f"unregistered exported Gobra method {full_sym} (target {tid}) "
                                    f"called from unverified file {rel}:{lno}"
                                )
                        continue
                    for alias in aliases:
                        xpat = (
                            re.compile(rf"(?<![.\w]){re.escape(name)}(?![\w])")
                            if alias == "."
                            else re.compile(rf"\b{re.escape(alias)}\.{re.escape(name)}(?![\w])")
                        )
                        for lno, line in enumerate(code_lines, 1):
                            if xpat.search(line):
                                raise SystemExit(
                                    f"unregistered exported Gobra entrypoint {full_sym} (target {tid}) "
                                    f"referenced from unverified file {rel}:{lno}"
                                )


def validate_all_targets(root: Path, manifest: dict[str, Any], check_manifest_sync: bool) -> None:
    funcs_by_target: dict[str, dict[str, dict[str, Any]]] = {}
    type_cache: dict[Path, tuple[dict[str, dict[str, str]], dict[str, str], dict[str, int]]] = {}
    for t in manifest["targets"]:
        tid = t["id"]
        files = t.get("files") or []
        if not files:
            raise SystemExit(f"target {tid} has empty files list")
        total_fns = 0
        total_loops = 0
        defined_syms: set[str] = set()
        for f in files:
            fc, lc, syms = validate_go_file(root, f)
            total_fns += fc
            total_loops += lc
            defined_syms |= syms
        min_fns = t.get("min_funcs", 1)
        min_loops = t.get("min_loops", 0)
        if total_fns < min_fns:
            raise SystemExit(
                f"target {tid}: unexpectedly low function count ({total_fns} < {min_fns})"
            )
        if total_loops < min_loops:
            raise SystemExit(
                f"target {tid}: unexpectedly low loop count ({total_loops} < {min_loops})"
            )
        req_syms = t.get("required_core_symbols")
        if not isinstance(req_syms, list) or not req_syms:
            raise SystemExit(f"target {tid} must declare non-empty required_core_symbols")
        for sym in req_syms:
            if sym not in defined_syms:
                raise SystemExit(
                    f"target {tid} missing required core symbol {sym!r} (found: {sorted(defined_syms)[:12]})"
                )
        for stub in t.get("stubs") or []:
            validate_stub_file(root, stub)
        for mirror in t.get("mirrors") or []:
            verify_gobra_mirror(root, mirror["stub"], mirror["sources"])
        gobra_funcs = _extract_target_gobra_funcs(root, files)
        funcs_by_target[tid] = gobra_funcs
        alias_info = _extract_entrypoint_aliasing(gobra_funcs)
        for ep in t.get("entrypoints") or []:
            validate_entrypoint(tid, ep)
            ep_key = ep["symbol"].removeprefix(t["pkg"] + ".")
            if ep_key not in alias_info:
                ep_key = ep["symbol"].rsplit(".", 1)[-1]
            if ep_key not in alias_info:
                raise SystemExit(
                    f"entrypoint {ep['symbol']} in target {tid} does not match any verified Go function in {files}"
                )
            need_nn, need_dj = alias_info[ep_key]
            have_nn = {
                pc["param"]
                for pc in ep["caller_preconds"]
                if pc["kind"] == "non_nil" and "field" not in pc
            }
            have_dj = {
                (min(pc["params"][0], pc["params"][1]), max(pc["params"][0], pc["params"][1]))
                for pc in ep["caller_preconds"]
                if pc["kind"] == "disjoint"
            }
            miss_nn = [p for p in need_nn if p not in have_nn]
            miss_dj = [p for p in need_dj if p not in have_dj]
            if miss_nn:
                raise SystemExit(
                    f"entrypoint {ep['symbol']} in target {tid} missing non_nil caller_preconds for params {miss_nn}"
                )
            if miss_dj:
                raise SystemExit(
                    f"entrypoint {ep['symbol']} in target {tid} missing disjoint caller_preconds for param pairs {miss_dj}"
                )
        validate_entrypoint_requires(root, t, gobra_funcs, type_cache)

    validate_unregistered_gobra_calls(root, manifest, funcs_by_target)

    if check_manifest_sync:
        manifest_path = root / "verify" / "gobra" / "manifest.json"
        expected_text = json.dumps(manifest, indent=2) + "\n"
        if not manifest_path.is_file():
            raise SystemExit(
                "missing verify/gobra/manifest.json (run verify/gobra/run_gobra.sh --emit-manifest)"
            )
        actual_text = manifest_path.read_text(encoding="utf-8")
        if actual_text != expected_text:
            raise SystemExit(
                "verify/gobra/manifest.json is out of sync with verify/gobra/shards/*.json (run verify/gobra/run_gobra.sh --emit-manifest)"
            )


def target_content_hash(root: Path, t: dict[str, Any], extra_salt: str) -> str:
    h = hashlib.sha256()
    h.update(extra_salt.encode("utf-8"))
    h.update(b"\0")
    h.update(json.dumps(t, sort_keys=True).encode("utf-8"))
    paths: set[str] = (
        set(t.get("files") or [])
        | set(t.get("stubs") or [])
        | {"verify/gobra/run_gobra.sh", "verify/gobra/validate_and_merge.py"}
    )
    for mirror in t.get("mirrors") or []:
        paths.add(mirror["stub"])
        paths.update(mirror.get("sources") or [])
    for inc in t.get("include_dirs") or []:
        inc_p = root / inc
        if inc_p.is_dir():
            for g in sorted(inc_p.rglob("*.gobra")):
                paths.add(g.relative_to(root).as_posix())
            for gm in sorted(inc_p.rglob("go.mod")):
                paths.add(gm.relative_to(root).as_posix())
    for rel in sorted(paths):
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update((root / rel).read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", required=True)
    ap.add_argument("--shard", default="all", choices=("all", *SHARD_NAMES))
    ap.add_argument("--emit-manifest", action="store_true")
    ap.add_argument("--list-targets", action="store_true")
    ap.add_argument("--cache-salt", default="")
    args = ap.parse_args()

    root = Path(args.root).resolve()
    manifest = build_merged_manifest(root)

    if args.emit_manifest:
        validate_repo_invariants(root)
        validate_all_targets(root, manifest, check_manifest_sync=False)
        out_path = root / "verify" / "gobra" / "manifest.json"
        out_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        print(
            f"gobra: emitted {out_path.relative_to(root)} ({len(manifest['targets'])} targets across {len(SHARD_NAMES)} shards)"
        )
        return 0

    if args.list_targets:
        selected = [
            t
            for t in manifest["targets"]
            if args.shard == "all" or t["shard"] == args.shard
        ]
        for t in selected:
            out = dict(t)
            out["content_hash"] = target_content_hash(root, t, args.cache_salt)
            print(json.dumps(out))
        return 0

    validate_repo_invariants(root)
    validate_all_targets(root, manifest, check_manifest_sync=True)
    selected = [
        t
        for t in manifest["targets"]
        if args.shard == "all" or t["shard"] == args.shard
    ]
    print(
        f"gobra preflight PASS: validated {len(manifest['targets'])} total targets "
        f"({len(selected)} in shard={args.shard}), all stubs, mirrors, contracts, and loop invariants"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
