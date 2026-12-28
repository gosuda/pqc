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

SHARD_NAMES = ("root", "conservative", "exp")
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
            if raw.startswith("func ") and raw.rstrip().endswith("{"):
                sig = raw.rstrip()[:-1].rstrip()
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
        if s_ln.startswith("//@") and TRUSTED_RE.search(s_ln[3:]):
            raise SystemExit(f"forbidden single-line Gobra trusted/assume/inhale/exhale annotation in {rel}:{line_no}")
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
    for marker in ("go.mod", "conservative/go.mod", "exp/go.mod"):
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
    cons_gobra = (stubs / "conservative/internal/kernels/scalar.gobra").read_text(
        encoding="utf-8"
    )
    for must_have in (
        "ensures -1 <= r && r <= 1",
        "ensures  -2295 <= r && r <= 2295",
        "ensures  r < 17669",
        "requires acc(dst) && acc(src) && dst != src",
    ):
        if must_have not in export_p2 or must_have not in cons_gobra:
            raise SystemExit(
                f"ExportPhase2.lean / conservative scalar.gobra missing bound {must_have!r}"
            )

    # Check ExportBitopsRoot.lean and ExportBitopsCons.lean sync with generated SMT and Gobra stubs.
    export_br = (root / "spec/lean4/Spec/ExportBitopsRoot.lean").read_text(encoding="utf-8")
    for stub_rel, must_have in (
        ("spec/generated/root_bitops.smt2", "spec_subtle_is_zero_u8"),
        ("spec/generated/root_bitops.smt2", "spec_mlkem_unpack11_pair3"),
        ("spec/generated/root_bitops.smt2", "spec_mldsa_unpack_z20_lane1"),
        ("verify/gobra/stubs/internal/subtleext/scalar_leaves.gobra", "pure func SelectMaskU8(cond uint8) (res uint8)"),
        ("verify/gobra/stubs/kem/mlkem/bitpack_leaves.gobra", "pure func unpack11Pair3(b8, b9, b10 uint8) (packed uint32)"),
        ("verify/gobra/stubs/sign/mldsa/pack_leaves.gobra", "pure func unpackZ20Lane1(b2, b3, b4 uint8) (val uint32)"),
    ):
        stxt = (root / stub_rel).read_text(encoding="utf-8")
        if must_have not in export_br or must_have not in stxt:
            raise SystemExit(f"ExportBitopsRoot.lean / {stub_rel} missing synced decl {must_have!r}")

    export_bc = (root / "spec/lean4/Spec/ExportBitopsCons.lean").read_text(encoding="utf-8")
    for stub_rel, must_have in (
        ("spec/generated/cons_bitops.smt2", "spec_cons_subtle_is_zero_u8"),
        ("spec/generated/cons_bitops.smt2", "spec_cons_subtle_to_i8"),
        ("verify/gobra/stubs/conservative/internal/subtleext/scalar_leaves.gobra", "pure func SelectMaskU8(cond uint8) (res uint8)"),
        ("verify/gobra/stubs/conservative/internal/subtleext/scalar_leaves.gobra", "pure func ToI8(u uint8) (res int8)"),
    ):
        stxt = (root / stub_rel).read_text(encoding="utf-8")
        if must_have not in export_bc or must_have not in stxt:
            raise SystemExit(f"ExportBitopsCons.lean / {stub_rel} missing synced decl {must_have!r}")

    export_be = (root / "spec/lean4/Spec/ExportBitopsExp.lean").read_text(encoding="utf-8")
    for stub_rel, must_have in (
        ("spec/generated/exp_bitops.smt2", "spec_exp_subtle_is_zero_u8"),
        ("spec/generated/exp_bitops.smt2", "spec_exp_subtle_eq_mask_u16"),
        ("verify/gobra/stubs/exp/internal/subtleext/scalar_leaves.gobra", "pure func SelectMaskU8(cond uint8) (res uint8)"),
        ("verify/gobra/stubs/exp/internal/subtleext/scalar_leaves.gobra", "pure func EqMaskU16(a, b uint16) (res uint16)"),
    ):
        stxt = (root / stub_rel).read_text(encoding="utf-8")
        if must_have not in export_be or must_have not in stxt:
            raise SystemExit(f"ExportBitopsExp.lean / {stub_rel} missing synced decl {must_have!r}")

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
        root / "conservative/sign/stateful/internal/statecore/reservation_core.go"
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

    prospective_paths = (
        "internal/slicealias/prospective.go",
        "conservative/internal/slicealias/prospective.go",
        "exp/internal/slicealias/prospective.go",
    )
    prospective_ref = (root / prospective_paths[0]).read_bytes()
    for rel in prospective_paths[1:]:
        if (root / rel).read_bytes() != prospective_ref:
            raise SystemExit(
                f"slicealias prospective.go drift: {rel} differs from {prospective_paths[0]}"
            )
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
    root: Path, files: list[str]
) -> dict[str, tuple[list[int], list[tuple[int, int]]]]:
    out: dict[str, tuple[list[int], list[tuple[int, int]]]] = {}
    for rel in files:
        lines = (root / rel).read_text(encoding="utf-8").splitlines()
        for idx, line in enumerate(lines):
            m = re.match(
                r"^func\s+(?:\(([^)]+)\)\s+)?([A-Za-z0-9_]+)\(([^)]*)\)", line
            )
            if not m:
                continue
            recv, name, pstr = m.group(1), m.group(2), m.group(3)
            k = idx - 1
            while k >= 0 and (lines[k].strip() == "" or lines[k].lstrip().startswith("//")):
                k -= 1
            req = ""
            if k >= 0 and lines[k].strip().endswith("@*/"):
                ek = k
                while k >= 0 and "/*@" not in lines[k]:
                    k -= 1
                if k >= 0:
                    req = "\n".join(
                        ln for ln in lines[k : ek + 1] if ("requires" in ln or "preserves" in ln)
                    )
            params: list[tuple[str, str]] = []
            key = name
            if recv:
                rt = recv.strip().split(None, 1)
                if len(rt) == 2:
                    params.append((rt[0], rt[1]))
                    key = f"({rt[1]}).{name}"
            params.extend(_split_go_params(pstr))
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
            out[name] = (sorted(ptrs & (writes | reads)), pairs)
    return out


def validate_all_targets(root: Path, manifest: dict[str, Any], check_manifest_sync: bool) -> None:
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
        alias_info = _extract_entrypoint_aliasing(root, files)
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
