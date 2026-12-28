#!/usr/bin/env python3
"""Self-test for Layer 3 CryptoLine ELF lifter (go_to_zdsl.py + phase2_scalar_specs.py + simd_lifter.py)
and Layer 0 exported spec/generated/scalar_mvp.cl.

Compiles real linked Linux amd64 and arm64 ELFs (WITHOUT -tags=purego, linking real
Tier C AVX2/NEON assembly leaves), lifts all 47 scalar specs (22 Phase 1 + 1 root Phase 2
+ 24 conservative Phase 2/3 via -overlay) AND all 6 Tier C NTT/INTT/BaseMul/Pointwise
assembly leaves into strict CryptoLine (.cl) syntax, executes ALL 22 spec procs + 47x2
lifted scalar procs + 6x2 lifted SIMD procs with:
  - @type declaration enforcement on first assignment
  - CryptoLine reserved-keyword and identifier/type hygiene linting
  - strict non-wrapping add/sub/mul/shl/shr/vpc overflow/underflow safety checks (matching cv)
  - carry/high-half wrapping semantics for adds/subs/mull
  - evaluation of every assert/assume/rcut/ecut statement and pre/postcondition ebexp & rbexp
  - bit-exact comparison against independent reference oracles
  - negative tests for overflow safety, reserved keywords, instruction mutations, dirty
    vector-register epilogues, unrecognized '?' instructions, vacuous outputs, and x86/arm64 edge cases."""

from __future__ import annotations

import ast
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elf_abi_check  # noqa: E402
import go_to_zdsl as lifter  # noqa: E402
import simd_lifter  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

CL_RESERVED_KEYWORDS = frozenset({
    "proc", "mov", "add", "adds", "adc", "adcs", "sub", "subc", "subb", "subs",
    "sbc", "sbcs", "sbb", "sbbs", "mul", "mull", "mulj", "split", "spl",
    "seteq", "setne", "cmov", "and", "or", "xor", "not", "cast", "vpc", "join",
    "shl", "shls", "shr", "shrs", "sar", "sars", "cshl", "cshls", "cshr", "cshrs",
    "rol", "ror", "neg", "in", "mod", "eqmod", "eq", "true", "false", "bit",
    "const", "var", "assert", "assume", "cut", "ecut", "rcut", "ghost", "nop",
    "call", "inline", "all", "unsliced", "algebra", "range", "prove", "with",
    "precondition", "cuts", "postcondition", "limbs", "ult", "ule", "ugt", "uge",
    "slt", "sle", "sgt", "sge", "uadd", "sadd", "usub", "ssub", "umul", "smul",
    "umod", "smod", "srem", "sq", "umax", "umin", "smax", "smin", "abs",
    "uext", "sext", "concat", "extract", "high", "low",
})

_CL_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_CL_TYPE_RE = re.compile(r"^(?:bit|(?:uint|sint)([1-9][0-9]*))$")


def _lint_cl_proc(cl_text: str, label: str) -> None:
    """Validate CryptoLine identifier hygiene, reserved keywords, and type annotations."""
    header_m = re.search(r"(?m)^proc\s+([A-Za-z0-9_]+)\s*\(([^)]*)\)\s*=", cl_text)
    if not header_m:
        raise AssertionError(f"{label}: missing valid proc header")
    proc_name, params_raw = header_m.group(1), header_m.group(2).strip()
    if proc_name in CL_RESERVED_KEYWORDS or not _CL_IDENT_RE.match(proc_name):
        raise AssertionError(f"{label}: invalid or reserved proc name {proc_name!r}")
    declared: set[str] = set()
    if params_raw:
        for item in params_raw.split(","):
            toks = item.strip().split()
            if len(toks) != 2:
                raise AssertionError(f"{label}: malformed parameter {item!r}")
            ty, pname = toks
            if not _CL_TYPE_RE.match(ty):
                raise AssertionError(f"{label}: invalid parameter type {ty!r}")
            if pname in CL_RESERVED_KEYWORDS or not _CL_IDENT_RE.match(pname):
                raise AssertionError(f"{label}: reserved or invalid param name {pname!r}")
            declared.add(pname)
    pre_blk, body_lines, post_blk = _parse_cl_proc(cl_text)

    def _check_expr_idents(expr_text: str, ctx_stmt: str) -> None:
        cleaned = re.sub(r"@(?:bit|(?:uint|sint)[0-9]+)", "", expr_text)
        cleaned = re.sub(r"(?:<=?|>=?)[us]\b", " ", cleaned)
        for ident in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", cleaned):
            if ident in ("and", "or", "true", "false", "eqmod"):
                continue
            if ident not in declared:
                raise AssertionError(f"{label}: undeclared identifier {ident!r} in {ctx_stmt!r}")

    _check_expr_idents(pre_blk, f"precondition: {pre_blk}")
    for line in body_lines:
        if not line.endswith(";"):
            raise AssertionError(f"{label}: missing trailing ';' in {line!r}")
        stmt = line[:-1].strip()
        if stmt.startswith(("assert ", "assume ", "ecut ", "rcut ", "cut ")):
            rest = stmt.split(" ", 1)[1]
            _check_expr_idents(rest, stmt)
            continue
        toks = stmt.split()
        op = toks[0]
        dst_indices = (1, 2) if op in ("spl", "adds", "subs", "subb", "mull", "shrs", "sars") else (1,)
        for idx in dst_indices:
            if idx >= len(toks):
                raise AssertionError(f"{label}: truncated statement {stmt!r}")
            target = toks[idx]
            if "@" in target:
                vname, ty = target.split("@", 1)
                if not _CL_TYPE_RE.match(ty):
                    raise AssertionError(f"{label}: invalid type {ty!r} in {stmt!r}")
            else:
                vname = target
            if vname in CL_RESERVED_KEYWORDS or not _CL_IDENT_RE.match(vname):
                raise AssertionError(f"{label}: reserved or invalid variable name {vname!r} in {stmt!r}")
            declared.add(vname)
    _check_expr_idents(post_blk, f"postcondition: {post_blk}")


def _s(v: int, bits: int) -> int:
    mask = (1 << bits) - 1
    v &= mask
    return v - (1 << bits) if v >= (1 << (bits - 1)) else v


def _u(v: int, bits: int) -> int:
    return v & ((1 << bits) - 1)


def _check_fits(val: int, ty: str, ctx: str) -> None:
    if ty == "bit":
        if val not in (0, 1):
            raise AssertionError(f"CryptoLine safety overflow in {ctx}: {val} does not fit bit")
        return
    bits = int(ty[4:])
    if ty.startswith("sint"):
        lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
    else:
        lo, hi = 0, (1 << bits) - 1
    if not (lo <= val <= hi):
        raise AssertionError(f"CryptoLine safety overflow in {ctx}: {val} out of {ty} [{lo}, {hi}]")


def _split_top_level(s: str, sep: str) -> list[str]:
    parts: list[str] = []
    depth_p = 0
    depth_b = 0
    start = 0
    i = 0
    n = len(s)
    k = len(sep)
    while i < n:
        ch = s[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p -= 1
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b -= 1
        elif depth_p == 0 and depth_b == 0 and s[i : i + k] == sep:
            parts.append(s[start:i].strip())
            i += k
            start = i
            continue
        i += 1
    parts.append(s[start:].strip())
    return parts


def _strip_outer_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        matched = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    matched = False
                    break
        if matched:
            s = s[1:-1].strip()
        else:
            break
    return s


def _eval_int_expr(expr: str, env: dict[str, tuple[str, int]]) -> int:
    """Evaluate an algebraic integer expression (+, -, *, parentheses, vars, typed/untyped ints)."""
    s = _strip_outer_parens(expr)
    # Split on top-level '+' or binary '-' (right-to-left for left associativity).
    depth = 0
    for i in range(len(s) - 1, -1, -1):
        ch = s[i]
        if ch == ")":
            depth += 1
        elif ch == "(":
            depth -= 1
        elif depth == 0 and ch in ("+", "-"):
            lhs = s[:i].strip()
            rhs = s[i + 1 :].strip()
            if not lhs:
                if ch == "-":
                    return -_eval_int_expr(rhs, env)
                return _eval_int_expr(rhs, env)
            if lhs[-1] in ("+", "-", "*", "("):
                continue
            lv = _eval_int_expr(lhs, env)
            rv = _eval_int_expr(rhs, env)
            return lv + rv if ch == "+" else lv - rv
    # Split on top-level '*'.
    depth = 0
    for i in range(len(s) - 1, -1, -1):
        ch = s[i]
        if ch == ")":
            depth += 1
        elif ch == "(":
            depth -= 1
        elif depth == 0 and ch == "*":
            return _eval_int_expr(s[:i], env) * _eval_int_expr(s[i + 1 :], env)
    if "@" in s:
        val_s, ty = s.split("@", 1)
        val_s = _strip_outer_parens(val_s)
        v = int(val_s, 0)
        bits = 1 if ty == "bit" else int(ty[4:])
        return _s(v, bits) if ty.startswith("sint") else _u(v, bits)
    if re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", s):
        return int(s, 0)
    if s in env:
        return env[s][1]
    raise AssertionError(f"cannot evaluate CryptoLine expr {expr!r}")


def _eval_ebexp(expr: str, env: dict[str, tuple[str, int]]) -> bool:
    s = _strip_outer_parens(expr)
    if s == "true":
        return True
    if s == "false":
        return False
    if s.startswith("and ") and "[" in s and s.endswith("]"):
        inner = s[s.index("[") + 1 : -1].strip()
        return all(_eval_ebexp(p, env) for p in _split_top_level(inner, ",") if p)
    if s.startswith("eqmod "):
        rest = s[len("eqmod ") :].strip()
        # Extract 3 arguments: (e1) (e2) (mod) or (e1) (e2) mod
        args: list[str] = []
        i = 0
        while i < len(rest):
            while i < len(rest) and rest[i].isspace():
                i += 1
            if i >= len(rest):
                break
            if rest[i] == "(":
                depth = 0
                start = i
                while i < len(rest):
                    if rest[i] == "(":
                        depth += 1
                    elif rest[i] == ")":
                        depth -= 1
                        if depth == 0:
                            i += 1
                            break
                    i += 1
                args.append(rest[start:i])
            else:
                start = i
                while i < len(rest) and not rest[i].isspace():
                    i += 1
                args.append(rest[start:i])
        if len(args) != 3:
            raise AssertionError(f"malformed eqmod predicate {s!r}")
        lhs = _eval_int_expr(args[0], env)
        rhs = _eval_int_expr(args[1], env)
        mod = _eval_int_expr(args[2], env)
        return (lhs - rhs) % mod == 0
    eq_parts = _split_top_level(s, "=")
    if len(eq_parts) == 2:
        return _eval_int_expr(eq_parts[0], env) == _eval_int_expr(eq_parts[1], env)
    raise AssertionError(f"unsupported CryptoLine ebexp {expr!r}")


def _eval_rbexp(expr: str, env: dict[str, tuple[str, int]]) -> bool:
    s = _strip_outer_parens(expr)
    if s == "true":
        return True
    if s == "false":
        return False
    for bad_op in (" & ", " >> ", " << "):
        if bad_op in s:
            raise AssertionError(f"invalid C-style operator {bad_op!r} inside CryptoLine rbexp: {s!r}")
    if s.startswith("and ") and "[" in s and s.endswith("]"):
        inner = s[s.index("[") + 1 : -1].strip()
        return all(_eval_rbexp(p, env) for p in _split_top_level(inner, ",") if p)
    if s.startswith("or ") and "[" in s and s.endswith("]"):
        inner = s[s.index("[") + 1 : -1].strip()
        return any(_eval_rbexp(p, env) for p in _split_top_level(inner, ",") if p)
    for op in ("<=s", "<s", "<=u", "<u", "="):
        parts = _split_top_level(s, op)
        if len(parts) == 2:
            lv = _eval_int_expr(parts[0], env)
            rv = _eval_int_expr(parts[1], env)
            if op in ("<=s", "<=u"):
                return lv <= rv
            if op in ("<s", "<u"):
                return lv < rv
            return lv == rv
    raise AssertionError(f"unsupported CryptoLine rbexp {expr!r}")


def _eval_bexp_pair(pair_text: str, env: dict[str, tuple[str, int]], label: str) -> None:
    parts = _split_top_level(pair_text, "&&")
    if len(parts) != 2:
        raise AssertionError(f"expected 'ebexp && rbexp' in {label}, got {pair_text!r}")
    if not _eval_ebexp(parts[0], env):
        raise AssertionError(f"CryptoLine {label} ebexp failed: {parts[0][:240]}")
    if not _eval_rbexp(parts[1], env):
        raise AssertionError(f"CryptoLine {label} rbexp failed: {parts[1][:240]}")


def _parse_cl_proc(cl_text: str) -> tuple[str, list[str], str]:
    """Split a single CryptoLine proc into (pre_block, body_lines, post_block)."""
    lines = cl_text.splitlines()
    blocks: list[str] = []
    body: list[str] = []
    state = "head"
    cur_block: list[str] = []
    for raw in lines:
        s = raw.strip()
        if not s or s.startswith("(*"):
            continue
        if state == "head":
            if s == "{":
                state = "pre"
                cur_block = []
        elif state == "pre":
            if s == "}":
                blocks.append(" ".join(cur_block))
                state = "body"
            else:
                cur_block.append(s)
        elif state == "body":
            if s == "{":
                state = "post"
                cur_block = []
            else:
                body.append(s)
        elif state == "post":
            if s == "}":
                blocks.append(" ".join(cur_block))
                break
            cur_block.append(s)
    if len(blocks) != 2:
        raise AssertionError("malformed CryptoLine proc: missing pre/post blocks")
    return blocks[0], body, blocks[1]


def _split_cl_procs(cl_file_text: str) -> dict[str, str]:
    procs: dict[str, str] = {}
    cur_name = ""
    cur_lines: list[str] = []
    for raw in cl_file_text.splitlines():
        m = re.match(r"^proc\s+([A-Za-z0-9_]+)\s*\(", raw.strip())
        if m:
            if cur_name:
                procs[cur_name] = "\n".join(cur_lines) + "\n"
            cur_name = m.group(1)
            cur_lines = [raw]
        elif cur_name:
            cur_lines.append(raw)
    if cur_name:
        procs[cur_name] = "\n".join(cur_lines) + "\n"
    return procs


def _eval_cl_env(
    cl_text: str, inputs: dict[str, tuple[str, int]], check_spec: bool = True
) -> dict[str, tuple[str, int]]:
    """Strictly execute CryptoLine DSL statements, checking @type declarations,
    non-wrapping add/sub/mul overflow safety, assert/assume, and pre/postconditions."""
    pre_blk, body_lines, post_blk = _parse_cl_proc(cl_text)
    env: dict[str, tuple[str, int]] = {}
    for k, (ty, val) in inputs.items():
        bits = int(ty[4:])
        env[k] = (ty, _s(val, bits) if ty.startswith("sint") else _u(val, bits))

    if check_spec:
        _eval_bexp_pair(pre_blk, env, "precondition")

    def read(tok: str) -> tuple[str, int]:
        if "@" in tok:
            val_s, ty = tok.split("@", 1)
            val_s = val_s.strip("()")
            bits = 1 if ty == "bit" else int(ty[4:])
            v = int(val_s, 0)
            return (ty, _s(v, bits) if ty.startswith("sint") else _u(v, bits))
        return env[tok]

    def target_type(target: str) -> tuple[str, str]:
        if "@" in target:
            name, ty = target.split("@", 1)
            return name, ty
        if target not in env:
            raise AssertionError(f"CryptoLine syntax error: untyped first assignment to {target!r}")
        return target, env[target][0]

    def store(target: str, val: int, strict: bool = False, ctx: str = "") -> None:
        name, ty = target_type(target)
        if strict:
            _check_fits(val, ty, ctx)
        bits = 1 if ty == "bit" else int(ty[4:])
        env[name] = (ty, _s(val, bits) if ty.startswith("sint") else _u(val, bits))

    for line in body_lines:
        if not line.endswith(";"):
            raise AssertionError(f"malformed CryptoLine statement: {line!r}")
        stmt = line[:-1].strip()
        if stmt.startswith("assert "):
            _eval_bexp_pair(stmt[len("assert ") :], env, "assert")
            continue
        if stmt.startswith("assume "):
            _eval_bexp_pair(stmt[len("assume ") :], env, "assume")
            continue
        if stmt.startswith(("ecut ", "rcut ", "cut ")):
            kind, rest = stmt.split(" ", 1)
            if kind == "ecut":
                if not _eval_ebexp(rest, env):
                    raise AssertionError(f"CryptoLine ecut failed: {rest[:200]}")
            elif kind == "rcut":
                if not _eval_rbexp(rest, env):
                    raise AssertionError(f"CryptoLine rcut failed: {rest[:200]}")
            else:
                _eval_bexp_pair(rest, env, "cut")
            continue

        toks = stmt.split()
        op = toks[0]
        if op == "mov":
            _, v = read(toks[2])
            store(toks[1], v)
        elif op == "vpc":
            _, v = read(toks[2])
            store(toks[1], v, strict=True, ctx=stmt)
        elif op == "cast":
            _, v = read(toks[2])
            store(toks[1], v)
        elif op == "spl":
            ty_s, v = read(toks[3])
            k = int(toks[4])
            src_bits = int(ty_s[4:])
            uv = _u(v, src_bits)
            store(toks[2], uv & ((1 << k) - 1))
            store(toks[1], uv >> k)
        elif op == "join":
            _, hi = read(toks[2])
            ty_lo, lo = read(toks[3])
            lo_bits = int(ty_lo[4:])
            store(toks[1], (hi << lo_bits) | _u(lo, lo_bits))
        elif op == "mulj":
            _, a = read(toks[2])
            _, b = read(toks[3])
            store(toks[1], a * b, strict=True, ctx=stmt)
        elif op == "adds":
            _, a = read(toks[3])
            _, b = read(toks[4])
            _, ty = target_type(toks[2])
            bits = int(ty[4:])
            total = _u(a, bits) + _u(b, bits)
            store(toks[1], (total >> bits) & 1)
            store(toks[2], total & ((1 << bits) - 1))
        elif op == "adc":
            _, a = read(toks[2])
            _, b = read(toks[3])
            _, c = read(toks[4])
            store(toks[1], a + b + (c & 1), strict=True, ctx=stmt)
        elif op in ("subs", "subb"):
            _, a = read(toks[3])
            _, b = read(toks[4])
            _, ty = target_type(toks[2])
            bits = int(ty[4:])
            ua, ub = _u(a, bits), _u(b, bits)
            flag = (1 if ua < ub else 0) if op == "subb" else (1 if ua >= ub else 0)
            store(toks[1], flag)
            store(toks[2], (ua - ub) & ((1 << bits) - 1))
        elif op == "mull":
            _, a = read(toks[3])
            _, b = read(toks[4])
            _, ty = target_type(toks[2])
            bits = int(ty[4:])
            prod = _u(a, bits) * _u(b, bits)
            store(toks[1], (prod >> bits) & ((1 << bits) - 1))
            store(toks[2], prod & ((1 << bits) - 1))
        elif op in ("add", "sub", "mul"):
            _, a = read(toks[2])
            _, b = read(toks[3])
            fn = {"add": a + b, "sub": a - b, "mul": a * b}[op]
            store(toks[1], fn, strict=True, ctx=stmt)
        elif op in ("and", "or", "xor"):
            _, a = read(toks[2])
            _, b = read(toks[3])
            fn = {"and": a & b, "or": a | b, "xor": a ^ b}[op]
            store(toks[1], fn)
        elif op == "not":
            ty1, a = read(toks[2])
            bits = 1 if ty1 == "bit" else int(ty1[4:])
            store(toks[1], (~a) & ((1 << bits) - 1))
        elif op in ("shl", "shr"):
            ty1, a = read(toks[2])
            cnt = int(toks[3])
            bits = int(ty1[4:])
            ua = _u(a, bits)
            if op == "shr" and (ua & ((1 << cnt) - 1)) != 0:
                raise AssertionError(f"CryptoLine safety: non-zero low bits shifted out by shr in {stmt}")
            if op == "shl":
                store(toks[1], ua << cnt, strict=True, ctx=stmt)
            else:
                store(toks[1], ua >> cnt)
        elif op == "shrs":
            ty1, a = read(toks[3])
            cnt = int(toks[4])
            bits = int(ty1[4:])
            _, ty_lo = target_type(toks[2])
            if ty_lo != f"uint{cnt}":
                raise AssertionError(f"CryptoLine type mismatch: shrs discard {ty_lo} != uint{cnt} in {stmt}")
            ua = _u(a, bits)
            store(toks[1], ua >> cnt)
            store(toks[2], ua & ((1 << cnt) - 1))
        elif op == "sars":
            ty1, a = read(toks[3])
            cnt = int(toks[4])
            bits = int(ty1[4:])
            _, ty_lo = target_type(toks[2])
            if ty_lo != f"uint{cnt}":
                raise AssertionError(f"CryptoLine type mismatch: sars discard {ty_lo} != uint{cnt} in {stmt}")
            sa = _s(a, bits)
            store(toks[1], sa >> cnt)
            store(toks[2], sa & ((1 << cnt) - 1))
        elif op == "seteq":
            ty_a, a = read(toks[2])
            ty_b, b = read(toks[3])
            if ty_a != ty_b:
                raise AssertionError(f"CryptoLine type mismatch: seteq {ty_a} vs {ty_b} in {stmt}")
            _, ty_dst = target_type(toks[1])
            if ty_dst != "bit":
                raise AssertionError(f"CryptoLine type mismatch: seteq dst {ty_dst} != bit in {stmt}")
            store(toks[1], 1 if a == b else 0)
        elif op == "cmov":
            ty_c, c = read(toks[2])
            if ty_c != "bit":
                raise AssertionError(f"CryptoLine type mismatch: cmov cond {ty_c} != bit in {stmt}")
            _, a = read(toks[3])
            _, b = read(toks[4])
            store(toks[1], a if (c & 1) else b)
        else:
            raise AssertionError(f"invalid or unhandled CryptoLine op {op!r} in {line!r}")

    if check_spec:
        _eval_bexp_pair(post_blk, env, "postcondition")
    return env


def _eval_cl_proc(cl_text: str, inputs: dict[str, tuple[str, int]], check_spec: bool = True) -> int:
    return _eval_cl_env(cl_text, inputs, check_spec=check_spec)["r"][1]


def _ref_oracles() -> dict[str, tuple[list[tuple[int, ...]], object]]:
    def mont_kem(a: int) -> int:
        t = _s(_s(a, 16) * (-3327), 16)
        return _s((a - t * 3329) >> 16, 16)

    def barrett_kem(a: int) -> int:
        t = (20159 * a + (1 << 25)) >> 26
        return _s(a - t * 3329, 16)

    def canon_kem(a: int) -> int:
        r = barrett_kem(a)
        return r + 3329 if r < 0 else r

    def pack12(t0: int, t1: int) -> int:
        return (t0 & 0xFFF) | ((t1 & 0xFFF) << 12)

    def comp(x: int, d: int) -> int:
        return (((x << (d + 1)) + 3329) // 6658) & ((1 << d) - 1)

    def decomp(y: int, d: int) -> int:
        return (y * 3329 + (1 << (d - 1))) >> d

    def mont_dsa(a: int) -> int:
        t = _s(_s(a, 32) * 58728449, 32)
        return _s((a - t * 8380417) >> 32, 32)

    def red32(a: int) -> int:
        t = _s(a + (1 << 22), 32) >> 23
        return _s(a - t * 8380417, 32)

    def freeze_dsa(a: int) -> int:
        r = red32(a)
        return r + 8380417 if r < 0 else r

    def p2r(a: int) -> int:
        a1 = (a + 4095) >> 13
        a0 = a - (a1 << 13)
        return (a1 << 32) | _u(a0, 32)

    def decomp_dsa(r: int, gamma2: int) -> tuple[int, int]:
        r0 = r % (2 * gamma2)
        if r0 > gamma2:
            r0 -= 2 * gamma2
        if r - r0 == 8380416:
            return 0, r0 - 1
        return (r - r0) // (2 * gamma2), r0

    def decomp_packed(r: int, gamma2: int) -> int:
        r1, r0 = decomp_dsa(r, gamma2)
        return (r1 << 32) | _u(r0, 32)

    def use_hint(h: int, r: int, gamma2: int) -> int:
        m = 8380416 // (2 * gamma2)
        r1, r0 = decomp_dsa(r, gamma2)
        if h == 0:
            return r1
        return (r1 + 1) % m if r0 > 0 else (r1 - 1) % m

    return {
        "MontgomeryReduce": ([(-109084672,), (-1,), (0,), (1,), (3329 * 17,), (109084671,)], mont_kem),
        "BarrettReduce": ([(-32768,), (-3329,), (-1665,), (0,), (1665,), (3329,), (32767,)], barrett_kem),
        "MLKEMCanonicalize": ([(-32768,), (-3329,), (-1,), (0,), (3328,), (3329,), (32767,)], canon_kem),
        "MLKEMPack12Pair": ([(0, 0), (1, 0), (0, 1), (3328, 1665), (3328, 3328)], pack12),
        "Compress1": ([(0,), (832,), (833,), (1664,), (1665,), (2496,), (2497,), (3328,)], lambda x: comp(x, 1)),
        "Decompress1": ([(0,), (1,)], lambda y: decomp(y, 1)),
        "Compress4": ([(0,), (104,), (1664,), (3224,), (3225,), (3328,)], lambda x: comp(x, 4)),
        "Decompress4": ([(0,), (1,), (8,), (15,)], lambda y: decomp(y, 4)),
        "Compress5": ([(0,), (52,), (1664,), (3277,), (3328,)], lambda x: comp(x, 5)),
        "Decompress5": ([(0,), (1,), (16,), (31,)], lambda y: decomp(y, 5)),
        "Compress10": ([(0,), (1,), (1664,), (3327,), (3328,)], lambda x: comp(x, 10)),
        "Decompress10": ([(0,), (1,), (512,), (1023,)], lambda y: decomp(y, 10)),
        "Compress11": ([(0,), (1,), (1664,), (3327,), (3328,)], lambda x: comp(x, 11)),
        "Decompress11": ([(0,), (1,), (1024,), (2047,)], lambda y: decomp(y, 11)),
        "MLDSAMontgomeryReduce": (
            [(-17996808470921216,), (-8380417,), (0,), (1,), (8380417 * 1753,), (17996808470921215,)],
            mont_dsa,
        ),
        "MLDSAReduce32": ([(-2147483648,), (-2143289344,), (-1,), (0,), (8380417,), (2143289343,)], red32),
        "MLDSAFreeze": ([(-2147483648,), (-2143289344,), (-1,), (0,), (8380416,), (2143289343,)], freeze_dsa),
        "MLDSAPower2RoundPacked": ([(0,), (4095,), (4096,), (4097,), (8192,), (8380416,)], p2r),
        "MLDSADecompose95232Packed": (
            [(0,), (95232,), (95233,), (190464,), (8285184,), (8285185,), (8380416,)],
            lambda r: decomp_packed(r, 95232),
        ),
        "MLDSADecompose261888Packed": (
            [(0,), (261888,), (261889,), (523776,), (8118528,), (8118529,), (8380416,)],
            lambda r: decomp_packed(r, 261888),
        ),
        "MLDSAUseHint95232": (
            [(0, 0), (1, 0), (1, 95232), (1, 95233), (1, 8285185), (1, 8380416)],
            lambda h, r: use_hint(h, r, 95232),
        ),
        "MLDSAUseHint261888": (
            [(0, 0), (1, 0), (1, 261888), (1, 261889), (1, 8118529), (1, 8380416)],
            lambda h, r: use_hint(h, r, 261888),
        ),
    }


def _bitrev(n: int, bits: int) -> int:
    out = 0
    for _ in range(bits):
        out = (out << 1) | (n & 1)
        n >>= 1
    return out


def _mlkem_zetas() -> list[int]:
    out = []
    for k in range(128):
        z = (pow(17, _bitrev(k, 7), 3329) * 65536) % 3329
        if z > 1664:
            z -= 3329
        out.append(z)
    return out


def _mldsa_zetas() -> list[int]:
    out = [0]
    for k in range(1, 256):
        z = (pow(1753, _bitrev(k, 8), 8380417) * (1 << 32)) % 8380417
        if z > 8380417 // 2:
            z -= 8380417
        out.append(z)
    return out


def _kem_mont(a: int) -> int:
    t = _s(_s(a, 16) * (-3327), 16)
    return _s((a - t * 3329) >> 16, 16)


def _kem_barrett(a: int) -> int:
    t = (20159 * a + (1 << 25)) >> 26
    return _s(a - t * 3329, 16)


def _dsa_mont(a: int) -> int:
    t = _s(_s(a, 32) * 58728449, 32)
    return _s((a - t * 8380417) >> 32, 32)


def _ref_mlkem_ntt(f0: list[int]) -> list[int]:
    f = list(f0)
    z = _mlkem_zetas()
    length, k = 128, 1
    while length >= 2:
        for start in range(0, 256, 2 * length):
            zeta = z[k]
            k += 1
            for j in range(start, start + length):
                t = _kem_mont(zeta * f[j + length])
                f[j + length] = _s(f[j] - t, 16)
                f[j] = _s(f[j] + t, 16)
        length >>= 1
    return [_kem_barrett(x) for x in f]


def _ref_mlkem_intt(f0: list[int]) -> list[int]:
    f = list(f0)
    z = _mlkem_zetas()
    length, k = 2, 127
    while length <= 128:
        for start in range(0, 256, 2 * length):
            zeta = z[k]
            k -= 1
            for j in range(start, start + length):
                t = f[j]
                f[j] = _kem_barrett(_s(t + f[j + length], 16))
                f[j + length] = _kem_mont(zeta * (f[j + length] - t))
        length <<= 1
    return [_kem_mont(1441 * x) for x in f]


def _ref_mlkem_basemul(acc0: list[int], a: list[int], b: list[int]) -> list[int]:
    acc = list(acc0)
    zs = _mlkem_zetas()
    for i in range(64):
        z = zs[64 + i]
        j0, j1, j2, j3 = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        r0 = _s(_kem_mont(_kem_mont(a[j1] * b[j1]) * z) + _kem_mont(a[j0] * b[j0]), 16)
        r1 = _s(_kem_mont(a[j0] * b[j1]) + _kem_mont(a[j1] * b[j0]), 16)
        acc[j0] = _kem_barrett(_s(acc[j0] + r0, 16))
        acc[j1] = _kem_barrett(_s(acc[j1] + r1, 16))
        r2 = _s(_kem_mont(_kem_mont(a[j3] * b[j3]) * (-z)) + _kem_mont(a[j2] * b[j2]), 16)
        r3 = _s(_kem_mont(a[j2] * b[j3]) + _kem_mont(a[j3] * b[j2]), 16)
        acc[j2] = _kem_barrett(_s(acc[j2] + r2, 16))
        acc[j3] = _kem_barrett(_s(acc[j3] + r3, 16))
    return acc


def _ref_mldsa_ntt(f0: list[int]) -> list[int]:
    f = list(f0)
    z = _mldsa_zetas()
    length, k = 128, 1
    while length >= 1:
        for start in range(0, 256, 2 * length):
            zeta = z[k]
            k += 1
            for j in range(start, start + length):
                t = _dsa_mont(zeta * f[j + length])
                f[j + length] = _s(f[j] - t, 32)
                f[j] = _s(f[j] + t, 32)
        length >>= 1
    return f


def _ref_mldsa_intt(f0: list[int]) -> list[int]:
    f = list(f0)
    z = _mldsa_zetas()
    length, k = 1, 255
    while length <= 128:
        for start in range(0, 256, 2 * length):
            zeta = -z[k]
            k -= 1
            for j in range(start, start + length):
                t = f[j]
                f[j] = _s(t + f[j + length], 32)
                f[j + length] = _dsa_mont(zeta * _s(t - f[j + length], 32))
        length <<= 1
    return [_dsa_mont(41978 * x) for x in f]


def _ref_mldsa_pointwise(dst0: list[int], a: list[int], b: list[int]) -> list[int]:
    return [_s(dst0[i] + _dsa_mont(a[i] * b[i]), 32) for i in range(256)]


def _test_negative_and_x86_edge_cases() -> None:
    bad_cases = [
        ("amd64", [lifter.Insn("0", "f7f9", "IDIVL", "CX")], "division"),
        ("arm64", [lifter.Insn("0", "9ac10c00", "SDIV", "R1, R0, R0")], "division"),
        ("amd64", [lifter.Insn("0", "e800000000", "CALL", "runtime.morestack_noctxt(SB)")], "morestack"),
        ("arm64", [lifter.Insn("0", "d61f0000", "BR", "R0")], "indirect branch"),
        ("amd64", [lifter.Insn("0", "0f0b", "UD2", "")], "unknown opcode"),
    ]
    for arch, insns, label in bad_cases:
        try:
            lifter.emit_zdsl("gosuda.org/pqc/internal/kernels.BarrettReduce", arch, insns)
        except ValueError:
            continue
        raise AssertionError(f"lifter failed to reject {label} on {arch}")

    # Test strict overflow safety rejects unsigned underflow in non-wrapping sub.
    underflow_cl = (
        "proc u (uint64 a) =\n{\n  true && true\n}\n"
        "  sub r@uint64 0@uint64 a;\n"
        "{\n  true && true\n}\n"
    )
    try:
        _eval_cl_proc(underflow_cl, {"a": ("uint64", 1)})
        raise AssertionError("strict evaluator failed to reject uint64 sub underflow")
    except AssertionError as exc:
        if "safety overflow" not in str(exc):
            raise

    # Test live dirty-register epilogue check: clearing Y0 early then overwriting Y0 must fail.
    class _MapElf:
        def __init__(self, insns: list[lifter.Insn], arch: str) -> None:
            self._bytes: dict[int, bytes] = {}
            for ins in insns:
                pc = int(ins.addr, 16)
                raw = (
                    int(ins.hex_bytes, 16).to_bytes(4, "little")
                    if arch == "arm64"
                    else bytes.fromhex(ins.hex_bytes)
                )
                self._bytes[pc] = raw

        def read_bytes(self, vaddr: int, n: int) -> bytes:
            raw = self._bytes.get(vaddr)
            if raw is not None and len(raw) >= n:
                return raw[:n]
            return bytes(n)

    dirty_amd64 = [
        lifter.Insn("0", "488b442408", "MOVQ", "8(SP), AX"),
        *[lifter.Insn(f"{5 + 4 * i:x}", "c5f5efc0", "VPXOR", f"Y{i}, Y{i}, Y{i}") for i in range(16)],
        lifter.Insn("45", "c5fe6f00", "VMOVDQU", "(AX), Y0"),  # dirties Y0 after zeroing!
        lifter.Insn("49", "c5f877", "VZEROUPPER", ""),
        lifter.Insn("4c", "c3", "RET", ""),
    ]
    try:
        simd_lifter.lift_simd_amd64(
            _MapElf(dirty_amd64, "amd64"), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", dirty_amd64
        )
        raise AssertionError("simd_lifter failed to reject dirty Y0 after earlier VPXOR")
    except ValueError as exc:
        if "dirty_ymms" not in str(exc):
            raise

    # Test tampered ELF byte raises ElfAbiError on SIMD lift.
    class _TamperedElf(_MapElf):
        def read_bytes(self, vaddr: int, n: int) -> bytes:
            raw = super().read_bytes(vaddr, n)
            if vaddr == 0 and raw:
                return bytes([raw[0] ^ 0xFF]) + raw[1:]
            return raw

    try:
        simd_lifter.lift_simd_amd64(
            _TamperedElf(dirty_amd64, "amd64"), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", dirty_amd64
        )
        raise AssertionError("simd_lifter failed to reject tampered ELF byte")
    except elf_abi_check.ElfAbiError:
        pass

    # Test 1-byte OOB load on SIMD ELF raises ElfAbiError.
    oob_amd64 = list(dirty_amd64)
    oob_amd64[-3] = lifter.Insn("45", "c5fe6f00", "VMOVDQU", "0x1e1(AX), Y0")  # 481 + 32 = 513 > 512
    try:
        simd_lifter.lift_simd_amd64(
            _MapElf(oob_amd64, "amd64"), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", oob_amd64
        )
        raise AssertionError("simd_lifter failed to reject 1-byte OOB SIMD load")
    except elf_abi_check.ElfAbiError:
        pass

    # Test arm64 fail-closed rejection of unknown raw-word '?' instruction and dirty V0.
    unknown_arm64 = [lifter.Insn("0", "00000000", "?", ""), lifter.Insn("4", "d65f03c0", "RET", "")]
    try:
        simd_lifter.lift_simd_arm64(
            _MapElf(unknown_arm64, "arm64"), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", unknown_arm64
        )
        raise AssertionError("simd_lifter failed to reject arm64 '?' raw-word instruction")
    except ValueError as exc:
        if "unsupported arm64 SIMD instruction ?" not in str(exc):
            raise

    dirty_arm64 = [
        lifter.Insn("0", "f94007e0", "MOVD", "8(RSP), R0"),
        *[lifter.Insn(f"{4 + 4 * i:x}", "6e201c00", "VEOR", f"V{i}.B16, V{i}.B16, V{i}.B16") for i in range(32)],
        lifter.Insn("84", "4c407400", "VLD1", "(R0), [V0.H8]"),  # dirties V0 after zeroing!
        lifter.Insn("88", "d65f03c0", "RET", ""),
    ]
    try:
        simd_lifter.lift_simd_arm64(
            _MapElf(dirty_arm64, "arm64"), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", dirty_arm64
        )
        raise AssertionError("simd_lifter failed to reject dirty V0 after earlier VEOR")
    except ValueError as exc:
        if "dirty_vs" not in str(exc):
            raise

    # Test 1-byte OOB arm64 SIMD load raises ElfAbiError.
    oob_arm64 = [
        lifter.Insn("0", "f94007e0", "MOVD", "8(RSP), R0"),
        lifter.Insn("4", "9107c403", "ADD", "$497, R0, R3"),  # 497 + 16 = 513 > 512
        lifter.Insn("8", "4c407460", "VLD1", "(R3), [V0.H8]"),
        lifter.Insn("c", "d65f03c0", "RET", ""),
    ]
    try:
        simd_lifter.lift_simd_arm64(
            _MapElf(oob_arm64, "arm64"), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", oob_arm64
        )
        raise AssertionError("simd_lifter failed to reject 1-byte OOB arm64 SIMD load")
    except elf_abi_check.ElfAbiError:
        pass

    # Test 32-bit CMOVNE unconditionally zeros upper 32 bits even when cond is false (ZF=1).
    cmov32_insns = [
        lifter.Insn("0", "4885c0", "TESTQ", "AX, AX"),
        lifter.Insn("3", "0f45c3", "CMOVNE", "BX, AX"),
        lifter.Insn("6", "c3", "RET", ""),
    ]
    lf = lifter._Lifter("amd64", "test_cmov32", {"rax", "rbx"})
    for insn in cmov32_insns:
        lf.lift_amd64(insn)
    cl_cmov32 = "proc t (uint64 rax, uint64 rbx) =\n{\n  true && true\n}\n" + "\n".join(lf.stmts) + "\n  mov r@uint64 rax;\n{\n  true && true\n}\n"
    got1 = _eval_cl_proc(cl_cmov32, {"rax": ("uint64", 0x1122334400000000), "rbx": ("uint64", 0x99887766AABBCCDD)})
    if got1 != 0x00000000AABBCCDD:
        raise AssertionError(f"32-bit CMOVNE taken failed zero-ext: {got1:#x}")

    lf2 = lifter._Lifter("amd64", "test_cmov32_nt", {"rax", "rbx"})
    lf2.lift_amd64(lifter.Insn("0", "85c0", "TESTL", "AX, AX"))
    lf2.lift_amd64(lifter.Insn("2", "0f45c3", "CMOVNE", "BX, AX"))
    cl_nt = "proc t (uint64 rax, uint64 rbx) =\n{\n  true && true\n}\n" + "\n".join(lf2.stmts) + "\n  mov r@uint64 rax;\n{\n  true && true\n}\n"
    got2 = _eval_cl_proc(cl_nt, {"rax": ("uint64", 0x1122334400000000), "rbx": ("uint64", 0x99887766AABBCCDD)})
    if got2 != 0x0000000000000000:
        raise AssertionError(f"32-bit CMOVNE not-taken failed upper-32 zeroing: {got2:#x}")

    has_66, has_rex_w, opc = lifter.decode_amd64_prefixes("66410f45c0")
    if not (has_66 and not has_rex_w and opc[:2] == b"\x0f\x45"):
        raise AssertionError(f"decode_amd64_prefixes failed on REX 16-bit CMOVNE: {(has_66, has_rex_w, opc)}")
    _, _, opc2 = lifter.decode_amd64_prefixes("480fbfc00fbe")
    if opc2[:2] != b"\x0f\xbf":
        raise AssertionError(f"decode_amd64_prefixes misclassified 0fbf: {opc2!r}")

    for bad_cl in (
        "proc b (uint64 a) =\n{\n  true && true\n}\n  eq flag_zf a 0@uint64;\n  mov r@uint64 a;\n{\n  true && true\n}\n",
        "proc b (uint64 a) =\n{\n  true && true\n}\n  mov scratch a;\n  mov r@uint64 scratch;\n{\n  true && true\n}\n",
    ):
        try:
            _eval_cl_proc(bad_cl, {"a": ("uint64", 0)})
        except AssertionError:
            continue
        raise AssertionError(f"strict CryptoLine evaluator failed to reject invalid syntax:\n{bad_cl}")

    # Test strict shl overflow safety rejects shifting out non-zero high bits.
    shl_overflow_cl = (
        "proc s (uint64 a) =\n{\n  true && true\n}\n"
        "  shl r@uint64 a 1;\n"
        "{\n  true && true\n}\n"
    )
    try:
        _eval_cl_proc(shl_overflow_cl, {"a": ("uint64", 0x8000000000000000)})
        raise AssertionError("strict evaluator failed to reject uint64 shl overflow")
    except AssertionError as exc:
        if "safety overflow" not in str(exc):
            raise

    # Test reserved keyword linter rejects CryptoLine keywords used as identifiers.
    for kw in ("neg", "in", "mod", "and"):
        bad_kw_cl = (
            f"proc p (uint64 a) =\n{{\n  true && true\n}}\n"
            f"  mov {kw}@uint64 a;\n  mov r@uint64 {kw};\n{{\n  true && true\n}}\n"
        )
        try:
            _lint_cl_proc(bad_kw_cl, f"kw_{kw}")
            raise AssertionError(f"linter failed to reject reserved keyword {kw!r}")
        except AssertionError as exc:
            if "reserved or invalid" not in str(exc):
                raise

    # Test fail-closed '?' and missing-RET rejection in scalar lifter.
    for arch in ("amd64", "arm64"):
        for insns, desc in (
            ([lifter.Insn("0", "00000000", "?", ""), lifter.Insn("4", "c3", "RET", "")], "unrecognized '?'"),
            ([lifter.Insn("0", "90", "NOP", "")], "missing trailing RET"),
        ):
            try:
                lifter.emit_zdsl("gosuda.org/pqc/internal/kernels.BarrettReduce", arch, insns)
                raise AssertionError(f"scalar lifter failed to reject {desc} on {arch}")
            except ValueError:
                pass

    # Test amd64 SHRW preserves upper 48 bits while shifting low 16 bits.
    lf_shrw = lifter._Lifter("amd64", "test_shrw", {"rax"})
    lf_shrw.lift_amd64(lifter.Insn("0", "66c1e804", "SHRW", "$0x4, AX"))
    cl_shrw = (
        "proc t (uint64 rax) =\n{\n  true && true\n}\n"
        + "\n".join(lf_shrw.stmts)
        + "\n  mov r@uint64 rax;\n{\n  true && true\n}\n"
    )
    got_shrw = _eval_cl_proc(cl_shrw, {"rax": ("uint64", 0x112233445566ABCD)})
    if got_shrw != 0x1122334455660ABC:
        raise AssertionError(f"amd64 SHRW failed upper-48 preservation: {got_shrw:#x}")

    # Test arm64 EXTR, EON, and UMULH instruction lifting.
    lf_extr = lifter._Lifter("arm64", "test_extr", {"x1", "x3"})
    lf_extr.lift_arm64(lifter.Insn("0", "93c3e020", "EXTR", "$56, R3, R1, R0"))
    cl_extr = (
        "proc t (uint64 x1, uint64 x3) =\n{\n  true && true\n}\n"
        + "\n".join(lf_extr.stmts)
        + "\n  mov r@uint64 x0;\n{\n  true && true\n}\n"
    )
    got_extr = _eval_cl_proc(cl_extr, {"x1": ("uint64", 0x0011223344556677), "x3": ("uint64", 0xAB00000000000001)})
    if got_extr != 0x11223344556677AB:
        raise AssertionError(f"arm64 EXTR failed: {got_extr:#x}")

    lf_eon = lifter._Lifter("arm64", "test_eon", {"x1", "x2"})
    lf_eon.lift_arm64(lifter.Insn("0", "ca210040", "EON", "R1, R2, R0"))
    cl_eon = (
        "proc t (uint64 x1, uint64 x2) =\n{\n  true && true\n}\n"
        + "\n".join(lf_eon.stmts)
        + "\n  mov r@uint64 x0;\n{\n  true && true\n}\n"
    )
    got_eon = _eval_cl_proc(cl_eon, {"x1": ("uint64", 0xF0F0F0F000FF00FF), "x2": ("uint64", 0x0F0F0F0F0F0F0F0F)})
    if got_eon != ((0x0F0F0F0F0F0F0F0F ^ (~0xF0F0F0F000FF00FF)) & 0xFFFFFFFFFFFFFFFF):
        raise AssertionError(f"arm64 EON failed: {got_eon:#x}")

    lf_umulh = lifter._Lifter("arm64", "test_umulh", {"x0", "x1"})
    lf_umulh.lift_arm64(lifter.Insn("0", "9bc07c20", "UMULH", "R0, R1, R0"))
    cl_umulh = (
        "proc t (uint64 x0, uint64 x1) =\n{\n  true && true\n}\n"
        + "\n".join(lf_umulh.stmts)
        + "\n  mov r@uint64 x0;\n{\n  true && true\n}\n"
    )
    got_umulh = _eval_cl_proc(cl_umulh, {"x0": ("uint64", 0x123456789ABCDEF0), "x1": ("uint64", 0xFEDCBA9876543210)})
    if got_umulh != ((0x123456789ABCDEF0 * 0xFEDCBA9876543210) >> 64):
        raise AssertionError(f"arm64 UMULH failed: {got_umulh:#x}")

    # Test MOVK hex shift parsing + fail-closed rejection of malformed MOVK, bad shifts, bad SBFX, and s64 ZR.
    if lifter._parse_movk_operand("$(0x12<<32)", "test_movk") != (0x12, 32):
        raise AssertionError("MOVK parser failed on hex shifted operand")
    for bad_movk in ("$0x12<<32", "$(1<<8)", "$(65536<<16)"):
        try:
            lifter._parse_movk_operand(bad_movk, "test_movk")
            raise AssertionError(f"MOVK parser failed to reject {bad_movk!r}")
        except ValueError:
            pass
    for arch, bad_insn in (
        ("amd64", lifter.Insn("0", "48c1e040", "SHLQ", "$64, AX")),
        ("arm64", lifter.Insn("0", "9340fc00", "SBFX", "$0, R0, $64, R0")),
        ("arm64", lifter.Insn("0", "d3400000", "LSL", "$64, R0, R0")),
    ):
        lf_bad = lifter._Lifter(arch, "test_bounds", {"rax", "x0"})
        try:
            if arch == "amd64":
                lf_bad.lift_amd64(bad_insn)
            else:
                lf_bad.lift_arm64(bad_insn)
            raise AssertionError(f"lifter failed to reject out-of-range {bad_insn} on {arch}")
        except ValueError:
            pass
    lf_s64 = lifter._Lifter("arm64", "test_s64_zr", {"x0"}, lift_mode="s64_barrett", barrett_v1_bound=2319)
    lf_s64.lift_arm64(lifter.Insn("0", "cb0003e0", "SUB", "R0, ZR, R0"))
    if "0@sint64" not in "\n".join(lf_s64.stmts):
        raise AssertionError(f"s64_barrett ZR did not emit 0@sint64: {lf_s64.stmts}")


def _phase2_root_oracles() -> dict[str, tuple[list[tuple[int, ...]], object]]:
    def x448_carry(lo: int, hi: int, cin: int) -> int:
        total = lo + cin
        sum_lo = _u(total, 64)
        c64 = total >> 64
        sum_hi = _u(hi + c64, 64)
        return _u((sum_lo >> 56) | (sum_hi << 8), 64)

    return {
        "X448CarryStep": (
            [
                (0, 0, 0),
                (0, 1, 0),
                (0xFFFFFFFFFFFFFFFF, 0, 1),
                (0x7FFFFFFFFFFFFFFF, 0x123456, 0x3FFFFFFFFFFFFFFF),
                (0x8000000000000000, 36028797018963967, 4611686018427387903),
                (0xFFFFFFFFFFFFFFFF, 36028797018963967, 4611686018427387903),
            ],
            x448_carry,
        ),
    }


def _phase2_conservative_oracles() -> dict[str, tuple[str, list[tuple[int, ...]], object]]:
    ntt_p = 0x3FFFFFEE00000001
    ntt_two_p = 0x7FFFFFDC00000002
    ntt_four_p = 0xFFFFFFB800000004
    ntt_half_p = 0x1FFFFFF700000001
    ntt_p_inv = 0xC000001200000001

    def f3_freeze(a: int) -> int:
        r = a % 3
        return -1 if r == 2 else r

    def fq_freeze(a: int, q: int) -> int:
        r = a % q
        return r - q if r > q // 2 else r

    def divstep_inner(delta: int, g0: int) -> int:
        swap = 1 if (delta > 0 and g0 != 0) else 0
        d_new = 1 - delta if swap else 1 + delta
        return (swap << 31) | _u(d_new, 16)

    def hqc_gf_mul(a: int, b: int) -> int:
        p = 0
        for i in range(8):
            if (b >> i) & 1:
                p ^= a << i
        for deg in range(14, 7, -1):
            if (p >> deg) & 1:
                p ^= 0x11B << (deg - 8)
        return p & 0xFF

    def hqc_barrett(x: int, n: int) -> int:
        return x % n

    def hqc_rm_hadamard(a: int, b: int) -> int:
        return (_u(a + b, 16) << 16) | _u(a - b, 16)

    def hqc_dup_check(cand: int, existing: int, found: int) -> int:
        return 1 if (found != 0 or cand == existing) else 0

    def frodo_mac(acc: int, a0: int, b0: int, a1: int, b1: int, a2: int, b2: int, a3: int, b3: int) -> int:
        return (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) & 0xFFFF

    def sntrup_mont_mul(a: int, b: int) -> int:
        prod = a * b
        hi, lo = prod >> 64, prod & 0xFFFFFFFFFFFFFFFF
        m = (lo * ntt_p_inv) & 0xFFFFFFFFFFFFFFFF
        m_hi = (m * ntt_p) >> 64
        return _u(hi - m_hi + ntt_p, 64)

    def sntrup_reduce2p(s: int) -> int:
        return s - ntt_two_p if s >= ntt_two_p else s

    def sntrup_sub2p(u: int, v: int) -> int:
        return u - v + ntt_two_p if u < v else u - v

    def sntrup_canon(v: int) -> int:
        return v - ntt_p if v >= ntt_p else v

    def sntrup_from_i16(v: int) -> int:
        return v + ntt_p if v < 0 else v

    def sntrup_to_i64(x: int) -> int:
        xc = x - ntt_p if x >= ntt_p else x
        return xc - ntt_p if xc >= ntt_half_p else xc

    def sntrup_r3_lincomb(
        gp: int, gm_raw: int, fp: int, fm_raw: int, fp0: int, fm0_raw: int, gp0: int, gm0_raw: int, is_pos: bool
    ) -> int:
        gm = gm_raw & (~gp & 0xFFFFFFFFFFFFFFFF)
        fm = fm_raw & (~fp & 0xFFFFFFFFFFFFFFFF)
        fm0 = fm0_raw & (~fp0 & 0xFFFFFFFFFFFFFFFF)
        gm0 = gm0_raw & (~gp0 & 0xFFFFFFFFFFFFFFFF)
        ap = (gp & fp0) | (gm & fm0)
        am = (gm & fp0) | (gp & fm0)
        bp = (fp & gm0) | (fm & gp0)
        bm = (fm & gm0) | (fp & gp0)
        s0 = ap ^ bp
        s1 = am ^ bm
        if is_pos:
            return (s0 & (~s1 & 0xFFFFFFFFFFFFFFFF)) | (am & bm)
        return (s1 & (~s0 & 0xFFFFFFFFFFFFFFFF)) | (ap & bp)

    r3_vectors: list[tuple[int, ...]] = [
        (0x1111111111111111, 0x2222222222222222, 0x4444444444444444, 0x8888888888888888,
         0x0F0F0F0F0F0F0F0F, 0xF0F0F0F0F0F0F0F0, 0x3333333333333333, 0xCCCCCCCCCCCCCCCC),
        (0xAAAAAAAAAAAAAAAA, 0x5555555555555555, 0x00FF00FF00FF00FF, 0xFF00FF00FF00FF00,
         0x123456789ABCDEF0, 0xEDCBA9876543210F, 0x0000FFFF0000FFFF, 0xFFFF0000FFFF0000),
        (0xFFFF, 0xFFFF, 0xAAAA, 0xFFFF, 0x5555, 0xFFFF, 0x0F0F, 0xFFFF),
    ]
    r3_bits = ((0, 0), (1, 0), (0, 1))
    for gp, gm in r3_bits:
        for fp, fm in r3_bits:
            for fp0, fm0 in r3_bits:
                for gp0, gm0 in r3_bits:
                    r3_vectors.append((gp, gm, fp, fm, fp0, fm0, gp0, gm0))

    return {
        "F3Freeze": ("F3Freeze", [(-32768,), (-4,), (-3,), (-2,), (-1,), (0,), (1,), (2,), (3,), (4,), (32767,)], f3_freeze),
        "FqFreeze4591": ("FqFreeze4591", [(-33554432,), (-4591000,), (-4591,), (-2296,), (-1,), (0,), (1,), (2296,), (4591,), (22957296,), (33554432,)], lambda a: fq_freeze(a, 4591)),
        "FqFreeze7177": ("FqFreeze7177", [(-33554432,), (-7177000,), (-7177,), (-3589,), (-1,), (0,), (1,), (3589,), (7177,), (33554432,)], lambda a: fq_freeze(a, 7177)),
        "FqFreeze7879": ("FqFreeze7879", [(-33554432,), (-7879000,), (-7879,), (-3940,), (-1,), (0,), (1,), (3940,), (7879,), (33554432,)], lambda a: fq_freeze(a, 7879)),
        "DivStepInner": ("DivStepInner", [(d, g0) for d in (-4096, -1, 0, 1, 2, 4096) for g0 in (-4096, -1, 0, 1, 4096)], divstep_inner),
        "HQCGFMul": ("HQCGFMul", [(0, 0), (1, 1), (0x80, 0x02), (0x53, 0xCA), (0x57, 0x83), (0xFF, 0xFF)], hqc_gf_mul),
        "HQCBarrettReduce17669": ("HQCBarrettReduce17669", [(0,), (1,), (17668,), (17669,), (17670,), (35338,), (16777215,)], lambda x: hqc_barrett(x, 17669)),
        "HQCBarrettReduce35851": ("HQCBarrettReduce35851", [(0,), (1,), (35850,), (35851,), (35852,), (71702,), (16777215,)], lambda x: hqc_barrett(x, 35851)),
        "HQCBarrettReduce57637": ("HQCBarrettReduce57637", [(0,), (1,), (57636,), (57637,), (57638,), (16714729,), (16777215,)], lambda x: hqc_barrett(x, 57637)),
        "HQCRMHadamardStep": ("HQCRMHadamardStep", [(-16383, -16383), (-16383, 16383), (0, 0), (1234, -567), (16383, 16383)], hqc_rm_hadamard),
        "HQCCTDupCheckStep": ("HQCCTDupCheckStep", [(0, 0, 0), (0, 1, 0), (0, 1, 1), (42, 42, 0), (42, 42, 1), (65535, 65534, 0)], hqc_dup_check),
        "FrodoMAC4x8Lane": (
            "FrodoMAC4x8Lane",
            [
                (0, 0, 0, 0, 0, 0, 0, 0, 0),
                (1, 2, 3, 4, 5, 6, 7, 8, 9),
                (10, 2, 3, 4, 5, 6, 7, 8, 9),
                (65535, 65535, 65535, 1, 1, 2, 3, 4, 5),
            ],
            frodo_mac,
        ),
        "SNTRUPFqReduce64_4591": ("SNTRUPFqReduce64_4591", [(-38000000000,), (-37999993915,), (-4591000000,), (-4591,), (-1,), (0,), (1,), (4591,), (37999993915,), (38000000000,)], lambda v: fq_freeze(v, 4591)),
        "SNTRUPFqReduce64_7177": ("SNTRUPFqReduce64_7177", [(-55000000000,), (-54999995748,), (-7177000000,), (-7177,), (-1,), (0,), (1,), (7177,), (54999995748,), (55000000000,)], lambda v: fq_freeze(v, 7177)),
        "SNTRUPFqReduce64_7879": ("SNTRUPFqReduce64_7879", [(-60000000000,), (-59999999197,), (-7879000000,), (-7879,), (-1,), (0,), (1,), (7879,), (59999999197,), (60000000000,)], lambda v: fq_freeze(v, 7879)),
        "SNTRUPNTTMontMul": ("SNTRUPNTTMontMul", [(0, 0), (1, 1), (ntt_p + 1, 2), (ntt_two_p - 1, ntt_two_p - 1)], sntrup_mont_mul),
        "SNTRUPNTTMontMul_4P_P": ("SNTRUPNTTMontMul", [(0, 0), (ntt_four_p - 1, ntt_p - 1), (ntt_two_p + 5, 0x30C6396DC05CBB19)], sntrup_mont_mul),
        "SNTRUPNTTReduce2P": ("SNTRUPNTTReduce2P", [(0,), (1,), (ntt_two_p - 1,), (ntt_two_p,), (ntt_four_p - 1,)], sntrup_reduce2p),
        "SNTRUPNTTSub2P": ("SNTRUPNTTSub2P", [(0, 0), (0, ntt_two_p - 1), (ntt_two_p - 1, 0), (ntt_p, ntt_p), (ntt_two_p - 1, ntt_two_p - 1)], sntrup_sub2p),
        "SNTRUPNTTCanon": ("SNTRUPNTTCanon", [(0,), (1,), (ntt_p - 1,), (ntt_p,), (ntt_two_p - 1,)], sntrup_canon),
        "SNTRUPNTTFromI16": ("SNTRUPNTTFromI16", [(-32768,), (-3939,), (-1,), (0,), (1,), (3939,), (32767,)], sntrup_from_i16),
        "SNTRUPNTTToI64": ("SNTRUPNTTToI64", [(0,), (1,), (ntt_half_p - 1,), (ntt_half_p,), (ntt_p - 1,), (ntt_p,), (ntt_p + ntt_half_p,), (ntt_two_p - 1,)], sntrup_to_i64),
        "SNTRUPR3LinCombPos": ("SNTRUPR3LinCombPos", r3_vectors, lambda *a: sntrup_r3_lincomb(*a, True)),
        "SNTRUPR3LinCombNeg": ("SNTRUPR3LinCombNeg", r3_vectors, lambda *a: sntrup_r3_lincomb(*a, False)),
    }


def _test_phase2_scalar_mutations(
    arch: str,
    root_dump: str,
    cons_dump: str,
    root_p2: dict[str, tuple[list[tuple[int, ...]], object]],
    cons_p2: dict[str, tuple[str, list[tuple[int, ...]], object]],
) -> None:
    """Negative mutation tests: dropping a single body instruction in Phase 2/3 scalar ELF leaves must FAIL."""
    cases: list[tuple[str, str, str, list[tuple[int, ...]]]] = [
        ("root", "X448CarryStep", "gosuda.org/pqc/internal/kernels.X448CarryStep", root_p2["X448CarryStep"][0]),
        ("cons", "F3Freeze", "gosuda.org/pqc/conservative/internal/kernels.F3Freeze", cons_p2["F3Freeze"][1]),
        ("cons", "FqFreeze4591", "gosuda.org/pqc/conservative/internal/kernels.FqFreeze4591", cons_p2["FqFreeze4591"][1]),
        ("cons", "DivStepInner", "gosuda.org/pqc/conservative/internal/kernels.DivStepInner", cons_p2["DivStepInner"][1]),
        ("cons", "HQCGFMul", "gosuda.org/pqc/conservative/internal/kernels.HQCGFMul", cons_p2["HQCGFMul"][1]),
        ("cons", "HQCBarrettReduce17669", "gosuda.org/pqc/conservative/internal/kernels.HQCBarrettReduce17669", cons_p2["HQCBarrettReduce17669"][1]),
        ("cons", "HQCRMHadamardStep", "gosuda.org/pqc/conservative/internal/kernels.HQCRMHadamardStep", cons_p2["HQCRMHadamardStep"][1]),
        ("cons", "HQCCTDupCheckStep", "gosuda.org/pqc/conservative/internal/kernels.HQCCTDupCheckStep", cons_p2["HQCCTDupCheckStep"][1]),
        ("cons", "FrodoMAC4x8Lane", "gosuda.org/pqc/conservative/internal/kernels.FrodoMAC4x8Lane", cons_p2["FrodoMAC4x8Lane"][1]),
        ("cons", "SNTRUPFqReduce64_4591", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPFqReduce64_4591", cons_p2["SNTRUPFqReduce64_4591"][1]),
        ("cons", "SNTRUPNTTMontMul", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTMontMul", cons_p2["SNTRUPNTTMontMul"][1]),
        ("cons", "SNTRUPNTTReduce2P", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTReduce2P", cons_p2["SNTRUPNTTReduce2P"][1]),
        ("cons", "SNTRUPNTTToI64", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTToI64", cons_p2["SNTRUPNTTToI64"][1]),
        ("cons", "SNTRUPR3LinCombPos", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPR3LinCombPos", cons_p2["SNTRUPR3LinCombPos"][1][:4]),
    ]
    for mod, spec_name, sym, vectors in cases:
        dump = root_dump if mod == "root" else cons_dump
        insns = lifter.parse_objdump_func(dump, sym)
        assert len(insns) >= 3, f"unexpected short insn list for {sym} ({arch})"
        # Drop the penultimate instruction (just before RET), which directly computes the final return value.
        mutated = list(insns)
        mutated.pop(-2)
        spec = lifter.KERNEL_SPECS[spec_name]
        rejected = False
        try:
            cl_bad = lifter.emit_zdsl(sym, arch, mutated, spec_name=spec_name)
            for vec in vectors:
                in_map = {pname: (ty, val) for (ty, pname), val in zip(spec.params, vec)}
                _eval_cl_proc(cl_bad, in_map, check_spec=True)
        except (AssertionError, ValueError, KeyError):
            rejected = True
        if not rejected:
            raise AssertionError(f"negative mutation test failed: mutated {spec_name} ({arch}) was accepted")


def _verify_spec_scalar_cl(oracles: dict[str, tuple[list[tuple[int, ...]], object]]) -> None:
    """Strictly verify all 22 procs in Layer 0 spec/generated/scalar_mvp.cl."""
    cl_path = ROOT / "spec" / "generated" / "scalar_mvp.cl"
    procs = _split_cl_procs(cl_path.read_text(encoding="utf-8"))
    if len(procs) != len(oracles):
        raise AssertionError(f"scalar_mvp.cl proc count mismatch: got {len(procs)}, want {len(oracles)}")
    for go_name, (vectors, oracle) in oracles.items():
        spec = lifter.KERNEL_SPECS[go_name]
        cl = procs.get(spec.proc_name)
        if cl is None:
            raise AssertionError(f"missing proc {spec.proc_name} in scalar_mvp.cl")
        _, _, post_blk = _parse_cl_proc(cl)
        ebexp = _split_top_level(post_blk, "&&")[0].strip()
        if ebexp == "true":
            raise AssertionError(f"scalar_mvp.cl proc {spec.proc_name} has trivial ebexp=true")
        for vec in vectors:
            in_map = {pname: (ty, val) for (ty, pname), val in zip(spec.params, vec)}
            got = _eval_cl_proc(cl, in_map, check_spec=True)
            want = oracle(*vec)
            if got != want:
                raise AssertionError(f"scalar_mvp.cl {spec.proc_name} mismatch on {vec}: got {got}, want {want}")
    print(f"cryptoline spec PASS: all {len(procs)} procs in scalar_mvp.cl verified (strict safety + ebexp + rbexp)")


def _verify_simd_leaves(arch: str, elf: Path, dump: str) -> None:
    kem_ntt_in = [-3328 if i % 3 == 0 else (3328 if i % 3 == 1 else ((i * 37 - 1664) % 3329)) for i in range(256)]
    kem_intt_in = [-16383 if (i // 2) % 2 == 0 else 16383 for i in range(256)]
    kem_bm_acc = [16383 if i % 2 == 0 else -16383 for i in range(256)]
    kem_bm_a = [4095 if i % 5 == 0 else (-4095 if i % 5 == 1 else ((i * 53) % 8191) - 4095) for i in range(256)]
    kem_bm_b = [3328 - ((i * 97) % 6657) for i in range(256)]

    dsa_ntt_in = [-8380416 if i % 2 == 0 else 8380416 for i in range(256)]
    dsa_intt_in = [-6283009 if i % 2 == 0 else 6283009 for i in range(256)]
    dsa_pw_dst = [2139095040 if i % 2 == 0 else -2139095040 for i in range(256)]
    dsa_pw_a = [((i * 1234567) % 150847507) - 75423753 for i in range(256)]
    dsa_pw_b = [75423753 - ((i * 7654321) % 150847507) for i in range(256)]

    simd_cases = [
        ("mlkemNTTAsm", {"f": kem_ntt_in}, _ref_mlkem_ntt(kem_ntt_in)),
        ("mlkemINTTAsm", {"f": kem_intt_in}, _ref_mlkem_intt(kem_intt_in)),
        ("mlkemBaseMulAccumAsm", {"acc": kem_bm_acc, "a": kem_bm_a, "b": kem_bm_b}, _ref_mlkem_basemul(kem_bm_acc, kem_bm_a, kem_bm_b)),
        ("mldsaNTTAsm", {"f": dsa_ntt_in}, _ref_mldsa_ntt(dsa_ntt_in)),
        ("mldsaINTTAsm", {"f": dsa_intt_in}, _ref_mldsa_intt(dsa_intt_in)),
        ("mldsaPointwiseMontAccumAsm", {"dst": dsa_pw_dst, "a": dsa_pw_a, "b": dsa_pw_b}, _ref_mldsa_pointwise(dsa_pw_dst, dsa_pw_a, dsa_pw_b)),
    ]
    for name, in_vecs, want in simd_cases:
        sym = f"gosuda.org/pqc/internal/kernels.{name}"
        insns = lifter.parse_objdump_func(dump, sym)
        if not insns:
            raise AssertionError(f"missing Tier C assembly symbol {sym} in {arch} ELF")
        cl = lifter.emit_zdsl(sym, arch, insns, elf_path=elf)
        _, _, post_blk = _parse_cl_proc(cl)
        ebexp = _split_top_level(post_blk, "&&")[0].strip()
        if ebexp == "true":
            raise AssertionError(f"Tier C SIMD {sym} ({arch}) emitted trivial ebexp=true")
        if name in ("mlkemNTTAsm", "mlkemINTTAsm", "mldsaNTTAsm", "mldsaINTTAsm"):
            if "ecut " not in cl:
                raise AssertionError(f"Tier C SIMD {sym} ({arch}) missing per-layer ecut directives")
        if name in ("mldsaNTTAsm", "mldsaINTTAsm", "mldsaPointwiseMontAccumAsm") and "\n  shr " in cl:
            raise AssertionError(f"Tier C SIMD {sym} ({arch}) emitted unbridged bitwise shr in ML-DSA Montgomery")
        spec = simd_lifter.load_simd_spec(name)
        in_map = {
            f"{p}_{i}": (spec.elem_type, vals[i])
            for p, vals in in_vecs.items()
            for i in range(256)
        }
        env = _eval_cl_env(cl, in_map, check_spec=True)
        got = [env[f"out_{i}"][1] for i in range(256)]
        if got != want:
            for i in range(256):
                if got[i] != want[i]:
                    raise AssertionError(
                        f"Tier C {sym} ({arch}) bit-exact mismatch at coeff[{i}]: got {got[i]}, want {want[i]}"
                    )
        # Verify non-vacuity: an all-zero output must FAIL the algebraic ebexp postcondition.
        zero_env = dict(env)
        for i in range(256):
            zero_env[f"out_{i}"] = (spec.elem_type, 0)
        if _eval_ebexp(ebexp, zero_env):
            raise AssertionError(f"Tier C {sym} ({arch}) algebraic ebexp vacuously accepted all-zero output")

        # Negative ELF raw-byte tamper mutation on every real Tier C SIMD leaf -> must raise ElfAbiError.
        tampered_insns = list(insns)
        first = tampered_insns[0]
        bad_hex = ("00" if first.hex_bytes[:2].lower() != "00" else "ff") + first.hex_bytes[2:]
        tampered_insns[0] = lifter.Insn(first.addr, bad_hex, first.op, first.ops)
        try:
            lifter.emit_zdsl(sym, arch, tampered_insns, elf_path=elf)
            raise AssertionError(f"Tier C {sym} ({arch}) accepted tampered raw ELF instruction byte")
        except elf_abi_check.ElfAbiError:
            pass

        # Negative 1-byte OOB mutation on real Tier C SIMD leaf -> must raise ElfAbiError.
        oob_insns = list(insns)
        oob_mutated = False
        if arch == "amd64":
            max_off_hex = "0x1e0" if spec.elem_type == "sint16" else "0x3e0"
            bad_off_hex = "0x1e1" if spec.elem_type == "sint16" else "0x3e1"
            for idx, ins in enumerate(oob_insns):
                if ins.op == "VMOVDQU" and "Y" in ins.ops and f"{max_off_hex}(" in ins.ops:
                    oob_insns[idx] = lifter.Insn(
                        ins.addr, ins.hex_bytes, ins.op, ins.ops.replace(f"{max_off_hex}(", f"{bad_off_hex}(")
                    )
                    oob_mutated = True
                    break
        else:
            best_idx = -1
            best_imm = -1
            best_dst = ""
            for idx, ins in enumerate(oob_insns):
                if ins.op == "ADD" and ", R0, " in ins.ops and ins.ops.startswith("$"):
                    parts = [p.strip() for p in ins.ops.split(",")]
                    imm = int(parts[0][1:], 0)
                    if imm > best_imm:
                        best_imm = imm
                        best_idx = idx
                        best_dst = parts[2]
            if best_idx >= 0:
                ins = oob_insns[best_idx]
                oob_insns[best_idx] = lifter.Insn(
                    ins.addr, ins.hex_bytes, ins.op, f"${best_imm + 1}, R0, {best_dst}"
                )
                oob_mutated = True
        if not oob_mutated:
            raise AssertionError(f"failed to construct 1-byte OOB mutation for {sym} ({arch})")
        try:
            elf_abi_check.verify_abi_bounds(
                simd_lifter._to_abi_tuples(oob_insns), arch, spec.abi_spec, sym
            )
            raise AssertionError(f"Tier C {sym} ({arch}) accepted 1-byte OOB memory access")
        except elf_abi_check.ElfAbiError:
            pass

        # Negative read-only parameter write mutation on multi-arg SIMD leaves -> must raise ElfAbiError.
        if len(spec.params) >= 2:
            ro_insns = list(insns)
            ro_mutated = False
            if arch == "amd64":
                # Replace first store to DI (dst) with a store to SI (ro input a).
                for idx, ins in enumerate(ro_insns):
                    if ins.op == "VMOVDQU" and ins.ops.endswith("(DI)"):
                        ro_insns[idx] = lifter.Insn(
                            ins.addr, ins.hex_bytes, ins.op, ins.ops.replace("(DI)", "(SI)")
                        )
                        ro_mutated = True
                        break
            else:
                # Replace first VST1/VST2 to R0-derived pointer with R1 (ro input a).
                for idx, ins in enumerate(ro_insns):
                    if ins.op in ("VST1", "VST2"):
                        ro_insns[idx] = lifter.Insn(
                            ins.addr, ins.hex_bytes, ins.op, re.sub(r"\(R\d+\)", "(R1)", ins.ops)
                        )
                        ro_mutated = True
                        break
            if not ro_mutated:
                raise AssertionError(f"failed to construct RO-write mutation for {sym} ({arch})")
            try:
                elf_abi_check.verify_abi_bounds(
                    simd_lifter._to_abi_tuples(ro_insns), arch, spec.abi_spec, sym
                )
                raise AssertionError(f"Tier C {sym} ({arch}) accepted write to read-only input buffer")
            except elf_abi_check.ElfAbiError:
                pass

        # Negative tampered cut/bridge epilogue mutation on mlkemNTTAsm -> must fail CryptoLine check.
        if name == "mlkemNTTAsm":
            bad_cut_cl = cl.replace("assert true && ", "assert true && 1@uint16 = 0@uint16; (* tampered *) assert true && ", 1)
            if bad_cut_cl == cl:
                raise AssertionError(f"no bridge assert found in lifted {sym} ({arch})")
            try:
                _eval_cl_env(bad_cut_cl, in_map, check_spec=True)
                raise AssertionError(f"tampered bridge assert in {sym} ({arch}) was accepted")
            except AssertionError:
                pass


def _test_tampered_scalar_epilogues(arch: str, root_dump: str, cons_dump: str) -> None:
    """Prove that tampering with SMT-to-Singular cut/bridge epilogues fails the CryptoLine oracle."""
    cases = [
        ("root", "BarrettReduce", "gosuda.org/pqc/internal/kernels.BarrettReduce", {"a": ("sint16", 3328)}, "3329", "3331"),
        ("root", "MontgomeryReduce", "gosuda.org/pqc/internal/kernels.MontgomeryReduce", {"a": ("sint32", 3329 * 17)}, "3329", "3331"),
        ("root", "MLDSADecompose95232Packed", "gosuda.org/pqc/internal/kernels.MLDSADecompose95232Packed", {"a": ("uint32", 190464)}, "190464", "190465"),
        ("root", "X448CarryStep", "gosuda.org/pqc/internal/kernels.X448CarryStep", {"lo": ("uint64", 1 << 60), "hi": ("uint64", 3), "carryIn": ("uint64", 7)}, "shl post_hish@uint64 sumHi 8;", "shl post_hish@uint64 sumHi 7;"),
        ("cons", "HQCGFMul", "gosuda.org/pqc/conservative/internal/kernels.HQCGFMul", {"a": ("uint8", 0x53), "b": ("uint8", 0xCA)}, "283@uint16", "285@uint16"),
        ("cons", "SNTRUPNTTReduce2P", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTReduce2P", {"s": ("uint64", 1)}, "br_b = br_cy", "br_b = 0@bit"),
        ("cons", "SNTRUPR3LinCombPos", "gosuda.org/pqc/conservative/internal/kernels.SNTRUPR3LinCombPos", {
            "gp": ("uint64", 1), "gmRaw": ("uint64", 0),
            "fp": ("uint64", 0), "fmRaw": ("uint64", 0),
            "fp0": ("uint64", 1), "fm0Raw": ("uint64", 0),
            "gp0": ("uint64", 0), "gm0Raw": ("uint64", 0),
        }, "post_ref_pos", "post_ref_neg"),
    ]
    for mod, spec_name, sym, in_map, old_tok, new_tok in cases:
        dump = root_dump if mod == "root" else cons_dump
        insns = lifter.parse_objdump_func(dump, sym)
        cl = lifter.emit_zdsl(sym, arch, insns, spec_name=spec_name)
        assert old_tok in cl, f"expected epilogue token {old_tok!r} in lifted {spec_name} ({arch})"
        # Mutate only the bridge epilogue statement containing old_tok (leaving postcondition intact).
        pre_blk, body_lines, post_blk = _parse_cl_proc(cl)
        mut_body = list(body_lines)
        changed = False
        for i in range(len(mut_body) - 1, -1, -1):
            if old_tok in mut_body[i]:
                mut_body[i] = mut_body[i].replace(old_tok, new_tok, 1)
                changed = True
                break
        assert changed, f"failed to mutate epilogue body for {spec_name} ({arch})"
        header = cl.splitlines()[1]
        tampered_cl = (
            f"{header}\n{{\n  {pre_blk}\n}}\n"
            + "\n".join(f"  {ln}" for ln in mut_body)
            + f"\n{{\n  {post_blk}\n}}\n"
        )
        rejected = False
        try:
            _eval_cl_proc(tampered_cl, in_map, check_spec=True)
        except AssertionError:
            rejected = True
        if not rejected:
            raise AssertionError(
                f"negative epilogue tamper test failed: mutated {spec_name} ({arch}) epilogue was accepted"
            )


def _test_static_single_source_guards() -> None:
    """Static AST/regex guard enforcing Lean-exported single-source contract loading across all lifters."""
    cl_dir = ROOT / "verify" / "cryptoline"
    simd_src = (cl_dir / "simd_lifter.py").read_text(encoding="utf-8")
    p2_src = (cl_dir / "phase2_lifter.py").read_text(encoding="utf-8")
    zdsl_src = (cl_dir / "go_to_zdsl.py").read_text(encoding="utf-8")
    p2s_src = (cl_dir / "phase2_scalar_specs.py").read_text(encoding="utf-8")

    # 1. simd_lifter.py: loads simd_contracts.json, no hardcoded SIMD_SPECS/_bitrev/pow(17|1753), calls elf_abi_check.
    simd_tree = ast.parse(simd_src)
    simd_assigns = {
        t.id for node in ast.walk(simd_tree) if isinstance(node, (ast.Assign, ast.AnnAssign))
        for t in (node.targets if isinstance(node, ast.Assign) else [node.target])
        if isinstance(t, ast.Name)
    }
    simd_funcs = {node.name for node in ast.walk(simd_tree) if isinstance(node, ast.FunctionDef)}
    simd_calls = {
        node.func.attr for node in ast.walk(simd_tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
    }
    assert "SIMD_SPECS" not in simd_assigns, "simd_lifter.py must not define hardcoded SIMD_SPECS"
    assert "_bitrev" not in simd_funcs, "simd_lifter.py must not recompute _bitrev in Python"
    assert "simd_contracts.json" in simd_src, "simd_lifter.py must load spec/generated/simd_contracts.json"
    assert not re.search(r"\bpow\(\s*(?:17|1753)\b", simd_src), "simd_lifter.py must not recompute pow(17|1753)"
    assert {"verify_raw_elf_bytes", "verify_abi_bounds"} <= simd_calls, (
        "simd_lifter.py must invoke elf_abi_check.verify_raw_elf_bytes and verify_abi_bounds"
    )

    # 2. phase2_lifter.py: loads simd_contracts.json via load_proc_contract, no hardcoded P448/bounds, calls elf_abi_check.
    p2_tree = ast.parse(p2_src)
    p2_assigns = {
        t.id for node in ast.walk(p2_tree) if isinstance(node, (ast.Assign, ast.AnnAssign))
        for t in (node.targets if isinstance(node, ast.Assign) else [node.target])
        if isinstance(t, ast.Name)
    }
    p2_calls = {
        node.func.attr for node in ast.walk(p2_tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
    }
    assert "P448" not in p2_assigns and "MASK56" not in p2_assigns, (
        "phase2_lifter.py must load P448 and limb bounds from simd_contracts.json"
    )
    assert not re.search(r"(?:1000000000|1020000000|4095)@sint", p2_src), (
        "phase2_lifter.py must not hardcode sntrup bounds literals"
    )
    assert {"load_proc_contract", "verify_raw_elf_bytes", "verify_abi_bounds"} <= p2_calls, (
        "phase2_lifter.py must call load_proc_contract, verify_raw_elf_bytes, and verify_abi_bounds"
    )

    # 3. go_to_zdsl.py & phase2_scalar_specs.py: parse scalar_mvp.cl & phase2_scalar.cl via parse_lean_cl_contracts.
    zdsl_tree = ast.parse(zdsl_src)
    zdsl_funcs = {node.name for node in ast.walk(zdsl_tree) if isinstance(node, ast.FunctionDef)}
    assert "parse_lean_cl_contracts" in zdsl_funcs, "go_to_zdsl.py must define parse_lean_cl_contracts"
    assert "scalar_mvp.cl" in zdsl_src and "phase2_scalar.cl" in zdsl_src, (
        "go_to_zdsl.py must load scalar_mvp.cl and phase2_scalar.cl"
    )
    # Verify neither file instantiates KernelSig directly with hand-authored pre_rbexp/post_rbexp outside build_kernel_sig.
    for fname, tree in (("go_to_zdsl.py", zdsl_tree), ("phase2_scalar_specs.py", ast.parse(p2s_src))):
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "KernelSig":
                # Only build_kernel_sig in go_to_zdsl.py may construct KernelSig.
                assert fname == "go_to_zdsl.py", f"{fname} must construct specs via build_kernel_sig, not KernelSig"
        if fname == "go_to_zdsl.py":
            ksig_calls = [
                n for n in ast.walk(tree)
                if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "KernelSig"
            ]
            assert len(ksig_calls) == 1, f"expected exactly 1 KernelSig constructor inside build_kernel_sig, found {len(ksig_calls)}"
    assert len(lifter.KERNEL_SPECS) == 47, f"expected 47 Lean-backed scalar specs, got {len(lifter.KERNEL_SPECS)}"
    assert lifter.KERNEL_SPECS["SNTRUPNTTMontMul_4P_P"].proc_name == "sntrup_ntt_mont_mul_4p_p"
    assert lifter.KERNEL_SPECS["X448CarryStep"].proc_name == "x448_carry_step"
    print("cryptoline static single-source AST guard PASS (simd_contracts.json + scalar_mvp.cl + phase2_scalar.cl)")


def _verify_lifted_scalar(
    arch: str,
    sym: str,
    spec_name: str,
    dump: str,
    vectors: list[tuple[int, ...]],
    oracle: object,
) -> None:
    insns = lifter.parse_objdump_func(dump, sym)
    if not insns:
        raise AssertionError(f"missing {sym} in {arch} ELF")
    cl = lifter.emit_zdsl(sym, arch, insns, spec_name=spec_name)
    _lint_cl_proc(cl, f"{spec_name}_{arch}")
    _, _, post_blk = _parse_cl_proc(cl)
    ebexp = _split_top_level(post_blk, "&&")[0].strip()
    if ebexp == "true":
        raise AssertionError(f"vacuous ebexp=true in lifted {spec_name} ({arch})")
    spec = lifter.KERNEL_SPECS[spec_name]
    for vec in vectors:
        in_map = {pname: (ty, val) for (ty, pname), val in zip(spec.params, vec)}
        got = _eval_cl_proc(cl, in_map, check_spec=True)
        want = oracle(*vec)
        if got != want:
            raise AssertionError(
                f"lifted {spec_name} ({arch}) mismatch on {vec}: got {got}, want {want}\n{cl}"
            )


def main() -> int:
    _test_static_single_source_guards()
    _test_negative_and_x86_edge_cases()
    oracles = _ref_oracles()
    root_p2 = _phase2_root_oracles()
    cons_p2 = _phase2_conservative_oracles()
    _verify_spec_scalar_cl(oracles)
    env = dict(os.environ)
    env["CGO_ENABLED"] = "0"
    env["GOOS"] = "linux"

    with tempfile.TemporaryDirectory() as tmp:
        for arch in ("amd64", "arm64"):
            elf = Path(tmp) / f"harness_{arch}"
            cons_elf = Path(tmp) / f"cons_harness_{arch}"
            env["GOARCH"] = arch
            subprocess.run(
                [
                    "go", "build", "-tags=cryptoline_harness",
                    "-o", str(elf), "./verify/cryptoline/harness",
                ],
                cwd=str(ROOT), env=env, check=True,
            )
            dump = subprocess.run(
                ["go", "tool", "objdump", "-s", r"gosuda\.org/pqc/internal/kernels\.", str(elf)],
                cwd=str(ROOT), env=env, check=True, capture_output=True, text=True,
            ).stdout

            cons_overlay = Path(tmp) / f"cons_overlay_{arch}.json"
            cons_virt = ROOT / "conservative" / "internal" / "kernels" / "clharness" / "main.go"
            cons_src = ROOT / "verify" / "cryptoline" / "harness" / "conservative_main.go.src"
            cons_overlay.write_text(
                json.dumps({"Replace": {str(cons_virt): str(cons_src)}}),
                encoding="utf-8",
            )
            subprocess.run(
                [
                    "go", "build", "-tags=cryptoline_harness",
                    "-overlay", str(cons_overlay),
                    "-o", str(cons_elf), "./internal/kernels/clharness",
                ],
                cwd=str(ROOT / "conservative"), env=env, check=True,
            )
            cons_dump = subprocess.run(
                ["go", "tool", "objdump", "-s", r"gosuda\.org/pqc/conservative/internal/kernels\.", str(cons_elf)],
                cwd=str(ROOT / "conservative"), env=env, check=True, capture_output=True, text=True,
            ).stdout

            for name, (vectors, oracle) in oracles.items():
                _verify_lifted_scalar(arch, f"gosuda.org/pqc/internal/kernels.{name}", name, dump, vectors, oracle)
            for name, (vectors, oracle) in root_p2.items():
                _verify_lifted_scalar(arch, f"gosuda.org/pqc/internal/kernels.{name}", name, dump, vectors, oracle)
            for spec_name, (go_sym, vectors, oracle) in cons_p2.items():
                _verify_lifted_scalar(
                    arch,
                    f"gosuda.org/pqc/conservative/internal/kernels.{go_sym}",
                    spec_name,
                    cons_dump,
                    vectors,
                    oracle,
                )

            _test_phase2_scalar_mutations(arch, dump, cons_dump, root_p2, cons_p2)
            _test_tampered_scalar_epilogues(arch, dump, cons_dump)
            _verify_simd_leaves(arch, elf, dump)
            total_scalars = len(oracles) + len(root_p2) + len(cons_p2)
            print(
                f"cryptoline lifter PASS: {total_scalars} scalar kernels + 6 Tier C SIMD leaves verified "
                f"(strict safety + lint + ebexp + rbexp + ELF ABI + negative mutations) on linux/{arch}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
