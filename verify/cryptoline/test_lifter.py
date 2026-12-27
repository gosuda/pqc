#!/usr/bin/env python3
"""Self-test for Layer 3 CryptoLine ELF lifter (go_to_zdsl.py + simd_lifter.py)
and Layer 0 exported spec/generated/scalar_mvp.cl.

Compiles real linked Linux amd64 and arm64 ELFs (WITHOUT -tags=purego, linking real
Tier C AVX2/NEON assembly leaves), lifts all 22 scalar kernels AND all 6 Tier C
NTT/INTT/BaseMul/Pointwise assembly leaves into strict CryptoLine (.cl) syntax,
executes ALL 22 spec procs + 22x2 lifted scalar procs + 6x2 lifted SIMD procs with:
  - @type declaration enforcement on first assignment
  - strict non-wrapping add/sub/mul overflow/underflow safety checks (matching cv)
  - carry/high-half wrapping semantics for adds/subs/mull
  - evaluation of every assert/assume statement and pre/postcondition ebexp & rbexp
  - bit-exact comparison against independent reference oracles
  - negative tests for overflow safety, dirty vector-register epilogues, unrecognized
    arm64 '?' instructions, vacuous all-zero SIMD output, and x86 prefix/CMOV edge cases."""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import go_to_zdsl as lifter  # noqa: E402
import simd_lifter  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]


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
            store(toks[1], (ua << cnt) if op == "shl" else (ua >> cnt))
        elif op == "shrs":
            ty1, a = read(toks[3])
            cnt = int(toks[4])
            bits = int(ty1[4:])
            ua = _u(a, bits)
            store(toks[1], ua >> cnt)
            store(toks[2], ua & ((1 << cnt) - 1))
        elif op == "sars":
            ty1, a = read(toks[3])
            cnt = int(toks[4])
            bits = int(ty1[4:])
            sa = _s(a, bits)
            store(toks[1], sa >> cnt)
            store(toks[2], sa & ((1 << cnt) - 1))
        elif op == "seteq":
            _, a = read(toks[2])
            _, b = read(toks[3])
            store(toks[1], 1 if a == b else 0)
        elif op == "cmov":
            _, c = read(toks[2])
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
    class _DummyElf:
        def read_bytes(self, vaddr: int, n: int) -> bytes:
            return bytes(n)

    dirty_amd64 = [
        lifter.Insn("0", "488b442408", "MOVQ", "8(SP), AX"),
        *[lifter.Insn(f"{i:x}", "c5fc57c0", "VPXOR", f"Y{i}, Y{i}, Y{i}") for i in range(16)],
        lifter.Insn("40", "c5fe6f00", "VMOVDQU", "(AX), Y0"),  # dirties Y0 after zeroing!
        lifter.Insn("44", "c5f877", "VZEROUPPER", ""),
        lifter.Insn("48", "c3", "RET", ""),
    ]
    try:
        simd_lifter.lift_simd_amd64(_DummyElf(), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", dirty_amd64)
        raise AssertionError("simd_lifter failed to reject dirty Y0 after earlier VPXOR")
    except ValueError as exc:
        if "dirty_ymms" not in str(exc):
            raise

    # Test arm64 fail-closed rejection of unknown raw-word '?' instruction and dirty V0.
    unknown_arm64 = [lifter.Insn("0", "00000000", "?", ""), lifter.Insn("4", "d65f03c0", "RET", "")]
    try:
        simd_lifter.lift_simd_arm64(_DummyElf(), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", unknown_arm64)
        raise AssertionError("simd_lifter failed to reject arm64 '?' raw-word instruction")
    except ValueError as exc:
        if "unsupported arm64 SIMD instruction ?" not in str(exc):
            raise

    dirty_arm64 = [
        lifter.Insn("0", "f94007e0", "MOVD", "8(RSP), R0"),
        *[lifter.Insn(f"{i:x}", "6e201c00", "VEOR", f"V{i}.B16, V{i}.B16, V{i}.B16") for i in range(32)],
        lifter.Insn("90", "4c407400", "VLD1", "(R0), [V0.H8]"),  # dirties V0 after zeroing!
        lifter.Insn("94", "d65f03c0", "RET", ""),
    ]
    try:
        simd_lifter.lift_simd_arm64(_DummyElf(), "gosuda.org/pqc/internal/kernels.mlkemNTTAsm", dirty_arm64)
        raise AssertionError("simd_lifter failed to reject dirty V0 after earlier VEOR")
    except ValueError as exc:
        if "dirty_vs" not in str(exc):
            raise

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
        spec = simd_lifter.SIMD_SPECS[name]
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


def main() -> int:
    _test_negative_and_x86_edge_cases()
    oracles = _ref_oracles()
    _verify_spec_scalar_cl(oracles)
    env = dict(os.environ)
    env["CGO_ENABLED"] = "0"
    env["GOOS"] = "linux"

    with tempfile.TemporaryDirectory() as tmp:
        for arch in ("amd64", "arm64"):
            elf = Path(tmp) / f"harness_{arch}"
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

            for name, (vectors, oracle) in oracles.items():
                sym = f"gosuda.org/pqc/internal/kernels.{name}"
                insns = lifter.parse_objdump_func(dump, sym)
                if not insns:
                    raise AssertionError(f"missing {sym} in {arch} ELF")
                cl = lifter.emit_zdsl(sym, arch, insns)
                _, _, post_blk = _parse_cl_proc(cl)
                ebexp = _split_top_level(post_blk, "&&")[0].strip()
                if ebexp == "true":
                    raise AssertionError(f"vacuous ebexp=true in lifted {sym} ({arch})")
                spec = lifter.KERNEL_SPECS[name]
                for vec in vectors:
                    in_map = {
                        pname: (ty, val)
                        for (ty, pname), val in zip(spec.params, vec)
                    }
                    got = _eval_cl_proc(cl, in_map, check_spec=True)
                    want = oracle(*vec)
                    if got != want:
                        raise AssertionError(
                            f"lifted {sym} ({arch}) mismatch on {vec}: got {got}, want {want}\n{cl}"
                        )

            _verify_simd_leaves(arch, elf, dump)
            print(
                f"cryptoline lifter PASS: {len(oracles)} scalar kernels + 6 Tier C SIMD leaves verified (strict safety + ebexp + rbexp) on linux/{arch}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
