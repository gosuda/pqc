#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
STUBS="$ROOT/verify/gobra/stubs"
REQUIRE_TOOLS=0

for arg in "$@"; do
  case "$arg" in
    --require-tools) REQUIRE_TOOLS=1 ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done

# Structural Layer 1 checks run even without gobra installed:
# 1. Verify module marker and stub presence for kernels, keccak, subtleext, and package siblings.
for f in \
  "$STUBS/go.mod" \
  "$STUBS/internal/kernels/scalar.gobra" \
  "$STUBS/internal/keccak/keccak.gobra" \
  "$STUBS/internal/subtleext/subtleext.gobra" \
  "$STUBS/internal/slicealias/alias.gobra" \
  "$STUBS/kem/mlkem/siblings.gobra" \
  "$STUBS/kem/mlkem/sample_deps.gobra" \
  "$STUBS/kem/mlkem/sample_iface.gobra" \
  "$STUBS/sign/mldsa/siblings.gobra" \
  "$STUBS/sign/mldsa/sign_leaves.gobra" \
  "$STUBS/sign/mldsa/sample_deps.gobra" \
  "$STUBS/sign/mldsa/sample_iface.gobra" \
  "$STUBS/sign/mldsa/verify_iface.gobra" \
  "$STUBS/conservative/go.mod" \
  "$STUBS/conservative/internal/kernels/scalar.gobra"; do
  test -s "$f"
done

# 2. Verify native .gobra syntax, synchronized bounds, struct layouts, and complete Gobra contracts
#    and loop invariants across all Gobra-verified core files.
python3 - "$ROOT" <<'PY'
import re, sys
from pathlib import Path
root = Path(sys.argv[1])

def extract_struct_fields(text: str, name: str) -> list[str]:
    m = re.search(rf"type\s+{re.escape(name)}\s+struct\s*\{{([^}}]*)\}}", text, re.S)
    if not m:
        raise SystemExit(f"struct {name} not found")
    fields = []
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

# Validate native bare Gobra syntax in ALL .gobra stub files (reject commented specs, multi-return pure,
# and reserved Gobra keywords acc/in used as parameter or variable identifiers).
stub_files = (
    "verify/gobra/stubs/internal/kernels/scalar.gobra",
    "verify/gobra/stubs/internal/keccak/keccak.gobra",
    "verify/gobra/stubs/internal/subtleext/subtleext.gobra",
    "verify/gobra/stubs/internal/slicealias/alias.gobra",
    "verify/gobra/stubs/kem/mlkem/siblings.gobra",
    "verify/gobra/stubs/kem/mlkem/sample_deps.gobra",
    "verify/gobra/stubs/kem/mlkem/sample_iface.gobra",
    "verify/gobra/stubs/sign/mldsa/siblings.gobra",
    "verify/gobra/stubs/sign/mldsa/sign_leaves.gobra",
    "verify/gobra/stubs/sign/mldsa/sample_deps.gobra",
    "verify/gobra/stubs/sign/mldsa/sample_iface.gobra",
    "verify/gobra/stubs/sign/mldsa/verify_iface.gobra",
    "verify/gobra/stubs/conservative/internal/kernels/scalar.gobra",
)
multi_ret_pure_re = re.compile(r"^\s*pure\s+func\s+[^(\n]+\([^)]*\)\s*\([^)]*,[^)]*\)", re.M)
reserved_ident_re = re.compile(r"(?:\bvar\s+(?:[A-Za-z0-9_]+\s*,\s*)*(?:acc|in)\b|(?:\(|,\s*)(?:acc|in)(?:\s*,|\s+(?:\*|\[|\w))|\b(?:acc|in)\s*(?:,\s*[A-Za-z0-9_]+\s*)*:=|^\s*(?:acc|in)(?:\s*,|\s+(?:\*|\[|\w)))")
for rel in stub_files:
    stxt = (root / rel).read_text(encoding="utf-8")
    if "<==>" in stxt:
        raise SystemExit(f"unsupported Gobra operator '<==>' in {rel}")
    for line_no, line in enumerate(stxt.splitlines(), 1):
        stripped = line.lstrip()
        if stripped.startswith(("// requires", "// ensures", "//@", "// pure")):
            raise SystemExit(f"invalid commented Gobra annotation in {rel}:{line_no}: {line.strip()}")
        code_part = line.split("//", 1)[0]
        if not stripped.startswith(("requires", "ensures")) and reserved_ident_re.search(code_part):
            raise SystemExit(f"reserved Gobra keyword (acc/in) used as identifier in {rel}:{line_no}: {line.strip()}")
    if multi_ret_pure_re.search(stxt):
        raise SystemExit(f"invalid multi-return pure func in {rel}")

# Check keccak.gobra matches real internal/keccak Sponge and Sponge4x struct layouts and returns all slice perms.
keccak_stub = (root / "verify/gobra/stubs/internal/keccak/keccak.gobra").read_text(encoding="utf-8")
keccak_go = (root / "internal/keccak/keccak.go").read_text(encoding="utf-8")
shake4x_go = (root / "internal/keccak/shake4x.go").read_text(encoding="utf-8")
if extract_struct_fields(keccak_stub, "Sponge") != extract_struct_fields(keccak_go, "Sponge"):
    raise SystemExit("keccak.gobra Sponge struct fields do not match internal/keccak/keccak.go")
if extract_struct_fields(keccak_stub, "Sponge4x") != extract_struct_fields(shake4x_go, "Sponge4x"):
    raise SystemExit("keccak.gobra Sponge4x struct fields do not match internal/keccak/shake4x.go")
if "ensures acc(&s)" in keccak_stub:
    raise SystemExit("invalid acc(&s) on value return in keccak.gobra")
for block in keccak_stub.split("\n\n"):
    if "func (" not in block and "func " not in block:
        continue
    req_slices = set(re.findall(r"requires\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
    ens_slices = set(re.findall(r"ensures\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
    missing = req_slices - ens_slices
    if missing:
        raise SystemExit(f"keccak.gobra leaks slice permissions {sorted(missing)} in:\n{block}")

# Check ExportGobra.lean and scalar.gobra stay synchronized, including widened MLKEMBaseMulAccum & MLKEMPolyDecode12 bounds.
export_lean = (root / "spec/lean4/Spec/ExportGobra.lean").read_text(encoding="utf-8")
scalar_gobra = (root / "verify/gobra/stubs/internal/kernels/scalar.gobra").read_text(encoding="utf-8")
for must_have in (
    "-16383 <= f[i] && f[i] <= 16383",
    "-16383 <= dst[i] && dst[i] <= 16383",
    "-4095 <= a[i] && a[i] <= 4095",
    "0 <= dst[i] && dst[i] < 4096",
    "-2139095040 <= dst[i] && dst[i] <= 2139095040",
):
    if must_have not in export_lean or must_have not in scalar_gobra:
        raise SystemExit(f"ExportGobra.lean / scalar.gobra missing bound {must_have!r}")

# Check promoted sampling functions are verified in real Go code (not stubbed in siblings.gobra)
# and carry exact coefficient-bound postconditions.
mlkem_sib = (root / "verify/gobra/stubs/kem/mlkem/siblings.gobra").read_text(encoding="utf-8")
for forbidden in ("func sampleNTT(", "func prfCBD(", "func (mb *matBatch) push(", "func (mb *matBatch) flush4("):
    if forbidden in mlkem_sib:
        raise SystemExit(f"kem/mlkem/siblings.gobra must not stub promoted sampler {forbidden!r}")
mlkem_sample = (root / "kem/mlkem/core_verified_sample.go").read_text(encoding="utf-8")
for must in (
    "0 <= res[n] && res[n] < 3329",
    "0 <= mat[i][j][n] && mat[i][j][n] < 3329",
    "-2 <= res[n] && res[n] <= 2",
    "-3 <= res[n] && res[n] <= 3",
):
    if must not in mlkem_sample:
        raise SystemExit(f"kem/mlkem/core_verified_sample.go missing bound {must!r}")

mldsa_sib = (root / "verify/gobra/stubs/sign/mldsa/siblings.gobra").read_text(encoding="utf-8")
for forbidden in (
    "func rejNTTPoly(",
    "func rejNTTPoly4x(",
    "func rejBoundedPoly(",
    "func sampleInBall(",
    "func expandMaskVec(",
):
    if forbidden in mldsa_sib:
        raise SystemExit(f"sign/mldsa/siblings.gobra must not stub promoted sampler {forbidden!r}")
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
        raise SystemExit(f"sign/mldsa/core_verified_verify.go missing contract {must!r}")

# Strict anti-drift contract-mirror gate for modular Gobra interface/dependency stubs:
# every const, type, struct, and func declaration + contract in each *_iface.gobra / *_deps.gobra
# file MUST match a Gobra-proved declaration in the corresponding production Go file(s)
# character-for-character (modulo the /*@ ... @*/ comment wrapper in Go).
def parse_go_proved_decls(go_texts: list[tuple[str, str]]):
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
                body = []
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
                # Walk backwards past blank lines to find the immediately preceding /*@ ... @*/ contract.
                k = i - 1
                while k >= 0 and lines[k].strip() == "":
                    k -= 1
                spec_lines: list[str] = []
                if k >= 0 and lines[k].strip() == "@*/":
                    end_k = k
                    k -= 1
                    while k >= 0 and lines[k].strip() != "/*@":
                        k -= 1
                    if k < 0:
                        raise SystemExit(f"unterminated /*@ contract before {sig!r} in {src_rel}")
                    spec_lines = [ln.rstrip() for ln in lines[k + 1 : end_k] if ln.strip() != ""]
                m_fn = re.match(r"^func\s+(?:\([^)]+\)\s+)?([A-Za-z0-9_]+)\(", sig)
                if m_fn:
                    key = sig.split("(", 1)[0].strip() if sig.startswith("func (") else m_fn.group(1)
                    if sig.startswith("func ("):
                        m_meth = re.match(r"^func\s+\([^)]+\s+(\*?[A-Za-z0-9_]+)\)\s+([A-Za-z0-9_]+)\(", sig)
                        if m_meth:
                            key = f"({m_meth.group(1)}).{m_meth.group(2)}"
                    funcs[key] = (spec_lines, sig)
            i += 1
    return consts, type_aliases, structs, funcs

def verify_gobra_mirror(mirror_rel: str, source_rels: tuple[str, ...]):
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
                raise SystemExit(f"orphan contract block before blank line in {mirror_rel}:{i + 1}")
            i += 1
            continue
        m_const_one = re.match(r"^const\s+([A-Za-z0-9_]+)\s*=\s*(.+)$", s)
        if m_const_one:
            if pending_spec:
                raise SystemExit(f"unexpected contract before const in {mirror_rel}:{i + 1}")
            name, val = m_const_one.group(1), m_const_one.group(2).strip()
            if src_consts.get(name) != val:
                raise SystemExit(f"mirror const drift in {mirror_rel}: const {name} = {val!r} != {src_consts.get(name)!r}")
            seen_any = True
            i += 1
            continue
        if s == "const (":
            if pending_spec:
                raise SystemExit(f"unexpected contract before const block in {mirror_rel}:{i + 1}")
            i += 1
            while i < len(lines) and lines[i].strip() != ")":
                cs = lines[i].split("//", 1)[0].strip()
                if cs:
                    mc = re.match(r"^([A-Za-z0-9_]+)\s*=\s*(.+)$", cs)
                    if not mc:
                        raise SystemExit(f"unparsed const line in {mirror_rel}:{i + 1}: {lines[i]!r}")
                    name, val = mc.group(1), mc.group(2).strip()
                    if src_consts.get(name) != val:
                        raise SystemExit(f"mirror const drift in {mirror_rel}: {name} = {val!r} != {src_consts.get(name)!r}")
                    seen_any = True
                i += 1
            if i >= len(lines):
                raise SystemExit(f"unterminated const block in {mirror_rel}")
            i += 1
            continue
        m_alias = re.match(r"^type\s+([A-Za-z0-9_]+)\s*=\s*(.+)$", s)
        if m_alias:
            if pending_spec:
                raise SystemExit(f"unexpected contract before type alias in {mirror_rel}:{i + 1}")
            name, rhs = m_alias.group(1), m_alias.group(2).strip()
            if src_aliases.get(name) != rhs:
                raise SystemExit(f"mirror type alias drift in {mirror_rel}: type {name} = {rhs!r} != {src_aliases.get(name)!r}")
            seen_any = True
            i += 1
            continue
        m_struct = re.match(r"^type\s+([A-Za-z0-9_]+)\s+struct\s*\{$", s)
        if m_struct:
            if pending_spec:
                raise SystemExit(f"unexpected contract before struct in {mirror_rel}:{i + 1}")
            sname = m_struct.group(1)
            body = []
            i += 1
            while i < len(lines) and lines[i].strip() != "}":
                fs = lines[i].split("//", 1)[0].strip()
                if fs:
                    body.append(re.sub(r"\s+", " ", fs))
                i += 1
            if i >= len(lines):
                raise SystemExit(f"unterminated struct {sname} in {mirror_rel}")
            if src_structs.get(sname) != body:
                raise SystemExit(f"mirror struct drift in {mirror_rel} for {sname}: {body!r} != {src_structs.get(sname)!r}")
            seen_any = True
            i += 1
            continue
        if s.startswith(("requires", "ensures", "decreases", "preserves", "pure")):
            if s.startswith("pure func "):
                raise SystemExit(f"pure func in mirror {mirror_rel}:{i + 1} must put pure on its own line to match Go /*@ pure @*/")
            pending_spec.append(raw.rstrip())
            i += 1
            continue
        if raw.startswith("func "):
            sig = raw.rstrip()
            if not pending_spec:
                raise SystemExit(f"mirror func {sig!r} in {mirror_rel}:{i + 1} has empty contract")
            m_meth = re.match(r"^func\s+\([^)]+\s+(\*?[A-Za-z0-9_]+)\)\s+([A-Za-z0-9_]+)\(", sig)
            if m_meth:
                key = f"({m_meth.group(1)}).{m_meth.group(2)}"
            else:
                m_fn = re.match(r"^func\s+([A-Za-z0-9_]+)\(", sig)
                if not m_fn:
                    raise SystemExit(f"unparsed func signature in {mirror_rel}:{i + 1}: {sig!r}")
                key = m_fn.group(1)
            if key not in src_funcs:
                raise SystemExit(f"mirror func {key!r} in {mirror_rel} not found in proved sources {source_rels}")
            src_spec, src_sig = src_funcs[key]
            if sig != src_sig:
                raise SystemExit(f"mirror signature drift for {key} in {mirror_rel}:\n  mirror: {sig!r}\n  source: {src_sig!r}")
            if pending_spec != src_spec:
                raise SystemExit(f"mirror contract drift for {key} in {mirror_rel}:\n  mirror: {pending_spec!r}\n  source: {src_spec!r}")
            pending_spec = []
            seen_any = True
            i += 1
            continue
        raise SystemExit(f"unrecognized declaration in mirror {mirror_rel}:{i + 1}: {raw!r}")
    if pending_spec:
        raise SystemExit(f"trailing orphan contract in {mirror_rel}: {pending_spec!r}")
    if not seen_any:
        raise SystemExit(f"empty mirror file {mirror_rel}")

mirror_specs = (
    ("verify/gobra/stubs/kem/mlkem/sample_deps.gobra", ("kem/mlkem/core_verified.go",)),
    ("verify/gobra/stubs/kem/mlkem/sample_iface.gobra", ("kem/mlkem/core_verified_sample.go",)),
    ("verify/gobra/stubs/sign/mldsa/sample_deps.gobra", ("sign/mldsa/core_verified.go",)),
    ("verify/gobra/stubs/sign/mldsa/sample_iface.gobra", ("sign/mldsa/core_verified_sample.go",)),
    ("verify/gobra/stubs/sign/mldsa/verify_iface.gobra", ("sign/mldsa/core_verified.go", "sign/mldsa/core_verified_sample.go")),
)
for mirror_rel, source_rels in mirror_specs:
    verify_gobra_mirror(mirror_rel, source_rels)

# Fail closed if any untracked .gobra stub appears under kem/mlkem or sign/mldsa.
expected_pkg_stubs = {
    "verify/gobra/stubs/kem/mlkem/siblings.gobra",
    "verify/gobra/stubs/kem/mlkem/sample_deps.gobra",
    "verify/gobra/stubs/kem/mlkem/sample_iface.gobra",
    "verify/gobra/stubs/sign/mldsa/siblings.gobra",
    "verify/gobra/stubs/sign/mldsa/sign_leaves.gobra",
    "verify/gobra/stubs/sign/mldsa/sample_deps.gobra",
    "verify/gobra/stubs/sign/mldsa/sample_iface.gobra",
    "verify/gobra/stubs/sign/mldsa/verify_iface.gobra",
}
actual_pkg_stubs = {
    p.relative_to(root).as_posix()
    for d in ("verify/gobra/stubs/kem/mlkem", "verify/gobra/stubs/sign/mldsa")
    for p in (root / d).glob("*.gobra")
}
if actual_pkg_stubs != expected_pkg_stubs:
    raise SystemExit(f"unexpected .gobra files in kem/mlkem or sign/mldsa: {sorted(actual_pkg_stubs ^ expected_pkg_stubs)}")

# Check ExportPhase2.lean and conservative/internal/kernels/scalar.gobra stay byte-synchronized.
export_p2 = (root / "spec/lean4/Spec/ExportPhase2.lean").read_text(encoding="utf-8")
cons_gobra = (root / "verify/gobra/stubs/conservative/internal/kernels/scalar.gobra").read_text(encoding="utf-8")
for must_have in (
    "ensures -1 <= r && r <= 1",
    "ensures  -2295 <= r && r <= 2295",
    "ensures  r < 17669",
    "requires acc(dst) && acc(src) && dst != src",
):
    if must_have not in export_p2 or must_have not in cons_gobra:
        raise SystemExit(f"ExportPhase2.lean / conservative scalar.gobra missing bound {must_have!r}")

# Enforce EVERY function in all verified core files has a complete /*@ ... @*/ contract,
# EVERY for loop has a preceding //@ invariant, and no unsupported === slice operator appears.
func_re = re.compile(r"^func\s+(?:\([^)]+\)\s+)?([A-Za-z0-9_]+)\(")
for_re = re.compile(r"^\s*for\b")
verified_files = (
    ("kem/mlkem/core_verified.go", 5, 1),
    ("kem/mlkem/core_verified_codec.go", 5, 1),
    ("kem/mlkem/core_verified_sample.go", 8, 5),
    ("sign/mldsa/core_verified.go", 5, 1),
    ("sign/mldsa/core_verified_sign.go", 5, 1),
    ("sign/mldsa/core_verified_verify.go", 10, 5),
    ("sign/mldsa/core_verified_sample.go", 10, 8),
    ("conservative/sign/stateful/internal/statecore/reservation_core.go", 6, 0),
    ("authbox/statemachine_core.go", 8, 0),
    ("internal/cascade/statemachine_core.go", 6, 0),
    ("exp/cascade/statemachine_core.go", 6, 0),
    ("internal/slicealias/prospective.go", 1, 0),
)
for rel, min_fns, min_loops in verified_files:
    txt = (root / rel).read_text(encoding="utf-8")
    if "===" in txt:
        raise SystemExit(f"unsupported Gobra slice operator '===' in {rel}")
    if "<==>" in txt:
        raise SystemExit(f"unsupported Gobra operator '<==>' in {rel}")
    code = "\n".join(line.split("//", 1)[0] for line in txt.splitlines())
    for bad in ('"runtime"', '"sync"', '"crypto/subtle"', "clear(", "for range ", ":= range "):
        if bad in code:
            raise SystemExit(f"gobra subset violation in {rel}: contains {bad!r}")
    for line_no, cl in enumerate(code.splitlines(), 1):
        if reserved_ident_re.search(cl):
            raise SystemExit(f"reserved Gobra keyword (acc/in) used as Go identifier in {rel}:{line_no}: {cl.strip()}")
    if "ensures  forall i int :: 0 <= i && i < len(out) ==> true" in txt:
        raise SystemExit(f"vacuous Gobra postcondition in {rel}")
    lines = txt.splitlines()
    fn_count = 0
    loop_count = 0
    for idx, line in enumerate(lines):
        m = func_re.match(line)
        if m:
            fn_count += 1
            fn = m.group(1)
            header = "\n".join(lines[max(0, idx - 26):idx])
            has_pure = ("/*@ pure @*/" in header) or ("/*@\npure\n" in header and "@*/" in header) or ("/*@ pure\n" in header and "@*/" in header)
            has_req_ens = "/*@" in header and "requires" in header and "ensures" in header and "@*/" in header
            if not (has_pure or has_req_ens):
                raise SystemExit(f"missing /*@ ... @*/ Gobra contract on {fn} in {rel}")
        if for_re.match(line):
            loop_count += 1
            prev = lines[idx - 1].lstrip() if idx > 0 else ""
            if not prev.startswith("//@ invariant "):
                raise SystemExit(f"missing //@ invariant before for loop at {rel}:{idx + 1}: {line.strip()}")
    if fn_count < min_fns:
        raise SystemExit(f"unexpectedly low function count ({fn_count}) in {rel}")
    if loop_count < min_loops:
        raise SystemExit(f"unexpectedly low loop count ({loop_count}) in {rel}")

# Verify reservation_core.go enforces monotonic Reserve and disjoint SplitRange postconditions.
res_txt = (root / "conservative/sign/stateful/internal/statecore/reservation_core.go").read_text(encoding="utf-8")
for must in (
    "next.NextIndex > st.NextIndex && next.NextIndex <= st.MaxIndex",
    "newParent.MaxIndex <= child.NextIndex && child.NextIndex < child.MaxIndex",
):
    if must not in res_txt:
        raise SystemExit(f"conservative/sign/stateful/internal/statecore/reservation_core.go missing contract {must!r}")

# Verify authbox/statemachine_core.go enforces AEAD-first, monotonic ChunkSeq, and Rekey invariance.
auth_sm = (root / "authbox/statemachine_core.go").read_text(encoding="utf-8")
for must in (
    "!aeadOK ==> (!res.CallVerify && res.ZeroizePT && res.ErrCode == errCodeOpenFailed)",
    "next.ChunkSeq == st.ChunkSeq + 1",
    "next.ChunkSeq == st.ChunkSeq",
):
    if must not in auth_sm:
        raise SystemExit(f"authbox/statemachine_core.go missing contract {must!r}")

# Verify sampleMatrixA loop invariants and polyAdd overflow preconditions exist.
mlkem_txt = (root / "kem/mlkem/core_verified.go").read_text(encoding="utf-8")
if "-16383 <= a[i] && a[i] <= 16383" not in mlkem_txt:
    raise SystemExit("kem/mlkem/core_verified.go missing polyAdd overflow precondition")
if "//@ invariant 0 <= r && r <= k" not in mlkem_txt:
    raise SystemExit("kem/mlkem/core_verified.go missing sampleMatrixA loop invariant")

# Verify internal/slicealias/prospective.go is byte-identical across all 3 modules and
# alias.gobra carries non-empty slice disjointness postconditions without leaking slice perms.
prospective_paths = (
    "internal/slicealias/prospective.go",
    "conservative/internal/slicealias/prospective.go",
    "exp/internal/slicealias/prospective.go",
)
prospective_ref = (root / prospective_paths[0]).read_bytes()
for rel in prospective_paths[1:]:
    if (root / rel).read_bytes() != prospective_ref:
        raise SystemExit(f"slicealias prospective.go drift: {rel} differs from {prospective_paths[0]}")
alias_stub = (root / "verify/gobra/stubs/internal/slicealias/alias.gobra").read_text(encoding="utf-8")
for must in (
    "acc(&x[i], 1/8)",
    "acc(&y[j], 1/8)",
    "&x[i] != &y[j]",
    "&x[0] == &y[0]",
):
    if must not in alias_stub:
        raise SystemExit(f"internal/slicealias/alias.gobra missing strengthened contract {must!r}")
for block in alias_stub.split("\n\n"):
    if "func " not in block:
        continue
    req_slices = set(re.findall(r"requires\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
    ens_slices = set(re.findall(r"ensures\s+.*acc\(&([A-Za-z0-9_]+)\[", block))
    missing = req_slices - ens_slices
    if missing:
        raise SystemExit(f"alias.gobra leaks slice permissions {sorted(missing)} in:\n{block}")

print("gobra native stubs, module marker, full-file contracts, and all-loop invariants PASS")
PY

if ! command -v gobra >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "gobra FAIL: gobra not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "gobra: gobra not found in PATH; verified stubs and full Gobra-subset contracts"
  exit 0
fi

TMPDIR_GOBRA="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_GOBRA"' EXIT

PIDS=()
LABELS=()
LOGS=()

launch_gobra_target() {
  local label="$1"
  local safe="${label//\//_}"
  local log="$TMPDIR_GOBRA/${safe}.log"
  shift
  LABELS+=("$label")
  LOGS+=("$log")
  (
    local t0=$SECONDS
    local rc=0
    echo "=== gobra: verifying $label ==="
    if command -v timeout >/dev/null 2>&1; then
      timeout 480 gobra "$@" || rc=$?
    else
      gobra "$@" || rc=$?
    fi
    echo "=== gobra: $label finished (rc=$rc, $((SECONDS - t0))s) ==="
    exit "$rc"
  ) >"$log" 2>&1 &
  PIDS+=("$!")
}

run_gobra_serial() {
  local label="$1"
  shift
  local t0=$SECONDS
  local rc=0
  echo "=== gobra: verifying $label ==="
  if command -v timeout >/dev/null 2>&1; then
    timeout 900 gobra "$@" || rc=$?
  else
    gobra "$@" || rc=$?
  fi
  echo "=== gobra: $label finished (rc=$rc, $((SECONDS - t0))s) ==="
  if [ "$rc" -eq 0 ]; then
    echo "gobra PASS: $label"
  else
    echo "gobra FAIL: $label (rc=$rc)" >&2
    GOBRA_RC=1
  fi
}

wait_gobra_batch() {
  for idx in "${!PIDS[@]}"; do
    label="${LABELS[$idx]}"
    log="${LOGS[$idx]}"
    if wait "${PIDS[$idx]}"; then
      cat "$log"
      echo "gobra PASS: $label"
    else
      rc=$?
      cat "$log" >&2
      echo "gobra FAIL: $label (rc=$rc)" >&2
      GOBRA_RC=1
    fi
  done
  PIDS=()
  LABELS=()
  LOGS=()
}

GOBRA_RC=0
launch_gobra_target "authbox" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/authbox/statemachine_core.go"
launch_gobra_target "conservative/statecore" --module gosuda.org/pqc/conservative -I "$STUBS/conservative" -i "$ROOT/conservative/sign/stateful/internal/statecore/reservation_core.go"
launch_gobra_target "internal/cascade" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/internal/cascade/statemachine_core.go"
launch_gobra_target "exp/cascade" --module gosuda.org/pqc/exp -I "$STUBS" -i "$ROOT/exp/cascade/statemachine_core.go"
launch_gobra_target "internal/slicealias" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/internal/slicealias/prospective.go" "$STUBS/internal/slicealias/alias.gobra"
wait_gobra_batch

# Modular parallel batch for promoted ML-KEM/ML-DSA samplers and ML-DSA verifier
# (their exported contracts are mirrored character-for-character into *_iface.gobra above).
launch_gobra_target "kem/mlkem/sample" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/kem/mlkem/core_verified_sample.go" "$STUBS/kem/mlkem/siblings.gobra" "$STUBS/kem/mlkem/sample_deps.gobra"
launch_gobra_target "sign/mldsa/sample" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/sign/mldsa/core_verified_sample.go" "$STUBS/sign/mldsa/siblings.gobra" "$STUBS/sign/mldsa/sample_deps.gobra"
launch_gobra_target "sign/mldsa/verify" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/sign/mldsa/core_verified_verify.go" "$STUBS/sign/mldsa/siblings.gobra" "$STUBS/sign/mldsa/verify_iface.gobra"
wait_gobra_batch

run_gobra_serial "kem/mlkem/core" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/kem/mlkem/core_verified.go" "$ROOT/kem/mlkem/core_verified_codec.go" "$STUBS/kem/mlkem/siblings.gobra" "$STUBS/kem/mlkem/sample_iface.gobra"
run_gobra_serial "sign/mldsa/core" --module gosuda.org/pqc -I "$STUBS" -i "$ROOT/sign/mldsa/core_verified.go" "$ROOT/sign/mldsa/core_verified_sign.go" "$STUBS/sign/mldsa/siblings.gobra" "$STUBS/sign/mldsa/sign_leaves.gobra" "$STUBS/sign/mldsa/sample_iface.gobra"

if [ "$GOBRA_RC" -ne 0 ]; then
  exit "$GOBRA_RC"
fi
echo "gobra PASS"
