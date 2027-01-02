#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
REQUIRE_TOOLS=0
SHARD="all"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --require-tools)
      REQUIRE_TOOLS=1
      shift
      ;;
    --shard)
      if [ "$#" -lt 2 ]; then
        echo "missing value for --shard (expected core, conservative, exp, or all)" >&2
        exit 2
      fi
      SHARD="$2"
      shift 2
      ;;
    --shard=*)
      SHARD="${1#--shard=}"
      shift
      ;;
    *)
      echo "unknown option: $1" >&2
      exit 2
      ;;
  esac
done

case "$SHARD" in
  core|conservative|exp)
    SHARDS=("$SHARD")
    ;;
  all)
    SHARDS=("core" "conservative" "exp")
    ;;
  *)
    echo "unknown shard: $SHARD (expected core, conservative, exp, or all)" >&2
    exit 2
    ;;
esac

TMP="$(mktemp -d /tmp/pqc-binsec-XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

HAS_BINSEC=0
if command -v binsec >/dev/null 2>&1; then
  HAS_BINSEC=1
elif [ "$REQUIRE_TOOLS" -eq 1 ]; then
  echo "binsec FAIL: binsec not found in PATH (--require-tools)" >&2
  exit 1
fi

BINSEC_JOBS="${BINSEC_JOBS:-2}"
BINSEC_TIMEOUT="${BINSEC_TIMEOUT:-120}"
BINSEC_QUEUE="$TMP/binsec_jobs.txt"
: > "$BINSEC_QUEUE"

MANIFEST_FLAT="$TMP/manifest_flat.tsv"
BUILD_UNITS="$TMP/build_units.tsv"

# Parse and strictly validate selected shard manifest(s).
python3 - "$ROOT" "$MANIFEST_FLAT" "$BUILD_UNITS" "${SHARDS[@]}" <<'PY'
import re
import sys
from pathlib import Path

root = Path(sys.argv[1])
flat_out = Path(sys.argv[2])
units_out = Path(sys.argv[3])
shards = sys.argv[4:]

valid_build_modes = {"purego", "default"}
valid_target_modes = {"scalar", "ptr", "abi0_ptr"}
scalar_tok_re = re.compile(r"^[SP]$")
ptr_tok_re = re.compile(r"^[SPC]:([1-9][0-9]*)$")

rows: list[tuple[str, str, str, str, str, str]] = []
seen_keys: set[tuple[str, str, str]] = set()
seen_units: list[tuple[str, str]] = []
seen_unit_set: set[tuple[str, str]] = set()

for shard in shards:
    manifest = root / "verify" / "binsec" / "shards" / f"{shard}.txt"
    if not manifest.is_file():
        raise SystemExit(f"binsec FAIL: missing shard manifest {manifest}")
    shard_count = 0
    for lineno, raw in enumerate(manifest.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split("|")
        if len(parts) != 5 or any(not p for p in parts):
            raise SystemExit(
                f"binsec FAIL: {manifest}:{lineno}: expected 5 non-empty '|'-delimited fields, got {raw!r}"
            )
        build_mode, pkg, target_mode, sym, arg_spec = parts
        if build_mode not in valid_build_modes:
            raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid build_mode {build_mode!r}")
        if not pkg.startswith("./") or ".." in pkg.split("/"):
            raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid pkg {pkg!r}")
        if target_mode not in valid_target_modes:
            raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid target_mode {target_mode!r}")
        if not sym.startswith("gosuda.org/pqc/") or "." not in sym[len("gosuda.org/pqc/"):]:
            raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid symbol {sym!r}")
        tokens = arg_spec.split(",")
        if not tokens or len(tokens) > 9:
            raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid arg_spec count in {arg_spec!r}")
        if target_mode == "scalar":
            if any(not scalar_tok_re.match(tok) for tok in tokens):
                raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid scalar arg_spec {arg_spec!r}")
        else:
            if any(not ptr_tok_re.match(tok) for tok in tokens):
                raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: invalid ptr arg_spec {arg_spec!r}")
        key = (build_mode, pkg, sym)
        if key in seen_keys:
            raise SystemExit(f"binsec FAIL: {manifest}:{lineno}: duplicate entry {key}")
        seen_keys.add(key)
        unit = (build_mode, pkg)
        if unit not in seen_unit_set:
            seen_unit_set.add(unit)
            seen_units.append(unit)
        rows.append((shard, build_mode, pkg, target_mode, sym, arg_spec))
        shard_count += 1
    if shard_count == 0:
        raise SystemExit(f"binsec FAIL: shard manifest {manifest} is empty")

flat_out.write_text("\n".join("\t".join(r) for r in rows) + "\n", encoding="utf-8")
units_out.write_text("\n".join("\t".join(u) for u in seen_units) + "\n", encoding="utf-8")
print(f"binsec: loaded {len(rows)} target(s) across {len(seen_units)} build unit(s) for shard={','.join(shards)}")
PY

run_one_binsec_job() {
  local sym="$1"
  local arch="$2"
  local addr="$3"
  local script="$4"
  local elf="$5"
  local out rc=0
  if command -v timeout >/dev/null 2>&1; then
    out="$(timeout "$BINSEC_TIMEOUT" binsec -sse -checkct -sse-depth 50000000 -sse-script "$script" "$elf" 2>&1)" || rc=$?
  else
    out="$(binsec -sse -checkct -sse-depth 50000000 -sse-script "$script" "$elf" 2>&1)" || rc=$?
  fi
  if [ "$rc" -ne 0 ]; then
    printf 'binsec FAIL [%s on linux/%s (%s)] (rc=%d):\n%s\n' "$sym" "$arch" "$addr" "$rc" "$(printf '%s\n' "$out" | tail -n 30)" >&2
    return 1
  fi
  if ! printf '%s\n' "$out" | grep -q 'Program status is : secure'; then
    printf 'binsec FAIL [%s on linux/%s]: did not report Program status is : secure:\n%s\n' "$sym" "$arch" "$(printf '%s\n' "$out" | tail -n 30)" >&2
    return 1
  fi
  if printf '%s\n' "$out" | grep -qE 'assert.*failed|Program status is : (insecure|unknown)|uninterpreted|Cut path|Threat to completeness|unknown[[:space:]]+[1-9]'; then
    printf 'binsec FAIL [%s on linux/%s]: failed assert, cut/unknown paths, or uninterpreted instruction:\n%s\n' "$sym" "$arch" "$(printf '%s\n' "$out" | tail -n 30)" >&2
    return 1
  fi
  if printf '%s\n' "$out" | grep -qiE '(pending paths|discontinued paths|failed assertions)[[:space:]]+0*[1-9]|completed/cut paths[[:space:]]+[0-9]+/0*[1-9]'; then
    printf 'binsec FAIL [%s on linux/%s]: non-zero pending, discontinued, cut, or failed-assertion paths reported:\n%s\n' "$sym" "$arch" "$(printf '%s\n' "$out" | tail -n 30)" >&2
    return 1
  fi
  if printf '%s\n' "$out" | grep -qiE 'completed/cut paths[[:space:]]+0([^0-9]|$)|0 visited path' || \
     ! printf '%s\n' "$out" | grep -qiE 'completed/cut paths[[:space:]]+[1-9][0-9]*(/0)?([[:space:]]|$)' || \
     ! printf '%s\n' "$out" | grep -qiE 'pending paths[[:space:]]+0([[:space:]]|$)' || \
     ! printf '%s\n' "$out" | grep -qiE 'discontinued paths[[:space:]]+0([[:space:]]|$)' || \
     ! printf '%s\n' "$out" | grep -qiE 'failed assertions[[:space:]]+0([[:space:]]|$)'; then
    printf 'binsec FAIL [%s on linux/%s]: 0 completed paths or incomplete exploration summary:\n%s\n' "$sym" "$arch" "$(printf '%s\n' "$out" | tail -n 30)" >&2
    return 1
  fi
  printf 'binsec PASS [%s on linux/%s (%s)]\n' "$sym" "$arch" "$addr"
}
export -f run_one_binsec_job
export BINSEC_TIMEOUT

UNIT_SEQ=0
for arch in amd64 arm64; do
  while IFS=$'\t' read -r build_mode pkg; do
    [ -n "$build_mode" ] || continue
    UNIT_SEQ=$((UNIT_SEQ + 1))
    pkg_slug="$(echo "${pkg#./}" | tr '/' '_')"
    elf="$TMP/elf_${UNIT_SEQ}_${arch}_${build_mode}_${pkg_slug}.test"
    if [ "$build_mode" = "purego" ]; then
      (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$elf" "$pkg")
    else
      (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -c -o "$elf" "$pkg")
    fi

    objdump_out="$TMP/objdump_${UNIT_SEQ}_${arch}_${build_mode}_${pkg_slug}.txt"
    go tool objdump -s '^gosuda\.org/pqc/' "$elf" > "$objdump_out"

    python3 - "$ROOT" "$TMP" "$arch" "$build_mode" "$pkg" "$elf" "$objdump_out" "$MANIFEST_FLAT" "$BINSEC_QUEUE" "$HAS_BINSEC" "$UNIT_SEQ" <<'PY'
import collections
import re
import struct
import sys
from pathlib import Path

(
    root_s,
    tmp_s,
    arch,
    build_mode,
    pkg,
    elf_s,
    objdump_s,
    manifest_s,
    queue_s,
    has_binsec_s,
    unit_seq_s,
) = sys.argv[1:]

root = Path(root_s)
tmp = Path(tmp_s)
elf_path = Path(elf_s)
objdump_path = Path(objdump_s)
has_binsec = int(has_binsec_s) == 1

# 1. Pure-Python ELF64 symbol table reader (independent of host binutils/nm).
data = elf_path.read_bytes()
e_shoff = struct.unpack_from("<Q", data, 40)[0]
e_shentsize, e_shnum = struct.unpack_from("<HH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
sym_addrs: dict[str, str] = {}
for sh_name, sh_type, sh_flags, sh_addr, sh_off, sh_size, sh_link, sh_info, sh_align, sh_entsize in secs:
    if sh_type != 2 or sh_entsize == 0:
        continue
    strtab = secs[sh_link]
    strs = data[strtab[4]:strtab[4] + strtab[5]]
    for off in range(sh_off, sh_off + sh_size, sh_entsize):
        st_name, st_info, st_other, st_shndx, st_val, st_sz = struct.unpack_from("<IBBHQQ", data, off)
        end = strs.find(b"\x00", st_name)
        name = strs[st_name:end].decode("utf-8", errors="ignore")
        if name and st_val and name not in sym_addrs:
            sym_addrs[name] = f"0x{st_val:016x}"

declass_sym = "gosuda.org/pqc/internal/subtleext.DeclassifyBool"
declass_addr = sym_addrs.get(declass_sym, "")
known_declass_pkgs = {
    "./sign/mldsa",
    "./kem/sntrup",
    "./kem/mceliece",
    "./kem/hqc",
    "./sign/exp/sdith",
    "./sign/exp/mayo",
    "./sign/exp/uov",
    "./sign/exp/internal/fndsaint",
}
if pkg in known_declass_pkgs and not declass_addr:
    raise SystemExit(f"binsec FAIL: {declass_sym} symbol missing in {elf_path} ({arch})")

# 2. Parse go tool objdump output into per-symbol instruction lists and intra-ELF call graph.
text_hdr_re = re.compile(r"^TEXT\s+(\S+)\(SB\)")
inst_line_re = re.compile(r"^\s+\S+\s+0x[0-9a-f]+\s+[0-9a-f]+\s+([A-Z0-9._]+)(?:\s+(.*))?$")
call_target_re = re.compile(r"^(\S+)\(SB\)$")

func_insts: dict[str, list[tuple[str, str]]] = {}
func_calls: dict[str, set[str]] = {}
cur_sym: str | None = None
for raw_line in objdump_path.read_text(encoding="utf-8", errors="replace").splitlines():
    m_hdr = text_hdr_re.match(raw_line)
    if m_hdr:
        cur_sym = m_hdr.group(1)
        func_insts[cur_sym] = []
        func_calls[cur_sym] = set()
        continue
    if cur_sym is None:
        continue
    m_inst = inst_line_re.match(raw_line)
    if not m_inst:
        continue
    op = m_inst.group(1)
    rest = (m_inst.group(2) or "").strip()
    func_insts[cur_sym].append((op, rest))
    if op in ("CALL", "JMP", "B", "BL"):
        tok = rest.split()[0] if rest else ""
        m_cal = call_target_re.match(tok)
        if m_cal:
            func_calls[cur_sym].add(m_cal.group(1))

# 3. Offline ISA hygiene regexes per architecture.
if arch == "amd64":
    div_re = re.compile(r"^I?DIV[BWLQ]?$")
    crypto_re = re.compile(r"^(?:V?AES(?:ENC|ENCLAST|DEC|DECLAST|IMC|KEYGENASSIST)|SHA(?:1|256)[A-Z0-9]*|V?PCLMULQDQ)$")
    fp_re = re.compile(
        r"^(?:(?:ADD|SUB|MUL|DIV|SQRT|MIN|MAX|ROUND|U?COMI|MOV)S[SD]|CVT[A-Z0-9]+S[SD]|CVTS[SD]2[A-Z0-9]+|F(?:ADD|SUB|MUL|DIV|LD|ST|CHS|ABS|SQRT)[A-Z0-9]*)$"
    )
    vec_re = re.compile(r"^V(?:MOV|P[A-Z]|ADD|SUB|MUL|XOR|AND|OR|BROADCAST|PERM|SHUF|EXTRACT|INSERT|ZERO)[A-Z0-9]*$")
else:
    div_re = re.compile(r"^[SU]DIVW?$")
    crypto_re = re.compile(r"^(?:AESE|AESD|AESMC|AESIMC|SHA(?:1|256|512|3)[A-Z0-9]*|EOR3|RAX1|XAR|BCAX|PMULL2?)$")
    fp_re = re.compile(
        r"^(?:F(?:ADD|SUB|MUL|NMUL|DIV|SQRT|CMP|CMPE|CVT|MOV[SD]|MADD|MSUB|NMADD|NMSUB|NEG|ABS|MAX|MIN|RINT|SEL)[A-Z0-9]*|[SU]CVTF[A-Z0-9]*)$"
    )
    vec_re = re.compile(r"^V(?:LD|ST|ADD|SUB|MUL|EOR|AND|ORR|BIC|DUP|MOV|TBL|SHL|SHR|USHR|SSHR|EXT|ZIP|UZP|TRN|REV)[A-Z0-9.]*$")

alloc_calls = {
    "runtime.newobject",
    "runtime.makeslice",
    "runtime.growslice",
    "runtime.mallocgc",
    "runtime.convT",
    "runtime.convTslice",
    "runtime.convTstring",
    "runtime.convT64",
    "runtime.convT32",
    "runtime.convT16",
}

div_calls = {
    "runtime.udiv",
    "runtime.uint64div",
    "runtime.int64div",
    "runtime.uint64mod",
    "runtime.int64mod",
    "math/bits.Div",
    "math/bits.Div32",
    "math/bits.Div64",
    "math/bits.Rem",
    "math/bits.Rem32",
    "math/bits.Rem64",
}

known_declass_targets = {
    "gosuda.org/pqc/sign/mldsa.binsecSignZCheck",
    "gosuda.org/pqc/sign/mldsa.binsecSignZCheck524288",
    "gosuda.org/pqc/sign/mldsa.binsecSignR0Check",
    "gosuda.org/pqc/sign/mldsa.binsecSignR0Check261888",
    "gosuda.org/pqc/sign/mldsa.binsecSignHintsCheck",
    "gosuda.org/pqc/sign/mldsa.binsecSignHintsCheck261888",
    "gosuda.org/pqc/kem/sntrup.binsecSNTRUPRecipCheck",
}

def reachable_closure(entry_sym: str) -> tuple[set[str], set[str]]:
    visited: set[str] = set()
    external_calls: set[str] = set()
    q = collections.deque([entry_sym])
    while q:
        s = q.popleft()
        if s in visited:
            continue
        visited.add(s)
        for callee in func_calls.get(s, ()):
            if callee in func_insts:
                if callee not in visited:
                    q.append(callee)
            else:
                external_calls.add(callee)
    return visited, external_calls

# Collect targets belonging to this (build_mode, pkg) unit.
targets: list[tuple[str, str, str]] = []
for raw_row in Path(manifest_s).read_text(encoding="utf-8").splitlines():
    if not raw_row:
        continue
    _, r_build, r_pkg, r_mode, r_sym, r_argspec = raw_row.split("\t")
    if r_build == build_mode and r_pkg == pkg:
        targets.append((r_mode, r_sym, r_argspec))

regs = (
    ("rax", "rbx", "rcx", "rdi", "rsi", "r8", "r9", "r10", "r11")
    if arch == "amd64"
    else ("x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8")
)
tpl_text = (root / "verify" / "binsec" / f"checkct_{arch}.ini").read_text(encoding="utf-8")
for ph in ("@TARGET_ADDR@", "@INPUT_DECLS@", "@DECLASSIFY_HOOK@"):
    if tpl_text.count(ph) != 1:
        raise SystemExit(f"expected exactly 1 occurrence of {ph} in checkct_{arch}.ini")

queue_lines: list[str] = []
declass_hooked = 0

for idx_t, (mode, sym, argspec) in enumerate(targets, start=1):
    # Resolve symbol name & address (abi0_ptr prefers .abi0).
    resolved_sym = sym
    if mode == "abi0_ptr" and f"{sym}.abi0" in sym_addrs:
        resolved_sym = f"{sym}.abi0"
    addr = sym_addrs.get(resolved_sym, "")
    if not addr:
        raise SystemExit(f"binsec FAIL: symbol {sym} not found in {elf_path} ({arch})")

    obj_sym = resolved_sym if resolved_sym in func_insts else sym
    if obj_sym not in func_insts or not func_insts[obj_sym]:
        raise SystemExit(f"binsec FAIL: go tool objdump found no disassembly for {sym} in {elf_path} ({arch})")

    # Offline ISA hygiene gate across target symbol and its reachable gosuda.org/pqc/ callees.
    closure_syms, ext_calls = reachable_closure(obj_sym)
    is_binsec_wrapper = sym.rsplit(".", 1)[-1].startswith("binsec")
    for check_sym in sorted(closure_syms):
        for op, rest in func_insts[check_sym]:
            if div_re.match(op):
                raise SystemExit(
                    f"binsec FAIL: forbidden hardware DIV instruction {op} in {check_sym} (reachable from {sym}) on linux/{arch}"
                )
            if build_mode == "purego":
                if crypto_re.match(op):
                    raise SystemExit(
                        f"binsec FAIL: forbidden hardware crypto instruction {op} in {check_sym} (reachable from {sym}) on linux/{arch}"
                    )
                if fp_re.match(op):
                    raise SystemExit(
                        f"binsec FAIL: forbidden floating-point instruction {op} in {check_sym} (reachable from {sym}) on linux/{arch}"
                    )
                if vec_re.match(op):
                    raise SystemExit(
                        f"binsec FAIL: forbidden vector instruction {op} in {check_sym} (reachable from {sym}) on linux/{arch}"
                    )
    bad_divs = sorted(c for c in ext_calls if c in div_calls)
    if bad_divs:
        raise SystemExit(
            f"binsec FAIL: forbidden software DIV call(s) {bad_divs} reachable from {sym} on linux/{arch}"
        )
    if is_binsec_wrapper:
        bad_allocs = sorted(c for c in ext_calls if c in alloc_calls)
        if bad_allocs:
            raise SystemExit(
                f"binsec FAIL: heap allocation call(s) {bad_allocs} reachable from {sym} on linux/{arch}"
            )

    # Generalized DeclassifyBool hooking: hook whenever DeclassifyBool is reachable from target.
    uses_declass = declass_sym in closure_syms or declass_sym in ext_calls
    if sym in known_declass_targets and not uses_declass:
        raise SystemExit(f"binsec FAIL: expected {declass_sym} to be reachable from {sym} on linux/{arch}")
    if uses_declass and not declass_addr:
        raise SystemExit(f"binsec FAIL: {sym} references {declass_sym} but symbol address missing in {elf_path} ({arch})")

    decl_lines: list[str] = []
    expected_secret_bytes = 0
    tainted_bytes = 0

    if mode == "scalar":
        specs = [s for s in argspec.split(",") if s]
        if len(specs) > len(regs):
            raise SystemExit(f"too many scalar args ({len(specs)}) for ABIInternal register window")
        for idx, kind in enumerate(specs):
            if kind == "S":
                decl_lines.append(f"{regs[idx]}<64> := secret as s_arg{idx}")
            elif kind == "P":
                decl_lines.append(f"{regs[idx]}<64> := public as p_arg{idx}")
            else:
                raise SystemExit(f"unsupported scalar arg_spec kind {kind!r} in {argspec!r}")
    else:
        specs = [s for s in argspec.split(",") if s]
        if len(specs) > len(regs):
            raise SystemExit(f"too many pointer args ({len(specs)}) for ABIInternal register window")
        base_addr = 0x50000000
        for idx, sp in enumerate(specs):
            kind, nbytes_s = sp.split(":")
            nbytes = int(nbytes_s)
            buf_addr = base_addr + idx * 0x10000
            if mode == "abi0_ptr":
                sp_reg = "rsp" if arch == "amd64" else "sp"
                decl_lines.append(f"@[{sp_reg} + {8 + idx * 8}, 8] := {buf_addr:#x}")
            else:
                decl_lines.append(f"{regs[idx]}<64> := {buf_addr:#x}")
            off = 0
            if kind == "C":
                while off + 8 <= nbytes:
                    decl_lines.append(f"@[{buf_addr + off:#x}, 8] := 0<64>")
                    off += 8
                while off < nbytes:
                    decl_lines.append(f"@[{buf_addr + off:#x}, 1] := 0<8>")
                    off += 1
                continue
            if kind not in ("S", "P"):
                raise SystemExit(f"unsupported arg_spec kind {kind!r} in {argspec!r}")
            if kind == "S":
                expected_secret_bytes += nbytes
            prefix = "s" if kind == "S" else "p"
            sec_kw = "secret" if kind == "S" else "public"
            while off + 8 <= nbytes:
                vname = f"{prefix}_b{idx}_{off}"
                decl_lines.append(f"@[{buf_addr + off:#x}, 8] := {sec_kw} as {vname}")
                if kind == "S":
                    tainted_bytes += 8
                off += 8
            while off < nbytes:
                vname = f"{prefix}_b{idx}_{off}"
                decl_lines.append(f"@[{buf_addr + off:#x}, 1] := {sec_kw} as {vname}")
                if kind == "S":
                    tainted_bytes += 1
                off += 1

    hook_lines: list[str] = []
    if uses_declass:
        declass_hooked += 1
        hook_lines.append("@[0x61001000, 8] := 0<64>")
        for slot in range(64):
            hook_lines.append(f"@[{0x61000000 + slot:#x}, 1] := public as pub_declass_{slot}")
        hook_lines.append(f"replace {declass_addr} by")
        hook_lines.append("  d_idx<64> := @[0x61001000, 8]")
        hook_lines.append("  assert (d_idx <u 64<64>)")
        hook_lines.append("  d_bit<8> := @[0x61000000 + d_idx, 1] & 1<8>")
        hook_lines.append("  @[0x61001000, 8] := d_idx + 1<64>")
        if arch == "amd64":
            hook_lines.append("  assume ((rax & 1<64>) = (0<56> :: d_bit))")
            hook_lines.append("  rax<64> := 0<56> :: d_bit")
            hook_lines.append("  tmp_ret<64> := @[rsp, 8]")
            hook_lines.append("  rsp<64> := rsp + 8<64>")
            hook_lines.append("  jump at tmp_ret")
        else:
            hook_lines.append("  assume ((x0 & 1<64>) = (0<56> :: d_bit))")
            hook_lines.append("  x0<64> := 0<56> :: d_bit")
            hook_lines.append("  jump at x30")
        hook_lines.append("end")

    text = (
        tpl_text.replace("@TARGET_ADDR@", addr)
        .replace("@INPUT_DECLS@", "\n".join(decl_lines))
        .replace("@DECLASSIFY_HOOK@", "\n".join(hook_lines))
    )
    for forbidden in ("; ret end", "assume (al<8> = 0<8>)", "assume (x0<64> = 0<64>)", "uext64"):
        if forbidden in text:
            raise SystemExit(f"invalid DBA hook construct {forbidden!r} emitted for {sym}")
    for line in text.splitlines():
        if (line.startswith("secret global ") or line.startswith("public global ")) and "<" in line:
            raise SystemExit(f"invalid sized global declaration for {sym}: {line}")
    if "explore all" not in text:
        raise SystemExit(f"missing 'explore all' directive for {sym}")
    if mode != "scalar" and expected_secret_bytes > 0 and tainted_bytes != expected_secret_bytes:
        raise SystemExit(f"taint byte count mismatch for {sym}: got {tainted_bytes}, want {expected_secret_bytes}")

    slug = re.sub(r"[^A-Za-z0-9]+", "_", sym)
    script_path = tmp / f"checkct_{unit_seq_s}_{idx_t}_{arch}_{mode}_{slug}.ini"
    script_path.write_text(text, encoding="utf-8")
    if has_binsec:
        queue_lines.append(f"{sym}\t{arch}\t{addr}\t{script_path}\t{elf_path}")

if queue_lines:
    with Path(queue_s).open("a", encoding="utf-8") as fh:
        fh.write("\n".join(queue_lines) + "\n")

extra = f" ({declass_hooked} DeclassifyBool-hooked)" if declass_hooked else ""
print(f"binsec: verified {len(targets)} target(s) [{build_mode}] in {pkg} on linux/{arch}{extra}")
PY
  done < "$BUILD_UNITS"
done

if [ "$HAS_BINSEC" -eq 1 ]; then
  tr '\n' '\0' < "$BINSEC_QUEUE" | xargs -0 -P "$BINSEC_JOBS" -I{} bash -c 'IFS=$'\''\t'\'' read -r sym arch addr script elf <<< "$1"; [ -n "$sym" ] || exit 0; run_one_binsec_job "$sym" "$arch" "$addr" "$script" "$elf"' _ {}
fi

echo "binsec harness check PASS (shard=$SHARD)"
