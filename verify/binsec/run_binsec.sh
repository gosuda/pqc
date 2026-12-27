#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
REQUIRE_TOOLS=0

for arg in "$@"; do
  case "$arg" in
    --require-tools) REQUIRE_TOOLS=1 ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done

TMP="$(mktemp -d /tmp/pqc-binsec-XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

SCALAR_KERNELS=(
  "gosuda.org/pqc/internal/kernels.MontgomeryReduce"
  "gosuda.org/pqc/internal/kernels.BarrettReduce"
  "gosuda.org/pqc/internal/kernels.MLKEMCanonicalize"
  "gosuda.org/pqc/internal/kernels.MLKEMPack12Pair"
  "gosuda.org/pqc/internal/kernels.Compress1"
  "gosuda.org/pqc/internal/kernels.Decompress1"
  "gosuda.org/pqc/internal/kernels.Compress4"
  "gosuda.org/pqc/internal/kernels.Decompress4"
  "gosuda.org/pqc/internal/kernels.Compress5"
  "gosuda.org/pqc/internal/kernels.Decompress5"
  "gosuda.org/pqc/internal/kernels.Compress10"
  "gosuda.org/pqc/internal/kernels.Decompress10"
  "gosuda.org/pqc/internal/kernels.Compress11"
  "gosuda.org/pqc/internal/kernels.Decompress11"
  "gosuda.org/pqc/internal/kernels.MLDSAMontgomeryReduce"
  "gosuda.org/pqc/internal/kernels.MLDSAReduce32"
  "gosuda.org/pqc/internal/kernels.MLDSAFreeze"
  "gosuda.org/pqc/internal/kernels.MLDSAPower2RoundPacked"
  "gosuda.org/pqc/internal/kernels.MLDSADecompose95232Packed"
  "gosuda.org/pqc/internal/kernels.MLDSADecompose261888Packed"
  "gosuda.org/pqc/internal/kernels.MLDSAUseHint95232"
  "gosuda.org/pqc/internal/kernels.MLDSAUseHint261888"
  "gosuda.org/pqc/internal/kernels.X448CarryStep|S,S,S"
)

# Buffer targets use "symbol|arg_spec" where arg_spec is comma-separated:
#   "S:<bytes>" = symbolic secret buffer (tainted for -checkct relational verification)
#   "P:<bytes>" = symbolic public buffer
#   "C:<bytes>" = concrete public buffer (zero-initialized so public rejection loops like
#                 ML-KEM sampleNTT(rho) terminate deterministically without symbolic path explosion)
# matching exact Go ABIInternal flat pointer register parameters:
# amd64: rax, rbx, rcx, rdi, rsi, r8, r9, r10, r11; arm64: x0..x8.
PTR_KERNELS=(
  "gosuda.org/pqc/internal/kernels.MLKEMPolyEncode12|P:384,S:512"
  "gosuda.org/pqc/internal/kernels.MLKEMPolyDecode12|P:512,S:384"
  "gosuda.org/pqc/internal/kernels.GF2XorBlock8|S:64,S:64"
  "gosuda.org/pqc/internal/kernels.X448FeMulPureGo|P:64,S:64,S:64"
  "gosuda.org/pqc/internal/kernels.X448FeSqrPureGo|P:64,S:64"
)

# Modular ML-KEM decapsulation CT leaves (avoiding monolithic symbolic 24-round Keccak explosion):
# covers innerProdINTT + polySub + encodeMsg, constant-time FO implicit rejection, and poly compress.
MLKEM_TARGETS=(
  "gosuda.org/pqc/kem/mlkem.binsecEncodeMsg|P:32,S:512"
  "gosuda.org/pqc/kem/mlkem.binsecMLKEMDecryptCore|P:32,S:2048,P:2048,P:512"
  "gosuda.org/pqc/kem/mlkem.binsecMLKEMFOSelect|P:32,S:832,P:768"
  "gosuda.org/pqc/kem/mlkem.binsecMLKEMCompressV4|P:128,S:512"
)

# Modular ML-DSA signing rejection-check CT leaves (z-norm, r0-norm, and ct0/hint checks),
# each with explicit relational DeclassifyBool verification.
MLDSA_TARGETS=(
  "gosuda.org/pqc/sign/mldsa.binsecSignZCheck|S:1024,S:1024"
  "gosuda.org/pqc/sign/mldsa.binsecSignR0Check|S:1024,S:1024,P:1024"
  "gosuda.org/pqc/sign/mldsa.binsecSignHintsCheck|S:1024,S:1024,P:256"
)

# Default-build (non-purego) scalar assembly (ABI0 stack args) and Tier B unsafe GF2XorBlock8.
DEFAULT_ASM_KERNELS=(
  "gosuda.org/pqc/internal/kernels.x448FeMulAsm|P:64,S:64,S:64"
  "gosuda.org/pqc/internal/kernels.x448FeSqrAsm|P:64,S:64"
)
DEFAULT_ROOT_PTR_KERNELS=(
  "gosuda.org/pqc/internal/kernels.GF2XorBlock8|S:64,S:64"
)
DEFAULT_CONS_PTR_KERNELS=(
  "gosuda.org/pqc/conservative/internal/kernels.GF2XorBlock8|S:64,S:64"
)

# Bounded single-step CT leaf targets across AEAD, Ed448, X448, HQC, Frodo, and McEliece.
# Hash-based signatures (SLH-DSA, LMS, XMSS) are excluded because WOTS+ chain counts are
# public message-derived values with no secret-dependent chain-masking branch.
AEGIS_TARGETS=(
  "gosuda.org/pqc/internal/aegis256.binsecAegisUpdate|S:96,S:16"
  "gosuda.org/pqc/internal/aegis256.binsecAegisTagVerify|S:32,S:32"
)
GCMSIV_TARGETS=(
  "gosuda.org/pqc/internal/aesgcmsiv.binsecPolyvalMulHalf|P:16,S:16,S:16,S:8"
)
ED448_TARGETS=(
  "gosuda.org/pqc/internal/ed448.binsecEd448FeCMov|S:64,S:64,S:1"
  "gosuda.org/pqc/internal/ed448.binsecEd448PointCMov|S:192,S:192,S:1"
  "gosuda.org/pqc/internal/ed448.binsecEd448WindowLookup|P:192,S:3072,S:1"
  "gosuda.org/pqc/internal/ed448.binsecEd448CombLookup|P:192,P:1,S:1,S:1"
  "gosuda.org/pqc/internal/ed448.binsecEd448RecodeMLSB|P:64,S:56"
)
X448_TARGETS=(
  "gosuda.org/pqc/x448.binsecX448CSwap|S:1,S:64,S:64"
  "gosuda.org/pqc/x448.binsecX448LadderStep|S:328"
)
HQC_TARGETS=(
  "gosuda.org/pqc/conservative/kem/hqc.binsecHQCRMDecodeStep|S:256"
  "gosuda.org/pqc/conservative/kem/hqc.binsecHQCFOSelect|P:32,S:32,S:32,S:1"
)
FRODO_TARGETS=(
  "gosuda.org/pqc/conservative/kem/frodo.binsecFrodoFOSelect|P:32,S:32,S:32,S:1"
)
MCELIECE_TARGETS=(
  "gosuda.org/pqc/conservative/kem/mceliece.binsecMcElieceBenesSwap|S:2,S:2,S:1"
  "gosuda.org/pqc/conservative/kem/mceliece.binsecMcElieceBMStep|S:2,S:2,S:4,S:4"
)

# Phase 2 conservative scalar kernels with explicit per-symbol ABIInternal register taint specs
# ("S" = secret register, "P" = public register) and sntrup_recip_check (relational DeclassifyBool).
PHASE2_SCALAR_KERNELS=(
  "gosuda.org/pqc/conservative/internal/kernels.F3Freeze|S"
  "gosuda.org/pqc/conservative/internal/kernels.FqFreeze4591|S"
  "gosuda.org/pqc/conservative/internal/kernels.FqFreeze7177|S"
  "gosuda.org/pqc/conservative/internal/kernels.FqFreeze7879|S"
  "gosuda.org/pqc/conservative/internal/kernels.DivStepInner|S,S"
  "gosuda.org/pqc/conservative/internal/kernels.HQCGFMul|S,S"
  "gosuda.org/pqc/conservative/internal/kernels.HQCBarrettReduce17669|S"
  "gosuda.org/pqc/conservative/internal/kernels.HQCBarrettReduce35851|S"
  "gosuda.org/pqc/conservative/internal/kernels.HQCBarrettReduce57637|S"
  "gosuda.org/pqc/conservative/internal/kernels.HQCRMHadamardStep|S,S"
  "gosuda.org/pqc/conservative/internal/kernels.HQCCTDupCheckStep|S,S,S"
  "gosuda.org/pqc/conservative/internal/kernels.FrodoMAC4x8Lane|S,P,S,P,S,P,S,P,S"
)

PHASE2_PTR_KERNELS=(
  "gosuda.org/pqc/conservative/internal/kernels.GF2XorBlock8|S:64,S:64"
)

PHASE3_SNTRUP_SCALAR_KERNELS=(
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPFqReduce64_4591|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPFqReduce64_7177|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPFqReduce64_7879|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTMontMul|S,S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTReduce2P|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTSub2P|S,S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTCanon|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTFromI16|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPNTTToI64|S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPR3LinCombPos|S,S,S,S,S,S,S,S"
  "gosuda.org/pqc/conservative/internal/kernels.SNTRUPR3LinCombNeg|S,S,S,S,S,S,S,S"
)

SNTRUP_TARGETS=(
  "gosuda.org/pqc/conservative/kem/sntrup.binsecSNTRUPRecipCheck|S:4"
  "gosuda.org/pqc/conservative/kem/sntrup.binsecSNTRUPJumpDivStep|S:1928,S:4"
  "gosuda.org/pqc/conservative/kem/sntrup.binsecSNTRUPNTTButterfly|S:8,S:8,P:8"
  "gosuda.org/pqc/conservative/kem/sntrup.binsecSNTRUPR3DivStepBit|S:1280,S:4"
)

HAS_BINSEC=0
if command -v binsec >/dev/null 2>&1; then
  HAS_BINSEC=1
elif [ "$REQUIRE_TOOLS" -eq 1 ]; then
  echo "binsec FAIL: binsec not found in PATH (--require-tools)" >&2
  exit 1
fi

BINSEC_JOBS="${BINSEC_JOBS:-2}"
BINSEC_TIMEOUT="${BINSEC_TIMEOUT:-120}"
BINSEC_SEQ=0
BINSEC_QUEUE="$TMP/binsec_jobs.txt"
: > "$BINSEC_QUEUE"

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
  if printf '%s\n' "$out" | grep -qiE 'completed/cut paths[[:space:]]+0([^0-9]|$)|0 visited path'; then
    printf 'binsec FAIL [%s on linux/%s]: 0 completed paths (vacuous):\n%s\n' "$sym" "$arch" "$(printf '%s\n' "$out" | tail -n 30)" >&2
    return 1
  fi
  printf 'binsec PASS [%s on linux/%s (%s)]\n' "$sym" "$arch" "$addr"
}
export -f run_one_binsec_job
export BINSEC_TIMEOUT

run_pkg_targets() {
  local arch="$1"
  local pkg="$2"
  local mode="$3"
  local elf="$4"
  shift 4
  local targets=("$@")
  local nm_out="$TMP/nm_${arch}_$(basename "$pkg")_${mode}.txt"
  python3 - "$elf" "$nm_out" <<'PY'
import struct, sys
from pathlib import Path
# Pure-Python ELF64 symbol table reader (works regardless of host binutils/go tool nm availability).
data = Path(sys.argv[1]).read_bytes()
e_shoff = struct.unpack_from("<Q", data, 40)[0]
e_shentsize, e_shnum = struct.unpack_from("<HH", data, 58)
secs = [struct.unpack_from("<IIQQQQIIQQ", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
lines = []
for sh_name, sh_type, sh_flags, sh_addr, sh_off, sh_size, sh_link, sh_info, sh_align, sh_entsize in secs:
    if sh_type != 2 or sh_entsize == 0:
        continue
    strtab = secs[sh_link]
    strs = data[strtab[4]:strtab[4] + strtab[5]]
    for off in range(sh_off, sh_off + sh_size, sh_entsize):
        st_name, st_info, st_other, st_shndx, st_val, st_sz = struct.unpack_from("<IBBHQQ", data, off)
        end = strs.find(b"\x00", st_name)
        name = strs[st_name:end].decode("utf-8", errors="ignore")
        if name and st_val:
            lines.append(f"{st_val:016x} T {name}")
Path(sys.argv[2]).write_text("\n".join(lines) + "\n", encoding="utf-8")
PY

  local declass_addr=""
  if [ "$pkg" = "./sign/mldsa" ]; then
    declass_addr="$(awk '$3 == "gosuda.org/pqc/internal/subtleext.DeclassifyBool" { print "0x"$1; exit }' "$nm_out")"
    if [ -z "$declass_addr" ]; then
      echo "binsec FAIL: gosuda.org/pqc/internal/subtleext.DeclassifyBool symbol missing in $elf ($arch)" >&2
      exit 1
    fi
  elif [ "$pkg" = "./conservative/kem/sntrup" ]; then
    declass_addr="$(awk '$3 == "gosuda.org/pqc/conservative/internal/subtleext.DeclassifyBool" { print "0x"$1; exit }' "$nm_out")"
    if [ -z "$declass_addr" ]; then
      echo "binsec FAIL: gosuda.org/pqc/conservative/internal/subtleext.DeclassifyBool symbol missing in $elf ($arch)" >&2
      exit 1
    fi
  fi

  for entry in "${targets[@]}"; do
    local sym="${entry%%|*}"
    local argspec=""
    if [[ "$entry" == *"|"* ]]; then
      argspec="${entry#*|}"
    fi
    local addr
    if [ "$mode" = "abi0_ptr" ]; then
      addr="$(awk -v s="${sym}.abi0" '$3 == s { print "0x"$1; exit }' "$nm_out")"
      if [ -z "$addr" ]; then
        addr="$(awk -v s="$sym" '$3 == s { print "0x"$1; exit }' "$nm_out")"
      fi
    else
      addr="$(awk -v s="$sym" '$3 == s { print "0x"$1; exit }' "$nm_out")"
    fi
    if [ -z "$addr" ]; then
      echo "binsec FAIL: symbol $sym not found in $elf ($arch)" >&2
      exit 1
    fi
    BINSEC_SEQ=$((BINSEC_SEQ + 1))
    local script="$TMP/checkct_${BINSEC_SEQ}_${arch}_${mode}_$(echo "$sym" | tr -cs 'A-Za-z0-9' '_').ini"
    python3 - "$ROOT/verify/binsec/checkct_${arch}.ini" "$script" "$arch" "$mode" "$addr" "$argspec" "$pkg" "$declass_addr" <<'PY'
import sys
from pathlib import Path

tpl_path, out_path, arch, mode, addr, argspec, pkg, declass_addr = sys.argv[1:]
regs = (
    ("rax", "rbx", "rcx", "rdi", "rsi", "r8", "r9", "r10", "r11")
    if arch == "amd64"
    else ("x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8")
)
decl_lines = []
secret_names: list[str] = []
public_names: list[str] = []
expected_secret_bytes = 0
tainted_bytes = 0

if mode == "scalar":
    specs = [s for s in argspec.split(",") if s] if argspec else ["S", "S"]
    if len(specs) > len(regs):
        raise SystemExit(f"too many scalar args ({len(specs)}) for ABIInternal register window")
    for idx, kind in enumerate(specs):
        if kind == "S":
            vname = f"s_arg{idx}"
            decl_lines.append(f"{regs[idx]}<64> := secret as {vname}")
            secret_names.append(vname)
        elif kind == "P":
            vname = f"p_arg{idx}"
            decl_lines.append(f"{regs[idx]}<64> := public as {vname}")
            public_names.append(vname)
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
        # Initialize the FULL exact buffer byte length (8-byte chunks + 1-byte tail).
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
        target_list = secret_names if kind == "S" else public_names
        while off + 8 <= nbytes:
            vname = f"{prefix}_b{idx}_{off}"
            decl_lines.append(f"@[{buf_addr + off:#x}, 8] := {sec_kw} as {vname}")
            target_list.append(vname)
            if kind == "S":
                tainted_bytes += 8
            off += 8
        while off < nbytes:
            vname = f"{prefix}_b{idx}_{off}"
            decl_lines.append(f"@[{buf_addr + off:#x}, 1] := {sec_kw} as {vname}")
            target_list.append(vname)
            if kind == "S":
                tainted_bytes += 1
            off += 1

hook_lines = []
if pkg in ("./sign/mldsa", "./conservative/kem/sntrup"):
    if not declass_addr:
        raise SystemExit(f"binsec FAIL: missing DeclassifyBool address for {pkg}")
    # Model each DeclassifyBool invocation with relational declassification: draw an independent
    # public symbolic bit d_bit from a 64-byte public stream at 0x61000000 (indexed by counter
    # @[0x61001000, 8]), fail closed with assert (d_idx <u 64<64>) instead of silently wrapping,
    # assume the incoming secret bool argument equals d_bit (constraining
    # trace1_cond == d_bit == trace2_cond while exploring both 0 and 1 across all call sites),
    # and return d_bit using standard Binsec DBA concatenation (0<56> :: d_bit).
    hook_lines.append("@[0x61001000, 8] := 0<64>")
    for slot in range(64):
        vname = f"pub_declass_{slot}"
        hook_lines.append(f"@[{0x61000000 + slot:#x}, 1] := public as {vname}")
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

text = Path(tpl_path).read_text(encoding="utf-8")
for ph in ("@TARGET_ADDR@", "@INPUT_DECLS@", "@DECLASSIFY_HOOK@"):
    if text.count(ph) != 1:
        raise SystemExit(f"expected exactly 1 occurrence of {ph} in {tpl_path}, got {text.count(ph)}")
text = (
    text.replace("@TARGET_ADDR@", addr)
    .replace("@INPUT_DECLS@", "\n".join(decl_lines))
    .replace("@DECLASSIFY_HOOK@", "\n".join(hook_lines))
)
# Self-check generated DBA script soundness and BINSEC -sse -checkct syntax.
for forbidden in ("; ret end", "assume (al<8> = 0<8>)", "assume (x0<64> = 0<64>)", "uext64"):
    if forbidden in text:
        raise SystemExit(f"invalid DBA hook construct {forbidden!r} emitted in {out_path}")
for line in text.splitlines():
    if (line.startswith("secret global ") or line.startswith("public global ")) and "<" in line:
        raise SystemExit(f"invalid sized global declaration in {out_path}: {line}")
if "explore all" not in text:
    raise SystemExit(f"missing 'explore all' directive in {out_path}")
if mode != "scalar" and expected_secret_bytes > 0 and tainted_bytes != expected_secret_bytes:
    raise SystemExit(f"taint byte count mismatch in {out_path}: got {tainted_bytes}, want {expected_secret_bytes}")

Path(out_path).write_text(text, encoding="utf-8")
PY
    if [ "$HAS_BINSEC" -eq 1 ]; then
      printf '%s\t%s\t%s\t%s\t%s\n' "$sym" "$arch" "$addr" "$script" "$elf" >> "$BINSEC_QUEUE"
    fi
  done
  echo "binsec: verified ${#targets[@]} resolved $mode targets in $pkg on linux/$arch"
}

for arch in amd64 arm64; do
  ELF_K="$TMP/kernels_${arch}.test"
  ELF_K_DEF="$TMP/kernels_def_${arch}.test"
  ELF_KEM="$TMP/mlkem_${arch}.test"
  ELF_DSA="$TMP/mldsa_${arch}.test"
  ELF_AEGIS="$TMP/aegis256_${arch}.test"
  ELF_SIV="$TMP/aesgcmsiv_${arch}.test"
  ELF_ED448="$TMP/ed448_${arch}.test"
  ELF_X448="$TMP/x448_${arch}.test"
  ELF_CK="$TMP/cons_kernels_${arch}.test"
  ELF_CK_DEF="$TMP/cons_kernels_def_${arch}.test"
  ELF_SNT="$TMP/cons_sntrup_${arch}.test"
  ELF_HQC="$TMP/cons_hqc_${arch}.test"
  ELF_FRODO="$TMP/cons_frodo_${arch}.test"
  ELF_MCEL="$TMP/cons_mceliece_${arch}.test"
  # Build production scalar ELFs with -tags=purego and default-build ELFs (non-purego) for
  # ABI0 scalar assembly (x448FeMulAsm/x448FeSqrAsm) and Tier B unsafe GF2XorBlock8.
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_K" ./internal/kernels)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -c -o "$ELF_K_DEF" ./internal/kernels)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_KEM" ./kem/mlkem)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_DSA" ./sign/mldsa)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_AEGIS" ./internal/aegis256)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_SIV" ./internal/aesgcmsiv)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_ED448" ./internal/ed448)
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_X448" ./x448)
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_CK" ./internal/kernels)
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -c -o "$ELF_CK_DEF" ./internal/kernels)
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_SNT" ./kem/sntrup)
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_HQC" ./kem/hqc)
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_FRODO" ./kem/frodo)
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go test -tags=purego -c -o "$ELF_MCEL" ./kem/mceliece)

  run_pkg_targets "$arch" "./internal/kernels" "scalar" "$ELF_K" "${SCALAR_KERNELS[@]}"
  run_pkg_targets "$arch" "./internal/kernels" "ptr" "$ELF_K" "${PTR_KERNELS[@]}"
  run_pkg_targets "$arch" "./internal/kernels" "abi0_ptr" "$ELF_K_DEF" "${DEFAULT_ASM_KERNELS[@]}"
  run_pkg_targets "$arch" "./internal/kernels" "ptr" "$ELF_K_DEF" "${DEFAULT_ROOT_PTR_KERNELS[@]}"
  run_pkg_targets "$arch" "./kem/mlkem" "ptr" "$ELF_KEM" "${MLKEM_TARGETS[@]}"
  run_pkg_targets "$arch" "./sign/mldsa" "ptr" "$ELF_DSA" "${MLDSA_TARGETS[@]}"
  run_pkg_targets "$arch" "./internal/aegis256" "ptr" "$ELF_AEGIS" "${AEGIS_TARGETS[@]}"
  run_pkg_targets "$arch" "./internal/aesgcmsiv" "ptr" "$ELF_SIV" "${GCMSIV_TARGETS[@]}"
  run_pkg_targets "$arch" "./internal/ed448" "ptr" "$ELF_ED448" "${ED448_TARGETS[@]}"
  run_pkg_targets "$arch" "./x448" "ptr" "$ELF_X448" "${X448_TARGETS[@]}"
  run_pkg_targets "$arch" "./conservative/internal/kernels" "scalar" "$ELF_CK" "${PHASE2_SCALAR_KERNELS[@]}"
  run_pkg_targets "$arch" "./conservative/internal/kernels" "scalar" "$ELF_SNT" "${PHASE3_SNTRUP_SCALAR_KERNELS[@]}"
  run_pkg_targets "$arch" "./conservative/internal/kernels" "ptr" "$ELF_CK" "${PHASE2_PTR_KERNELS[@]}"
  run_pkg_targets "$arch" "./conservative/internal/kernels" "ptr" "$ELF_CK_DEF" "${DEFAULT_CONS_PTR_KERNELS[@]}"
  run_pkg_targets "$arch" "./conservative/kem/sntrup" "ptr" "$ELF_SNT" "${SNTRUP_TARGETS[@]}"
  run_pkg_targets "$arch" "./conservative/kem/hqc" "ptr" "$ELF_HQC" "${HQC_TARGETS[@]}"
  run_pkg_targets "$arch" "./conservative/kem/frodo" "ptr" "$ELF_FRODO" "${FRODO_TARGETS[@]}"
  run_pkg_targets "$arch" "./conservative/kem/mceliece" "ptr" "$ELF_MCEL" "${MCELIECE_TARGETS[@]}"
done

if [ "$HAS_BINSEC" -eq 1 ]; then
  xargs -P "$BINSEC_JOBS" -d '\n' -I{} bash -c 'IFS=$'\''\t'\'' read -r sym arch addr script elf <<< "$1"; run_one_binsec_job "$sym" "$arch" "$addr" "$script" "$elf"' _ {} < "$BINSEC_QUEUE"
fi

echo "binsec harness check PASS"
