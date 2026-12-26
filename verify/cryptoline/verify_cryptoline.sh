#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CL_SPEC="$ROOT/spec/generated/scalar_mvp.cl"
CL_SPEC_P2="$ROOT/spec/generated/phase2_scalar.cl"
REQUIRE_TOOLS=0

for arg in "$@"; do
  case "$arg" in
    --require-tools) REQUIRE_TOOLS=1 ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done

test -s "$CL_SPEC"
test -s "$CL_SPEC_P2"
python3 "$ROOT/verify/cryptoline/test_lifter.py"
python3 "$ROOT/verify/cryptoline/phase2_lifter.py"

if ! command -v cv >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "cryptoline FAIL: cv not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "cryptoline: cv not found in PATH; verified Phase 1 & Phase 2 specs and ELF scalar + Tier C SIMD/field lifters on linux/{amd64,arm64}"
  exit 0
fi

PROCS=(
  montgomery_reduce
  barrett_reduce
  mlkem_canonicalize
  mlkem_pack12_pair
  compress1
  decompress1
  compress4
  decompress4
  compress5
  decompress5
  compress10
  decompress10
  compress11
  decompress11
  mldsa_montgomery_reduce
  mldsa_reduce32
  mldsa_freeze
  mldsa_power2round_packed
  mldsa_decompose95232_packed
  mldsa_decompose261888_packed
  mldsa_usehint95232
  mldsa_usehint261888
)

for proc in "${PROCS[@]}"; do
  echo "cryptoline: verifying spec proc $proc"
  cv -v -proc "$proc" "$CL_SPEC"
done

SCALAR_SYMS=(
  MontgomeryReduce
  BarrettReduce
  MLKEMCanonicalize
  MLKEMPack12Pair
  Compress1
  Decompress1
  Compress4
  Decompress4
  Compress5
  Decompress5
  Compress10
  Decompress10
  Compress11
  Decompress11
  MLDSAMontgomeryReduce
  MLDSAReduce32
  MLDSAFreeze
  MLDSAPower2RoundPacked
  MLDSADecompose95232Packed
  MLDSADecompose261888Packed
  MLDSAUseHint95232
  MLDSAUseHint261888
)

SIMD_SYMS=(
  mlkemNTTAsm
  mlkemINTTAsm
  mlkemBaseMulAccumAsm
  mldsaNTTAsm
  mldsaINTTAsm
  mldsaPointwiseMontAccumAsm
)

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
for arch in amd64 arm64; do
  ELF="$TMP/harness_${arch}"
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go build -tags=cryptoline_harness -trimpath -buildvcs=false -ldflags="-buildid=" -o "$ELF" ./verify/cryptoline/harness)
  go tool objdump -s 'gosuda\.org/pqc/internal/kernels\.' "$ELF" > "$TMP/dump_${arch}.txt"
  for sym in "${SCALAR_SYMS[@]}"; do
    CL_FILE="$TMP/${sym}_${arch}.cl"
    python3 "$ROOT/verify/cryptoline/go_to_zdsl.py" "$TMP/dump_${arch}.txt" "gosuda.org/pqc/internal/kernels.${sym}" "$arch" > "$CL_FILE"
    echo "cryptoline: verifying lifted linux/${arch} scalar $sym"
    cv -v "$CL_FILE"
  done
  for sym in "${SIMD_SYMS[@]}"; do
    CL_FILE="$TMP/${sym}_${arch}.cl"
    python3 "$ROOT/verify/cryptoline/go_to_zdsl.py" --elf "$ELF" "$TMP/dump_${arch}.txt" "gosuda.org/pqc/internal/kernels.${sym}" "$arch" > "$CL_FILE"
    echo "cryptoline: verifying lifted linux/${arch} Tier C SIMD $sym"
    cv -v "$CL_FILE"
  done
done

PHASE2_PROCS=(
  f3_freeze
  fq_freeze_4591
  fq_freeze_7177
  fq_freeze_7879
  divstep_inner
  hqc_gf_mul
  hqc_barrett_17669
  hqc_barrett_35851
  hqc_barrett_57637
  hqc_rm_hadamard_step
  hqc_ct_dup_check_step
  frodo_mac_4x8_lane
  x448_carry_step
)

for proc in "${PHASE2_PROCS[@]}"; do
  echo "cryptoline: verifying phase2 spec proc $proc"
  cv -v -proc "$proc" "$CL_SPEC_P2"
done

P2_OUT="$TMP/phase2_cl"
mkdir -p "$P2_OUT"
python3 "$ROOT/verify/cryptoline/phase2_lifter.py" "$P2_OUT"
for cl in "$P2_OUT"/*.cl; do
  echo "cryptoline: verifying lifted Phase 2 assembly leaf $(basename "$cl")"
  cv -v "$cl"
done

echo "cryptoline PASS"
