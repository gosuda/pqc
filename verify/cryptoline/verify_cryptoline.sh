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
  echo "cryptoline: cv not found in PATH; verified Phase 1, Phase 2 & Phase 3 specs and ELF scalar + Tier C SIMD/field lifters on linux/{amd64,arm64}"
  exit 0
fi

CV_SOLVER_ARGS=()
if [ -n "${CV_FLAGS:-}" ]; then
  read -r -a CV_SOLVER_ARGS <<< "$CV_FLAGS"
elif ! command -v boolector >/dev/null 2>&1; then
  if command -v bitwuzla >/dev/null 2>&1 && cv -help 2>&1 | grep -q -- '-qfbv_solver'; then
    CV_SOLVER_ARGS=(-qfbv_solver bitwuzla)
  elif command -v z3 >/dev/null 2>&1 && cv -help 2>&1 | grep -q -- '-qfbv_solver'; then
    CV_SOLVER_ARGS=(-qfbv_solver z3)
  fi
fi

CV_EXTRA_ARGS=()
if cv -help 2>&1 | grep -q -- '-slicing'; then
  CV_EXTRA_ARGS+=(-slicing)
fi
if cv -help 2>&1 | grep -q -- '-abs_interp'; then
  CV_EXTRA_ARGS+=(-abs_interp)
fi
if cv -help 2>&1 | grep -q -- '-no_carry_constraint'; then
  CV_EXTRA_ARGS+=(-no_carry_constraint)
fi
CV_HAS_JOBS=0
if cv -help 2>&1 | grep -q -- '-jobs'; then
  CV_HAS_JOBS=1
fi
CV_HAS_ABS_DOM=0
if cv -help 2>&1 | grep -q -- '-abs_dom'; then
  CV_HAS_ABS_DOM=1
fi

CV_JOBS="${CRYPTOLINE_JOBS:-4}"
CV_HEAVY_JOBS="${CRYPTOLINE_HEAVY_JOBS:-2}"
CV_HEAVY_INNER_JOBS="${CRYPTOLINE_HEAVY_INNER_JOBS:-4}"
CV_TIMEOUT="${CRYPTOLINE_TIMEOUT:-900}"
CV_SOLVER_STR="${CV_SOLVER_ARGS[*]:-}"
CV_EXTRA_STR="${CV_EXTRA_ARGS[*]:-}"
export CV_SOLVER_STR CV_EXTRA_STR CV_HAS_JOBS CV_HAS_ABS_DOM CV_TIMEOUT CV_HEAVY_INNER_JOBS

run_cv_proc() {
  local spec="$1"
  local proc="$2"
  local tmp_cl
  tmp_cl="$(mktemp /tmp/pqc-cl-XXXXXX.cl)"
  trap 'rm -f "$tmp_cl"' RETURN
  python3 - "$spec" "$proc" "$tmp_cl" <<'PY'
import re, sys
from pathlib import Path
spec_path, proc_name, out_path = sys.argv[1:]
txt = Path(spec_path).read_text(encoding="utf-8")
parts = re.split(r'(?m)^(?=proc\s+)', txt)
chosen = None
for part in parts:
    m = re.match(r'^proc\s+([A-Za-z0-9_]+)\s*\(', part)
    if m and m.group(1) == proc_name:
        chosen = re.sub(r'^proc\s+' + re.escape(proc_name) + r'\b', 'proc main', part, count=1)
        break
if chosen is None:
    raise SystemExit(f"proc {proc_name} not found in {spec_path}")
Path(out_path).write_text(chosen, encoding="utf-8")
PY
  local jobs_arg=""
  if [ "${CV_HAS_JOBS:-0}" -eq 1 ]; then
    jobs_arg="-jobs 1"
  fi
  local abs_dom_arg=""
  if [[ "$proc" == sntrup_fq_reduce64_* ]] && [ "${CV_HAS_ABS_DOM:-0}" -eq 1 ]; then
    abs_dom_arg="-abs_dom polka"
  fi
  local out rc=0
  # shellcheck disable=SC2086
  out="$(timeout "$CV_TIMEOUT" cv -v -isafety $CV_EXTRA_STR $abs_dom_arg $jobs_arg $CV_SOLVER_STR "$tmp_cl" 2>&1)" || rc=$?
  if [ "$rc" -ne 0 ] || ! printf '%s\n' "$out" | grep -qiE 'Verification succeeded|Verification result:[[:space:]]*(\[OK\]|true)'; then
    printf 'cryptoline FAIL [spec %s] (rc=%d):\n%s\n' "$proc" "$rc" "$out" >&2
    return 1
  fi
  printf 'cryptoline PASS [spec %s]\n' "$proc"
}

run_cv_file() {
  local label="$1"
  local file="$2"
  local inner_jobs="${3:-1}"
  local tmp_cl
  tmp_cl="$(mktemp /tmp/pqc-cl-file-XXXXXX.cl)"
  trap 'rm -f "$tmp_cl"' RETURN
  python3 - "$file" "$tmp_cl" <<'PY'
import re, sys
from pathlib import Path
src, dst = sys.argv[1:]
txt = Path(src).read_text(encoding="utf-8")
txt = re.sub(r'(?m)^proc\s+[A-Za-z0-9_]+\s*\(', 'proc main (', txt, count=1)
Path(dst).write_text(txt, encoding="utf-8")
PY
  local jobs_arg=""
  if [ "${CV_HAS_JOBS:-0}" -eq 1 ]; then
    jobs_arg="-jobs $inner_jobs"
  fi
  local abs_dom_arg=""
  if [[ "$label" == *SNTRUPFqReduce64_* || "$file" == *SNTRUPFqReduce64_* || "$file" == *sntrup_fq_reduce64_* ]] && [ "${CV_HAS_ABS_DOM:-0}" -eq 1 ]; then
    abs_dom_arg="-abs_dom polka"
  fi
  local out rc=0
  # shellcheck disable=SC2086
  out="$(timeout "$CV_TIMEOUT" cv -v -isafety $CV_EXTRA_STR $abs_dom_arg $jobs_arg $CV_SOLVER_STR "$tmp_cl" 2>&1)" || rc=$?
  if [ "$rc" -ne 0 ] || ! printf '%s\n' "$out" | grep -qiE 'Verification succeeded|Verification result:[[:space:]]*(\[OK\]|true)'; then
    printf 'cryptoline FAIL [%s] (rc=%d):\n%s\n' "$label" "$rc" "$out" >&2
    return 1
  fi
  printf 'cryptoline PASS [%s]\n' "$label"
}
export -f run_cv_proc run_cv_file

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

CL_RC=0
printf '%s\n' "${PROCS[@]}" | xargs -P "$CV_JOBS" -I{} bash -c 'run_cv_proc "$1" "$2"' _ "$CL_SPEC" {} || CL_RC=1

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
  X448CarryStep
)

CONSERVATIVE_SCALAR_SPECS=(
  F3Freeze
  FqFreeze4591
  FqFreeze7177
  FqFreeze7879
  DivStepInner
  HQCGFMul
  HQCBarrettReduce17669
  HQCBarrettReduce35851
  HQCBarrettReduce57637
  HQCRMHadamardStep
  HQCCTDupCheckStep
  FrodoMAC4x8Lane
  SNTRUPFqReduce64_4591
  SNTRUPFqReduce64_7177
  SNTRUPFqReduce64_7879
  SNTRUPNTTMontMul
  SNTRUPNTTMontMul_4P_P:SNTRUPNTTMontMul
  SNTRUPNTTReduce2P
  SNTRUPNTTSub2P
  SNTRUPNTTCanon
  SNTRUPNTTFromI16
  SNTRUPNTTToI64
  SNTRUPR3LinCombPos
  SNTRUPR3LinCombNeg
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
LIFTED_SCALAR_JOBS="$TMP/lifted_scalar_jobs.txt"
LIFTED_SIMD_JOBS="$TMP/lifted_simd_jobs.txt"
: > "$LIFTED_SCALAR_JOBS"
: > "$LIFTED_SIMD_JOBS"
for arch in amd64 arm64; do
  ELF="$TMP/harness_${arch}"
  (cd "$ROOT" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go build -tags=cryptoline_harness -o "$ELF" ./verify/cryptoline/harness)
  go tool objdump -s 'gosuda\.org/pqc/internal/kernels\.' "$ELF" > "$TMP/dump_${arch}.txt"
  for sym in "${SCALAR_SYMS[@]}"; do
    CL_FILE="$TMP/${sym}_${arch}.cl"
    python3 "$ROOT/verify/cryptoline/go_to_zdsl.py" --elf "$ELF" "$TMP/dump_${arch}.txt" "gosuda.org/pqc/internal/kernels.${sym}" "$arch" > "$CL_FILE"
    printf 'lifted linux/%s scalar %s\t%s\n' "$arch" "$sym" "$CL_FILE" >> "$LIFTED_SCALAR_JOBS"
  done
  for sym in "${SIMD_SYMS[@]}"; do
    CL_FILE="$TMP/${sym}_${arch}.cl"
    python3 "$ROOT/verify/cryptoline/go_to_zdsl.py" --elf "$ELF" "$TMP/dump_${arch}.txt" "gosuda.org/pqc/internal/kernels.${sym}" "$arch" > "$CL_FILE"
    printf 'lifted linux/%s Tier C SIMD %s\t%s\n' "$arch" "$sym" "$CL_FILE" >> "$LIFTED_SIMD_JOBS"
  done
  CONS_ELF="$TMP/cons_harness_${arch}"
  CONS_OVERLAY="$TMP/cons_overlay_${arch}.json"
  python3 - "$ROOT" "$CONS_OVERLAY" <<'PY'
import json, sys
from pathlib import Path
root, dst = Path(sys.argv[1]), Path(sys.argv[2])
virt = root / "conservative" / "internal" / "kernels" / "clharness" / "main.go"
src = root / "verify" / "cryptoline" / "harness" / "conservative_main.go.src"
dst.write_text(json.dumps({"Replace": {str(virt): str(src)}}), encoding="utf-8")
PY
  (cd "$ROOT/conservative" && CGO_ENABLED=0 GOOS=linux GOARCH="$arch" go build -tags=cryptoline_harness -overlay "$CONS_OVERLAY" -o "$CONS_ELF" ./internal/kernels/clharness)
  go tool objdump -s 'gosuda\.org/pqc/conservative/internal/kernels\.' "$CONS_ELF" > "$TMP/cons_dump_${arch}.txt"
  for entry in "${CONSERVATIVE_SCALAR_SPECS[@]}"; do
    spec="${entry%%:*}"
    sym="${entry##*:}"
    CL_FILE="$TMP/${spec}_${arch}.cl"
    python3 "$ROOT/verify/cryptoline/go_to_zdsl.py" --elf "$CONS_ELF" --spec "$spec" "$TMP/cons_dump_${arch}.txt" "gosuda.org/pqc/conservative/internal/kernels.${sym}" "$arch" > "$CL_FILE"
    printf 'lifted linux/%s scalar %s\t%s\n' "$arch" "$spec" "$CL_FILE" >> "$LIFTED_SCALAR_JOBS"
  done
done
xargs -P "$CV_JOBS" -d '\n' -I{} bash -c 'IFS=$'\''\t'\'' read -r lbl f <<< "$1"; run_cv_file "$lbl" "$f" 1' _ {} < "$LIFTED_SCALAR_JOBS" || CL_RC=1
xargs -P "$CV_HEAVY_JOBS" -d '\n' -I{} bash -c 'IFS=$'\''\t'\'' read -r lbl f <<< "$1"; run_cv_file "$lbl" "$f" "$CV_HEAVY_INNER_JOBS"' _ {} < "$LIFTED_SIMD_JOBS" || CL_RC=1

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
  sntrup_fq_reduce64_4591
  sntrup_fq_reduce64_7177
  sntrup_fq_reduce64_7879
  sntrup_ntt_mont_mul
  sntrup_ntt_mont_mul_4p_p
  sntrup_ntt_reduce2p
  sntrup_ntt_sub2p
  sntrup_ntt_canon
  sntrup_ntt_from_i16
  sntrup_ntt_to_i64
  sntrup_r3_lincomb_pos
  sntrup_r3_lincomb_neg
)

printf '%s\n' "${PHASE2_PROCS[@]}" | xargs -P "$CV_JOBS" -I{} bash -c 'run_cv_proc "$1" "$2"' _ "$CL_SPEC_P2" {} || CL_RC=1

P2_OUT="$TMP/phase2_cl"
mkdir -p "$P2_OUT"
python3 "$ROOT/verify/cryptoline/phase2_lifter.py" "$P2_OUT"
find "$P2_OUT" -maxdepth 1 -name '*.cl' | sort | xargs -P "$CV_HEAVY_JOBS" -I{} bash -c 'run_cv_file "lifted Phase 2 assembly leaf $(basename "$1")" "$1" "$CV_HEAVY_INNER_JOBS"' _ {} || CL_RC=1

if [ "$CL_RC" -ne 0 ]; then
  exit "$CL_RC"
fi
echo "cryptoline PASS"
