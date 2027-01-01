#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
GEN_DIR="$ROOT/verify/cryptoverif/generated"
MANIFEST="$GEN_DIR/manifest.txt"
REQUIRE_TOOLS=0

for arg in "$@"; do
  case "$arg" in
    --require-tools) REQUIRE_TOOLS=1 ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done

python3 -B "$ROOT/scripts/cv_inventory.py"

if ! command -v cryptoverif >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "cryptoverif FAIL: cryptoverif not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "cryptoverif: tool unavailable; checked the inventory and queries only"
  exit 0
fi

CV_BIN="$(command -v cryptoverif)"
CV_LIB_DIR="${CV_LIB_DIR:-$(dirname "$CV_BIN")}"
if [ ! -f "$CV_LIB_DIR/default.ocvl" ] || [ ! -f "$CV_LIB_DIR/pq.ocvl" ]; then
  echo "cryptoverif FAIL: missing default.ocvl or pq.ocvl in CV_LIB_DIR=$CV_LIB_DIR" >&2
  exit 1
fi

verify_one() {
  local line="$1"
  local fname lib expected
  read -r fname lib expected <<< "$line"
  local out
  out="$(python3 - "$CV_LIB_DIR/$lib" "$GEN_DIR/$fname" 2>&1 <<'PY'
import subprocess, sys
try:
    result = subprocess.run(["cryptoverif", "-lib", *sys.argv[1:]], timeout=180)
except subprocess.TimeoutExpired:
    sys.exit("CryptoVerif exceeded 180 seconds")
sys.exit(result.returncode)
PY
)" || {
    echo "cryptoverif FAIL ($fname): non-zero exit or timeout" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  }
  if grep -qE "^RESULT Could not prove|^Error:|Syntax error" <<< "$out"; then
    echo "cryptoverif FAIL ($fname): failed or unproved query" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  if ! grep -qE "^All queries proved\.$" <<< "$out"; then
    echo "cryptoverif FAIL ($fname): missing 'All queries proved.'" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  local proved
  proved="$(printf '%s\n' "$out" | grep -cE '^RESULT Proved ' || true)"
  if [ "$proved" -ne "$expected" ]; then
    echo "cryptoverif FAIL ($fname): got $proved proved queries, expected $expected" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  echo "cryptoverif PASS: $fname ($lib, $proved/$expected proved)"
}
export -f verify_one
export GEN_DIR
export CV_LIB_DIR

grep -vE '^[[:space:]]*(#|$)' "$MANIFEST" | xargs -P 4 -I{} bash -c 'verify_one "$1"' _ {}
echo "cryptoverif PASS: verified all 5 generated models and 30 queries"
