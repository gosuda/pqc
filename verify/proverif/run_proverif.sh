#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
GEN_DIR="$ROOT/verify/proverif/generated"
MANIFEST="$GEN_DIR/manifest.txt"
REQUIRE_TOOLS=0

for arg in "$@"; do
  case "$arg" in
    --require-tools) REQUIRE_TOOLS=1 ;;
    *) echo "unknown option: $arg" >&2; exit 2 ;;
  esac
done

if [ ! -f "$MANIFEST" ]; then
  echo "proverif FAIL: missing $MANIFEST (run make pqcgen)" >&2
  exit 1
fi

COUNT=0
while IFS= read -r line; do
  case "$line" in
    ""|\#*) continue ;;
  esac
  fname="${line%% *}"
  expected="${line#* }"
  if [ ! -s "$GEN_DIR/$fname" ]; then
    echo "proverif FAIL: missing or empty model $fname" >&2
    exit 1
  fi
  COUNT=$((COUNT + 1))
done < "$MANIFEST"

if [ "$COUNT" -lt 16 ]; then
  echo "proverif FAIL: expected >= 16 generated models, found $COUNT" >&2
  exit 1
fi

if ! command -v proverif >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "proverif FAIL: proverif not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "proverif: proverif not in PATH; verified $COUNT non-empty generated models and manifest.txt"
  exit 0
fi

verify_one() {
  local line="$1"
  local fname="${line%% *}"
  local expected="${line#* }"
  local out
  if command -v timeout >/dev/null 2>&1; then
    out="$(timeout 120 proverif "$GEN_DIR/$fname" 2>&1)" || {
      echo "proverif FAIL ($fname): non-zero exit or timeout" >&2
      printf '%s\n' "$out" | tail -n 80 >&2
      return 1
    }
  else
    out="$(proverif "$GEN_DIR/$fname" 2>&1)" || {
      echo "proverif FAIL ($fname): non-zero exit" >&2
      printf '%s\n' "$out" | tail -n 80 >&2
      return 1
    }
  fi
  if printf '%s\n' "$out" | grep -qE "is false\.|cannot be proved\.|^Error:|Syntax error"; then
    echo "proverif FAIL ($fname): failed or unproved query" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  local trues
  trues="$(printf '%s\n' "$out" | grep -cE '^RESULT .* is true\.$' || true)"
  if [ "$trues" -lt "$expected" ]; then
    echo "proverif FAIL ($fname): got $trues true results, expected >= $expected" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  echo "proverif PASS: $fname ($trues/$expected true)"
}
export -f verify_one
export GEN_DIR

grep -vE '^[[:space:]]*(#|$)' "$MANIFEST" | xargs -P 4 -I{} bash -c 'verify_one "$1"' _ {}
echo "proverif PASS: verified all $COUNT generated models"
