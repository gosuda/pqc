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

if [ ! -f "$MANIFEST" ]; then
  echo "cryptoverif FAIL: missing $MANIFEST (run make pqcgen)" >&2
  exit 1
fi

COUNT=0
while IFS= read -r line; do
  case "$line" in
    ""|\#*) continue ;;
  esac
  read -r fname lib expected extra <<< "$line"
  if [ -z "${fname:-}" ] || [ -z "${lib:-}" ] || [ -z "${expected:-}" ] || [ -n "${extra:-}" ]; then
    echo "cryptoverif FAIL: malformed manifest line: $line" >&2
    exit 1
  fi
  if [ "$lib" != "pq" ] && [ "$lib" != "default" ]; then
    echo "cryptoverif FAIL: unsupported library $lib for $fname (want pq or default)" >&2
    exit 1
  fi
  case "$expected" in
    ''|*[!0-9]*)
      echo "cryptoverif FAIL: invalid expected query count $expected for $fname" >&2
      exit 1
      ;;
  esac
  if [ "$expected" -lt 1 ]; then
    echo "cryptoverif FAIL: expected query count must be >= 1 for $fname" >&2
    exit 1
  fi
  if [ ! -s "$GEN_DIR/$fname" ]; then
    echo "cryptoverif FAIL: missing or empty model $fname" >&2
    exit 1
  fi
  if ! grep -qE '^[[:space:]]*query[[:space:]]+' "$GEN_DIR/$fname"; then
    echo "cryptoverif FAIL: model $fname declares 0 queries" >&2
    exit 1
  fi
  COUNT=$((COUNT + 1))
done < "$MANIFEST"

if [ "$COUNT" -lt 5 ]; then
  echo "cryptoverif FAIL: expected >= 5 generated models, found $COUNT" >&2
  exit 1
fi

if ! command -v cryptoverif >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "cryptoverif FAIL: cryptoverif not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "cryptoverif: cryptoverif not in PATH; verified $COUNT non-empty generated models and manifest.txt"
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
  if command -v timeout >/dev/null 2>&1; then
    out="$(timeout 180 cryptoverif -lib "$CV_LIB_DIR/$lib" "$GEN_DIR/$fname" 2>&1)" || {
      echo "cryptoverif FAIL ($fname): non-zero exit or timeout" >&2
      printf '%s\n' "$out" | tail -n 80 >&2
      return 1
    }
  else
    out="$(cryptoverif -lib "$CV_LIB_DIR/$lib" "$GEN_DIR/$fname" 2>&1)" || {
      echo "cryptoverif FAIL ($fname): non-zero exit" >&2
      printf '%s\n' "$out" | tail -n 80 >&2
      return 1
    }
  fi
  if printf '%s\n' "$out" | grep -qE "^RESULT Could not prove|^Error:|Syntax error"; then
    echo "cryptoverif FAIL ($fname): failed or unproved query" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  if ! printf '%s\n' "$out" | grep -qE "^All queries proved\.$"; then
    echo "cryptoverif FAIL ($fname): missing 'All queries proved.'" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  local proved
  proved="$(printf '%s\n' "$out" | grep -cE '^RESULT Proved ' || true)"
  if [ "$proved" -lt "$expected" ]; then
    echo "cryptoverif FAIL ($fname): got $proved proved queries, expected >= $expected" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  echo "cryptoverif PASS: $fname ($lib, $proved/$expected proved)"
}
export -f verify_one
export GEN_DIR
export CV_LIB_DIR

grep -vE '^[[:space:]]*(#|$)' "$MANIFEST" | xargs -P 4 -I{} bash -c 'verify_one "$1"' _ {}
echo "cryptoverif PASS: verified all $COUNT generated models"
