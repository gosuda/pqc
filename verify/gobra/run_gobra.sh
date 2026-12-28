#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
VALIDATOR="$ROOT/verify/gobra/validate_and_merge.py"
REQUIRE_TOOLS=0
EMIT_MANIFEST=0
SHARD="all"
JOBS="${GOBRA_JOBS:-2}"
CACHE_DIR="${GOBRA_CACHE_DIR:-}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --require-tools)
      REQUIRE_TOOLS=1
      shift
      ;;
    --emit-manifest)
      EMIT_MANIFEST=1
      shift
      ;;
    --shard)
      SHARD="$2"
      shift 2
      ;;
    --shard=*)
      SHARD="${1#--shard=}"
      shift
      ;;
    --jobs)
      JOBS="$2"
      shift 2
      ;;
    --jobs=*)
      JOBS="${1#--jobs=}"
      shift
      ;;
    --cache-dir)
      CACHE_DIR="$2"
      shift 2
      ;;
    --cache-dir=*)
      CACHE_DIR="${1#--cache-dir=}"
      shift
      ;;
    *)
      echo "unknown option: $1" >&2
      exit 2
      ;;
  esac
done

case "$SHARD" in
  all|core|stateful|cascade_exp) ;;
  *)
    echo "invalid --shard value: $SHARD (expected all|core|stateful|cascade_exp)" >&2
    exit 2
    ;;
esac

if [ "$EMIT_MANIFEST" -eq 1 ]; then
  python3 "$VALIDATOR" --root "$ROOT" --emit-manifest
  exit 0
fi

# Layer 1 offline preflight runs unconditionally (even without gobra installed).
python3 "$VALIDATOR" --root "$ROOT" --shard "$SHARD"

if ! command -v gobra >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "gobra FAIL: gobra not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "gobra: gobra not found in PATH; verified shard manifests, stubs, mirrors, and Gobra-subset contracts"
  exit 0
fi

if [ -n "$CACHE_DIR" ]; then
  mkdir -p "$CACHE_DIR"
fi

CACHE_SALT="${GOBRA_IMAGE:-local-gobra}"
TMPDIR_GOBRA="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_GOBRA"' EXIT

TARGETS_JSONL="$TMPDIR_GOBRA/targets.jsonl"
python3 "$VALIDATOR" --root "$ROOT" --shard "$SHARD" --list-targets --cache-salt "$CACHE_SALT" > "$TARGETS_JSONL"

PARALLEL_FILES="$TMPDIR_GOBRA/parallel.nul"
SERIAL_FILES="$TMPDIR_GOBRA/serial.txt"
python3 - "$TARGETS_JSONL" "$TMPDIR_GOBRA" "$PARALLEL_FILES" "$SERIAL_FILES" <<'PY'
import json, sys
from pathlib import Path

out_dir = Path(sys.argv[2])
par_paths: list[str] = []
ser_paths: list[str] = []
for idx, line in enumerate(Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()):
    if not line.strip():
        continue
    obj = json.loads(line)
    tpath = out_dir / f"target_{idx:04d}.json"
    tpath.write_text(line + "\n", encoding="utf-8")
    if obj.get("serial"):
        ser_paths.append(str(tpath))
    else:
        par_paths.append(str(tpath))

Path(sys.argv[3]).write_bytes(b"".join(p.encode("utf-8") + b"\0" for p in par_paths))
Path(sys.argv[4]).write_text("\n".join(ser_paths) + ("\n" if ser_paths else ""), encoding="utf-8")
PY

WORKER_SCRIPT="$TMPDIR_GOBRA/run_one.sh"
cat > "$WORKER_SCRIPT" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
ROOT="$1"
CACHE_DIR="$2"
LOG_DIR="$3"
TARGET_FILE="$4"

META="$(python3 - "$ROOT" "$TARGET_FILE" <<'PY'
import json, shlex, sys
from pathlib import Path
root = Path(sys.argv[1])
t = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
args = ["--module", t["module"]]
for inc in t["include_dirs"]:
    args.extend(["-I", str(root / inc)])
args.append("-i")
for f in t["files"]:
    args.append(str(root / f))
for st in t.get("stubs") or []:
    args.append(str(root / st))
print(f"TID={shlex.quote(t['id'])}")
print(f"TIMEOUT={int(t.get('timeout_sec', 480))}")
print(f"CHASH={shlex.quote(t['content_hash'])}")
print("ARGS=(" + " ".join(shlex.quote(a) for a in args) + ")")
PY
)"
eval "$META"

SAFE_ID="${TID//\//_}"
LOG_FILE="$LOG_DIR/${SAFE_ID}.log"

if [ -n "$CACHE_DIR" ] && [ -f "$CACHE_DIR/${SAFE_ID}.${CHASH}.ok" ]; then
  echo "gobra CACHE HIT: $TID ($CHASH)"
  exit 0
fi

t0=$SECONDS
rc=0
{
  echo "=== gobra: verifying $TID (timeout=${TIMEOUT}s) ==="
  if command -v timeout >/dev/null 2>&1; then
    timeout "$TIMEOUT" gobra "${ARGS[@]}" || rc=$?
  else
    gobra "${ARGS[@]}" || rc=$?
  fi
  echo "=== gobra: $TID finished (rc=$rc, $((SECONDS - t0))s) ==="
} >"$LOG_FILE" 2>&1 || rc=$?

if [ "$rc" -eq 0 ]; then
  cat "$LOG_FILE"
  echo "gobra PASS: $TID"
  if [ -n "$CACHE_DIR" ]; then
    rm -f "$CACHE_DIR/${SAFE_ID}."*".ok"
    printf "%s\n" "$CHASH" > "$CACHE_DIR/${SAFE_ID}.${CHASH}.ok"
  fi
  exit 0
else
  cat "$LOG_FILE" >&2
  echo "gobra FAIL: $TID (rc=$rc)" >&2
  exit "$rc"
fi
SH
chmod 0755 "$WORKER_SCRIPT"

GOBRA_RC=0
if [ -s "$PARALLEL_FILES" ]; then
  if ! xargs -0 -P "$JOBS" -n 1 "$WORKER_SCRIPT" "$ROOT" "$CACHE_DIR" "$TMPDIR_GOBRA" < "$PARALLEL_FILES"; then
    GOBRA_RC=1
  fi
fi

if [ -s "$SERIAL_FILES" ]; then
  while IFS= read -r tfile; do
    [ -z "$tfile" ] && continue
    if ! "$WORKER_SCRIPT" "$ROOT" "$CACHE_DIR" "$TMPDIR_GOBRA" "$tfile"; then
      GOBRA_RC=1
    fi
  done < "$SERIAL_FILES"
fi

if [ "$GOBRA_RC" -ne 0 ]; then
  exit "$GOBRA_RC"
fi
echo "gobra PASS (shard=$SHARD)"
