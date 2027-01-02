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
  echo "proverif FAIL: missing $MANIFEST (run make go2pv)" >&2
  exit 1
fi

COUNT=0
QUERIES=0
while IFS= read -r line; do
  case "$line" in
    ""|\#*) continue ;;
  esac
  read -r fname expected extra <<< "$line"
  if [ -z "${fname:-}" ] || [[ ! "$expected" =~ ^[1-9][0-9]*$ ]] || [ -n "$extra" ]; then
    echo "proverif FAIL: malformed manifest line: $line" >&2
    exit 1
  fi
  if [ ! -s "$GEN_DIR/$fname" ]; then
    echo "proverif FAIL: missing or empty model $fname" >&2
    exit 1
  fi
  COUNT=$((COUNT + 1))
  QUERIES=$((QUERIES + expected))
done < "$MANIFEST"

if [ "$COUNT" -ne 40 ] || [ "$QUERIES" -ne 127 ]; then
  echo "proverif FAIL: expected 40 generated models and 127 manifest queries, found $COUNT and $QUERIES" >&2
  exit 1
fi

python3 "$ROOT/verify/proverif/check_manifest.py" "$GEN_DIR"

if ! command -v proverif >/dev/null 2>&1; then
  if [ "$REQUIRE_TOOLS" -eq 1 ]; then
    echo "proverif FAIL: proverif not found in PATH (--require-tools)" >&2
    exit 1
  fi
  echo "proverif: proverif not in PATH; verified $COUNT non-empty generated models and manifest.txt"
  exit 0
fi

# The same wall-clock bound applies on systems without a timeout executable.
run_model() {
  python3 - "$1" <<'PY'
import subprocess, sys
try:
    result = subprocess.run(["proverif", sys.argv[1]], timeout=120)
except subprocess.TimeoutExpired:
    sys.exit("ProVerif exceeded 120 seconds")
sys.exit(result.returncode)
PY
}

verify_one() {
  local line="$1"
  local fname expected
  read -r fname expected <<< "$line"
  local out
  out="$(run_model "$GEN_DIR/$fname" 2>&1)" || {
    echo "proverif FAIL ($fname): non-zero exit or timeout" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  }
  if grep -qE "is false\.|cannot be proved\.|^Error:|Syntax error" <<< "$out"; then
    echo "proverif FAIL ($fname): failed or unproved query" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  local trues
  trues="$(printf '%s\n' "$out" | grep -cE '^RESULT .* is true\.$' || true)"
  if [ "$trues" -ne "$expected" ]; then
    echo "proverif FAIL ($fname): got $trues true results, expected $expected" >&2
    printf '%s\n' "$out" | tail -n 80 >&2
    return 1
  fi
  echo "proverif PASS: $fname ($trues/$expected true)"

  # Reachability sanity check: ensure terminal acceptance events are genuinely reachable (non-vacuous).
  local tmp_reach_dir tmp_reach
  tmp_reach_dir="$(mktemp -d "${TMPDIR:-/tmp}/pqc-pv-reach-XXXXXX")"
  tmp_reach="$tmp_reach_dir/reach.pv"
  trap 'rm -rf "$tmp_reach_dir"' RETURN
  local reach_expected
  reach_expected="$(python3 -B - "$GEN_DIR/$fname" "$tmp_reach" <<'PY'
import re, sys
from pathlib import Path

src_path, dst_path = sys.argv[1:]
sys.path.insert(0, str(Path(src_path).parent.parent))
from check_manifest import ACCEPTANCE as ev_re
text = Path(src_path).read_text(encoding="utf-8")
# Strip (* ... *) comments before extracting acceptance events or stripping security queries
# so commented text or weaksecret/noninterf directives cannot break reachability checks.
no_comments = re.sub(r"(?s)\(\*.*?\*\)", "", text)
matches = ev_re.findall(no_comments)
if not matches:
    print(0)
    raise SystemExit(0)

# Strip original security queries (query, weaksecret, noninterf) and insert a combined reachability query.
# For reachability (proving each acceptance event IS reachable via a concrete counterexample to `not event(...)`),
# restricting the top-level process to honest phase-0 sessions (replacing `(phase 1; ...)` and `PEER_DISHONEST`
# parallel branches with `0`) is strictly stronger: every trace of the honest phase-0 sub-process is a valid
# trace of the full process, proving honest reachability without phase-1 compromise or dishonest-peer blowup.
stripped = re.sub(r"(?ms)^(?:query|weaksecret|noninterf)\b.*?\.\s*$", "", no_comments)
m_top_proc = re.search(r"(?m)^process\b", stripped)
if m_top_proc:
    proc_tail = stripped[m_top_proc.start() :]
    def strip_top_branches(src: str) -> str:
        buf, i, n = [], 0, len(src)
        while i < n:
            if src[i] == "(":
                depth, j = 1, i + 1
                while j < n and depth > 0:
                    if src[j] == "(":
                        depth += 1
                    elif src[j] == ")":
                        depth -= 1
                    j += 1
                branch = src[i:j]
                if re.match(r"^\(\s*phase\s+1\b", branch) or (
                    re.match(r"^\(\s*!?[A-Za-z0-9_]+\(", branch)
                    and re.search(r"\bPEER_DISHONEST\b", branch)
                    and "|" not in branch
                ):
                    buf.append("0")
                    i = j
                    continue
            buf.append(src[i])
            i += 1
        return "".join(buf)

    if re.search(r"\bphase\s+1\b|\bPEER_DISHONEST\b", proc_tail):
        proc_tail = strip_top_branches(proc_tail)
    stripped = stripped[: m_top_proc.start()] + proc_tail
binders = []
queries = []
for idx, (ev_name, raw_types) in enumerate(matches):
    types = [t.strip() for t in raw_types.split(",") if t.strip()]
    if types:
        args = []
        for j, t in enumerate(types):
            vn = f"rx{idx}_{j}"
            binders.append(f"{vn} : {t}")
            args.append(vn)
        queries.append(f"event({ev_name}({', '.join(args)}))")
    else:
        queries.append(f"event({ev_name}())")

if binders:
    insert_block = "\nquery " + ", ".join(binders) + ";\n  " + ";\n  ".join(queries) + ".\n\n"
else:
    insert_block = "\nquery\n  " + ";\n  ".join(queries) + ".\n\n"
m_proc = re.search(r"(?m)^(?:let\s+|process\b)", stripped)
if not m_proc:
    raise SystemExit(f"could not locate let/process in {src_path}")
out_text = stripped[: m_proc.start()] + insert_block + stripped[m_proc.start() :]
Path(dst_path).write_text(out_text, encoding="utf-8")
print(len(queries))
PY
)"
  if [ "$reach_expected" -le 0 ]; then
    echo "proverif FAIL ($fname reachability): model declares 0 acceptance events (fail closed)" >&2
    return 1
  fi
  local rout
  rout="$(run_model "$tmp_reach" 2>&1)" || {
    echo "proverif FAIL ($fname reachability): non-zero exit or timeout" >&2
    printf '%s\n' "$rout" | tail -n 80 >&2
    return 1
  }
  if grep -qE "is true\.|cannot be proved\.|^Error:|Syntax error" <<< "$rout"; then
    echo "proverif FAIL ($fname reachability): vacuous or unproved acceptance event" >&2
    printf '%s\n' "$rout" | tail -n 80 >&2
    return 1
  fi
  local falses
  falses="$(printf '%s\n' "$rout" | grep -cE '^RESULT not event\(.*\) is false\.$' || true)"
  if [ "$falses" -ne "$reach_expected" ]; then
    echo "proverif FAIL ($fname reachability): got $falses reachable events, expected $reach_expected" >&2
    printf '%s\n' "$rout" | tail -n 80 >&2
    return 1
  fi
  echo "proverif REACHABLE: $fname ($falses/$reach_expected acceptance events reachable)"
}
export -f verify_one run_model
export GEN_DIR

grep -vE '^[[:space:]]*(#|$)' "$MANIFEST" | xargs -P 4 -I{} bash -c 'verify_one "$1"' _ {}
echo "proverif PASS: verified all $COUNT generated models"
