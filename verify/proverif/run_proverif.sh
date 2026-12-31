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

if [ "$COUNT" -ne 37 ] || [ "$QUERIES" -ne 112 ]; then
  echo "proverif FAIL: expected 37 generated models and 112 manifest queries, found $COUNT and $QUERIES" >&2
  exit 1
fi

python3 - "$GEN_DIR" "$MANIFEST" <<'PY'
import re, sys
from pathlib import Path

gen_dir, manifest = Path(sys.argv[1]), Path(sys.argv[2])
ev_re = re.compile(
    r"^event\s+([A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\.",
    re.MULTILINE,
)
for raw in manifest.read_text(encoding="utf-8").splitlines():
    line = raw.strip()
    if not line or line.startswith("#"):
        continue
    fname = line.split()[0]
    text = (gen_dir / fname).read_text(encoding="utf-8")
    if not ev_re.findall(text):
        raise SystemExit(f"proverif FAIL ({fname}): declares 0 reachability acceptance events (fail closed)")
PY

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
  local fname expected
  read -r fname expected <<< "$line"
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

  # Reachability sanity check: ensure terminal acceptance events are genuinely reachable (non-vacuous).
  local tmp_reach_dir tmp_reach
  tmp_reach_dir="$(mktemp -d /tmp/pqc-pv-reach-XXXXXX)"
  tmp_reach="$tmp_reach_dir/reach.pv"
  trap 'rm -rf "$tmp_reach_dir"' RETURN
  local reach_expected
  reach_expected="$(python3 - "$GEN_DIR/$fname" "$tmp_reach" <<'PY'
import re, sys
from pathlib import Path

src_path, dst_path = sys.argv[1:]
text = Path(src_path).read_text(encoding="utf-8")
ev_re = re.compile(
    r"^event\s+([A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\.",
    re.MULTILINE,
)
# Strip (* ... *) comments before extracting acceptance events or stripping security queries
# so commented text or weaksecret/noninterf directives cannot break reachability checks.
no_comments = re.sub(r"(?s)\(\*.*?\*\)", "", text)
matches = ev_re.findall(no_comments)
if not matches:
    print(0)
    raise SystemExit(0)

# Strip original security queries (query, weaksecret, noninterf) and insert a combined reachability query.
# For equational-DH models, check phase-0 reachability (replacing `(phase 1; ...)` with `0`):
# any concrete trace reaching acceptance events in phase 0 is strictly stronger (honest reachability
# prior to static-key compromise) and valid in the full process, avoiding equational phase-1 blowup.
stripped = re.sub(r"(?ms)^(?:query|weaksecret|noninterf)\b.*?\.\s*$", "", no_comments)
m_top_proc = re.search(r"(?m)^process\b", stripped)
if m_top_proc and "equation forall" in stripped:
    proc_tail = stripped[m_top_proc.start() :]
    buf, i, n = [], 0, len(proc_tail)
    while i < n:
        if re.match(r"\(\s*phase\s+1\b", proc_tail[i:]):
            depth, j = 1, i + 1
            while j < n and depth > 0:
                if proc_tail[j] == "(":
                    depth += 1
                elif proc_tail[j] == ")":
                    depth -= 1
                j += 1
            buf.append("0")
            i = j
        else:
            buf.append(proc_tail[i])
            i += 1
    stripped = stripped[: m_top_proc.start()] + "".join(buf)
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
  if command -v timeout >/dev/null 2>&1; then
    rout="$(timeout 120 proverif "$tmp_reach" 2>&1)" || {
      echo "proverif FAIL ($fname reachability): non-zero exit or timeout" >&2
      printf '%s\n' "$rout" | tail -n 80 >&2
      return 1
    }
  else
    rout="$(proverif "$tmp_reach" 2>&1)" || {
      echo "proverif FAIL ($fname reachability): non-zero exit" >&2
      printf '%s\n' "$rout" | tail -n 80 >&2
      return 1
    }
  fi
  if printf '%s\n' "$rout" | grep -qE "is true\.|cannot be proved\.|^Error:|Syntax error"; then
    echo "proverif FAIL ($fname reachability): vacuous or unproved acceptance event" >&2
    printf '%s\n' "$rout" | tail -n 80 >&2
    return 1
  fi
  local falses
  falses="$(printf '%s\n' "$rout" | grep -cE '^RESULT not event\(.*\) is false\.$' || true)"
  if [ "$falses" -lt "$reach_expected" ]; then
    echo "proverif FAIL ($fname reachability): got $falses reachable events, expected $reach_expected" >&2
    printf '%s\n' "$rout" | tail -n 80 >&2
    return 1
  fi
  echo "proverif REACHABLE: $fname ($falses/$reach_expected acceptance events reachable)"
}
export -f verify_one
export GEN_DIR

grep -vE '^[[:space:]]*(#|$)' "$MANIFEST" | xargs -P 4 -I{} bash -c 'verify_one "$1"' _ {}
echo "proverif PASS: verified all $COUNT generated models"
