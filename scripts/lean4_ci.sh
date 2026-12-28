#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

if ! find spec/lean4/Spec -type f -name "*.lean" -print0 | xargs -0 awk '{
  line = $0
  sub(/--.*/, "", line)
  if (line ~ /(^|[^A-Za-z0-9_])(native_decide|unsafe|implemented_by|extern)([^A-Za-z0-9_]|$)/ ||
      line ~ /^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|scoped|local)[[:space:]]+)*axiom([^A-Za-z0-9_]|$)/) {
    print FILENAME ":" FNR ":" $0 > "/dev/stderr"
    bad = 1
  }
}
END {
  if (NR == 0) {
    print "lean4-ci: no .lean files found under spec/lean4/Spec" > "/dev/stderr"
    exit 1
  }
  exit bad
}'; then
  echo "lean4-ci: found forbidden native_decide/unsafe/implemented_by/extern/axiom in spec/lean4/Spec" >&2
  exit 1
fi

cd "$ROOT/spec/lean4"
lake clean

TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_OUT"' EXIT

stdbuf -oL -eL lake build 2>&1 | tee "$TMP_OUT"

if grep -qF "declaration uses 'sorry'" "$TMP_OUT"; then
  echo "lean4-ci: found sorry in lake build output" >&2
  exit 1
fi

python3 - "$TMP_OUT" <<'PY'
import glob, re, sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
text = Path(sys.argv[1]).read_text(encoding="utf-8")
deps = list(re.finditer(r"'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]", text))
none = list(re.finditer(r"'([A-Za-z0-9_.]+)' does not depend on any axioms", text))
total = len(deps) + len(none)
if total < 114:
    raise SystemExit(f"expected >= 114 #print axioms lines, got {total}")
bad = [
    a
    for m in deps
    for a in re.findall(r"[A-Za-z0-9_.]+", m.group(2))
    if a not in allowed
]
if bad:
    raise SystemExit(f"disallowed Lean axioms: {sorted(set(bad))}")
printed = {m.group(1) for m in deps} | {m.group(1) for m in none}
decl_re = re.compile(r"^(\s*(?:(?:@\[[^\]]*\]|(?:private|protected|scoped))\s+)*)(?:theorem|lemma)\s+([A-Za-z0-9_.]+)")
declared = set()
for p in sorted(glob.glob("Spec/**/*.lean", recursive=True)):
    ns: list[str] = []
    for raw in open(p, encoding="utf-8"):
        code = raw.split("--", 1)[0]
        m0 = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", code)
        if m0:
            ns.append(m0.group(1))
        m1 = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", code)
        if m1 and ns and ns[-1] == m1.group(1):
            ns.pop()
        m2 = decl_re.match(code)
        if m2 and not re.search(r"\bprivate\b", m2.group(1)):
            declared.add(".".join(ns + [m2.group(2)]) if ns else m2.group(2))
if not declared:
    raise SystemExit("no theorem/lemma declarations found under Spec/")
missing = sorted(declared - printed)
if missing:
    raise SystemExit(f"theorems missing #print axioms ({len(missing)}): {missing[:10]}")
print(f"lean4-ci PASS: verified {total} #print axioms declarations across {len(declared)} public theorems")
PY

lake exe export_artifacts
