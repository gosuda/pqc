#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
proof=Spec/Refinement/WireTranslation.lean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

(cd "$root/tools/go2lean" && go run ./cmd/wirecheck -repo-root "$root") > "$work/actual"
awk '
    /^-- BEGIN CHECKED WIRE IR$/ { if (++begins != 1 || ends) exit 1; next }
    /^-- END CHECKED WIRE IR$/ { if (++ends != 1 || begins != 1) exit 1; next }
    begins && !ends { print }
    END { if (begins != 1 || ends != 1) exit 1 }
' "$root/spec/lean4/$proof" > "$work/expected"
diff -u --label 'Lean proof IR' --label 'typed Go AST IR' "$work/expected" "$work/actual"
(cd "$root/spec/lean4" && lake env lean -DwarningAsError=true "$proof") | tee "$work/axioms"
python3 -I -B - "$work/axioms" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
pattern = re.compile(r"'Spec\.Refinement\.WireTranslation\.(\w+)' depends on axioms: \[([^]]*)\]")
rows = pattern.findall(text)
expected = {'decodeU16BE_translation', 'decodeU32BE_translation', 'validateStreamHeaderBounds_translation'}
if len(rows) != len(expected) or {key for key, _ in rows} != expected or pattern.sub('', text).strip():
    raise SystemExit('missing or unexpected Wire translation proof output')
for key, deps in rows:
    unknown = {name.strip() for name in deps.split(',') if name.strip()} - {'propext', 'Classical.choice', 'Quot.sound'}
    if unknown:
        raise SystemExit(f'{key}: unexpected axioms {sorted(unknown)}')
PY
