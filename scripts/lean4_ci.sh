#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

CACHED_AXIOMS_ONLY=0
if [ "${1:-}" = "--cached-axioms-check" ]; then
  CACHED_AXIOMS_ONLY=1
fi

if ! find spec/lean4/Spec -type f -name "*.lean" -print0 | xargs -0 awk '{
  line = $0
  sub(/--.*/, "", line)
  if (line ~ /(^|[^A-Za-z0-9_])(native_decide|unsafe|implemented_by|extern|sorry|partial)([^A-Za-z0-9_]|$)/ ||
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
  echo "lean4-ci: found forbidden native_decide/unsafe/implemented_by/extern/sorry/partial/axiom in spec/lean4/Spec" >&2
  exit 1
fi

run_unbuf() {
  if command -v stdbuf >/dev/null 2>&1; then
    stdbuf -oL -eL "$@"
  else
    "$@"
  fi
}

cd "$ROOT/spec/lean4"
TMP_OUT="$(mktemp)"
TMP_BUILD_OUT="$(mktemp)"
TMP_AX_LEAN="$(mktemp "$ROOT/spec/lean4/.axioms_check_XXXXXX.lean")"
TMP_VGM_LEAN="$(mktemp "$ROOT/spec/lean4/.axioms_vgm_XXXXXX.lean")"
cleanup() {
  rm -f "$TMP_OUT" "$TMP_BUILD_OUT" "$TMP_AX_LEAN" "$TMP_VGM_LEAN"
}
trap cleanup EXIT

if [ "$CACHED_AXIOMS_ONLY" -eq 1 ]; then
  run_unbuf lake build Spec GoModel export_artifacts verify_go_models 2>&1 | tee "$TMP_BUILD_OUT"
else
  lake clean
  run_unbuf lake build Spec GoModel export_artifacts verify_go_models 2>&1 | tee "$TMP_OUT"
fi

python3 - "$TMP_AX_LEAN" "$TMP_VGM_LEAN" "$CACHED_AXIOMS_ONLY" <<'PY'
import glob, re, sys
from pathlib import Path

ax_path, vgm_path, cached_only = sys.argv[1], sys.argv[2], sys.argv[3] == "1"
decl_re = re.compile(r"^(\s*(?:(?:@\[[^\]]*\]|(?:private|protected|scoped))\s+)*)(?:theorem|lemma)\s+([A-Za-z0-9_.]+)")
imports: list[str] = []
declared_main: list[str] = []
declared_vgm: list[str] = []
for p in sorted(glob.glob("Spec/**/*.lean", recursive=True)):
    rel = Path(p).with_suffix("")
    mod = ".".join(rel.parts)
    if mod != "Spec.VerifyGoModels":
        imports.append(mod)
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
            full = ".".join(ns + [m2.group(2)]) if ns else m2.group(2)
            if mod == "Spec.VerifyGoModels":
                declared_vgm.append(full)
            else:
                declared_main.append(full)

def build_sweep(mod_cond: str, label: str) -> str:
    return f"""
open Lean in
private def isCompilerAuxName (n : Name) : Bool :=
  let s := n.toString
  s.endsWith "._cstage1" || s.endsWith "._cstage2" || s.endsWith "._boxed" ||
    s.endsWith "._rarg" || s.endsWith "._redArg" || (s.splitOn "._spec_").length > 1

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name :=
    Std.HashSet.empty
      |>.insert `propext
      |>.insert `Classical.choice
      |>.insert `Quot.sound
      |>.insert `Lean.ofReduceBool
  let mut checked := 0
  let mut st : CollectAxioms.State := {{}}
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if {mod_cond} then
      let mdata := env.header.moduleData[idx]!
      for ci in mdata.constants do
        if isCompilerAuxName ci.name then
          continue
        match ci with
        | .thmInfo _ | .defnInfo _ =>
          let (_, st') := (CollectAxioms.collect ci.name).run env st
          st := st'
          checked := checked + 1
        | .opaqueInfo _ =>
          throwError "unexpected opaque/partial declaration {{ci.name}} in {{modName}}"
        | .axiomInfo _ =>
          throwError "unexpected axiom declaration {{ci.name}} in {{modName}}"
        | _ => pure ()
  for ax in st.axioms do
    if !allowed.contains ax then
      throwError "disallowed axiom {{ax}} used in {label}"
  IO.println s!"lean4-ci kernel sweep PASS ({label}): checked {{checked}} theorem/def declarations (axioms: {{st.axioms.toList}})"
"""

main_lines = ["import Lean"] + [f"import {m}" for m in imports] + [build_sweep("modName.getRoot == `Spec", "Spec.*")]
if cached_only:
    main_lines += [f"#print axioms {t}" for t in sorted(set(declared_main))]
Path(ax_path).write_text("\n".join(main_lines) + "\n", encoding="utf-8")

vgm_lines = ["import Lean", "import Spec.VerifyGoModels", build_sweep("modName == `Spec.VerifyGoModels", "Spec.VerifyGoModels")]
if cached_only:
    vgm_lines += [f"#print axioms {t}" for t in sorted(set(declared_vgm))]
Path(vgm_path).write_text("\n".join(vgm_lines) + "\n", encoding="utf-8")
PY

if [ "$CACHED_AXIOMS_ONLY" -eq 1 ]; then
  run_unbuf lake env lean "$TMP_AX_LEAN" 2>&1 | tee "$TMP_OUT"
  run_unbuf lake env lean "$TMP_VGM_LEAN" 2>&1 | tee -a "$TMP_OUT"
else
  run_unbuf lake env lean "$TMP_AX_LEAN" 2>&1 | tee -a "$TMP_BUILD_OUT"
  run_unbuf lake env lean "$TMP_VGM_LEAN" 2>&1 | tee -a "$TMP_BUILD_OUT"
fi

if grep -qF "declaration uses 'sorry'" "$TMP_OUT" || grep -qF "declaration uses 'sorry'" "$TMP_BUILD_OUT"; then
  echo "lean4-ci: found sorry in lake build output" >&2
  exit 1
fi

python3 - "$TMP_OUT" <<'PY'
import glob, re, sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}
text = Path(sys.argv[1]).read_text(encoding="utf-8")
deps = list(re.finditer(r"'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]", text))
none = list(re.finditer(r"'([A-Za-z0-9_.]+)' does not depend on any axioms", text))
total = len(deps) + len(none)
if total < 450:
    raise SystemExit(f"expected >= 450 #print axioms lines, got {total}")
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

run_lean_exe() {
  local exe="$1"
  local src="$2"
  local out
  if out="$(run_unbuf lake exe "$exe" 2>&1)"; then
    printf "%s\n" "$out" | tee -a "$TMP_BUILD_OUT"
    return 0
  fi
  if printf "%s\n" "$out" | grep -qF "SG_READ_ONLY"; then
    run_unbuf lake env lean --run "$src" 2>&1 | tee -a "$TMP_BUILD_OUT"
    return 0
  fi
  printf "%s\n" "$out" >&2
  return 1
}

run_lean_exe export_artifacts Spec/Main.lean
run_lean_exe verify_go_models Spec/VerifyGoModels.lean

if grep -qF "declaration uses 'sorry'" "$TMP_BUILD_OUT"; then
  echo "lean4-ci: found sorry in lake exe output" >&2
  exit 1
fi
