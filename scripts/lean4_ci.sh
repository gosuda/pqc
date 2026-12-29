#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

MODE="all"
INCREMENTAL=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --cached-axioms-check|--incremental)
      INCREMENTAL=1
      shift
      ;;
    --specs)
      MODE="specs"
      shift
      ;;
    --refinement)
      MODE="refinement"
      shift
      ;;
    --all)
      MODE="all"
      shift
      ;;
    *)
      echo "usage: $0 [--all|--specs|--refinement] [--incremental|--cached-axioms-check]" >&2
      exit 2
      ;;
  esac
done

if ! find spec/lean4/Spec -type f -name "*.lean" -print0 | xargs -0 awk '{
  line = $0
  sub(/--.*/, "", line)
  if (line ~ /(^|[^A-Za-z0-9_])(native_decide|unsafe|implemented_by|extern|sorry|partial|opaque|admit|ofReduceBool|reduceBool|trustCompiler|addDecl|axiomDecl)([^A-Za-z0-9_]|$)/ ||
      line ~ /^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|scoped|local)[[:space:]]+)*axiom([^A-Za-z0-9_]|$)/ ||
      line ~ /^[[:space:]]*import[[:space:]]+Lean([^A-Za-z0-9_]|$)/) {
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
  echo "lean4-ci: found forbidden soundness token or import Lean in spec/lean4/Spec" >&2
  exit 1
fi

if [ "$MODE" = "specs" ]; then
  PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/scripts/check_lean_nonvacuity.py" --specs-only
else
  PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/scripts/check_lean_nonvacuity.py" --require-refinement-lib
  PYTHONDONTWRITEBYTECODE=1 python3 -m unittest "$ROOT/scripts/test_check_lean_nonvacuity.py"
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

case "$MODE" in
  specs)
    TARGETS=(Spec GoModel export_artifacts verify_go_models)
    ;;
  refinement)
    TARGETS=(Refinement)
    ;;
  all)
    TARGETS=(Spec GoModel Refinement export_artifacts verify_go_models)
    ;;
esac

if [ "$INCREMENTAL" -eq 1 ]; then
  run_unbuf lake build "${TARGETS[@]}" 2>&1 | tee "$TMP_BUILD_OUT"
else
  lake clean
  run_unbuf lake build "${TARGETS[@]}" 2>&1 | tee "$TMP_OUT"
fi

PYTHONDONTWRITEBYTECODE=1 python3 - "$ROOT" "$TMP_AX_LEAN" "$TMP_VGM_LEAN" "$INCREMENTAL" "$MODE" <<'PY'
import glob, json, sys
from pathlib import Path

root, ax_path, vgm_path, incremental, mode = (
    Path(sys.argv[1]),
    sys.argv[2],
    sys.argv[3],
    sys.argv[4] == "1",
    sys.argv[5],
)
sys.path.insert(0, str(root / "scripts"))
import check_lean_nonvacuity as nonvac  # noqa: E402


def want_module(mod: str) -> bool:
    if mod == "Spec.VerifyGoModels":
        return mode in ("all", "specs")
    is_ref = mod.startswith("Spec.Refinement.")
    if mode == "specs":
        return not is_ref
    if mode == "refinement":
        return is_ref
    return True


imports: list[str] = []
declared_main: list[str] = []
declared_vgm: list[str] = []
for p in sorted(glob.glob("Spec/**/*.lean", recursive=True)):
    rel = Path(p).with_suffix("")
    mod = ".".join(rel.parts)
    if not want_module(mod):
        continue
    if mod != "Spec.VerifyGoModels":
        imports.append(mod)
    parsed = nonvac.parse_lean_file(Path(p))
    for thm in parsed.theorems:
        if thm.is_private:
            continue
        if mod == "Spec.VerifyGoModels":
            declared_vgm.append(thm.qualified_name)
        else:
            declared_main.append(thm.qualified_name)


def build_sweep(mod_cond: str, label: str, expected_thms: list[str], min_floor: int) -> str:
    expected_lits = ", ".join(json.dumps(t) for t in sorted(set(expected_thms)))
    return f"""
open Lean in
private def isCompilerAuxDef (n : Name) : Bool :=
  let s := n.toString
  s.endsWith "._cstage1" || s.endsWith "._cstage2" || s.endsWith "._boxed" ||
    s.endsWith "._rarg" || s.endsWith "._redArg"

open Lean in
private def isCompilerAuxAxiom (defNames : Std.HashSet String) (n : Name) : Bool :=
  let s := n.toString
  let isSpecAux :=
    match s.splitOn "._spec_" with
    | [lhs, rest] => !rest.isEmpty && rest.all Char.isDigit && (lhs.splitOn "._at.").length >= 2
    | _ => false
  let isElambdaAux :=
    match s.splitOn "._elambda_" with
    | [base, rest] => !rest.isEmpty && rest.all Char.isDigit && defNames.contains base
    | _ => false
  isSpecAux || isElambdaAux

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name :=
    Std.HashSet.empty
      |>.insert `propext
      |>.insert `Classical.choice
      |>.insert `Quot.sound
      |>.insert `Lean.ofReduceBool
  let expectedThms : Array String := #[{expected_lits}]
  let mut checkedThms : Std.HashSet String := {{}}
  let mut thmCount := 0
  let mut defCount := 0
  let mut st : CollectAxioms.State := {{}}
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if {mod_cond} then
      let mdata := env.header.moduleData[idx]!
      let mut defNames : Std.HashSet String := {{}}
      for ci in mdata.constants do
        match ci with
        | .defnInfo _ => defNames := defNames.insert ci.name.toString
        | _ => pure ()
      for ci in mdata.constants do
        match ci with
        | .thmInfo _ =>
          let (_, st') := (CollectAxioms.collect ci.name).run env st
          st := st'
          checkedThms := checkedThms.insert ci.name.toString
          thmCount := thmCount + 1
        | .defnInfo _ =>
          if !isCompilerAuxDef ci.name then
            let (_, st') := (CollectAxioms.collect ci.name).run env st
            st := st'
            defCount := defCount + 1
        | .opaqueInfo _ =>
          throwError "unexpected opaque/partial declaration {{ci.name}} in {{modName}}"
        | .axiomInfo _ =>
          if !isCompilerAuxAxiom defNames ci.name then
            throwError "unexpected axiom declaration {{ci.name}} in {{modName}}"
        | _ => pure ()
  if thmCount < {min_floor} then
    throwError "expected >= {min_floor} kernel theorem declarations in {label}, got {{thmCount}}"
  for thmName in expectedThms do
    if !checkedThms.contains thmName then
      throwError "expected public theorem {{thmName}} not found in kernel environment for {label}"
  for ax in st.axioms do
    if !allowed.contains ax then
      throwError "disallowed axiom {{ax}} used in {label}"
  IO.println s!"lean4-ci kernel sweep PASS ({label}): checked {{thmCount}} theorems + {{defCount}} defs, verified {{expectedThms.size}} public theorems (axioms: {{st.axioms.toList}})"
"""


if mode == "refinement":
    cond = 'modName.toString.startsWith "Spec.Refinement."'
    label = "Spec.Refinement.*"
    main_floor = 180
elif mode == "specs":
    cond = 'modName.getRoot == `Spec && !(modName.toString.startsWith "Spec.Refinement.")'
    label = "Spec.* (non-Refinement)"
    main_floor = 600
else:
    cond = "modName.getRoot == `Spec"
    label = "Spec.*"
    main_floor = 800

main_lines = (
    ["import Lean"]
    + [f"import {m}" for m in imports]
    + [build_sweep(cond, label, declared_main, main_floor)]
)
if incremental:
    main_lines += [f"#print axioms {t}" for t in sorted(set(declared_main))]
Path(ax_path).write_text("\n".join(main_lines) + "\n", encoding="utf-8")

if mode in ("all", "specs"):
    vgm_lines = [
        "import Lean",
        "import Spec.VerifyGoModels",
        build_sweep("modName == `Spec.VerifyGoModels", "Spec.VerifyGoModels", declared_vgm, 0),
    ]
    if incremental:
        vgm_lines += [f"#print axioms {t}" for t in sorted(set(declared_vgm))]
    Path(vgm_path).write_text("\n".join(vgm_lines) + "\n", encoding="utf-8")
else:
    Path(vgm_path).write_text("", encoding="utf-8")
PY

if [ "$INCREMENTAL" -eq 1 ]; then
  run_unbuf lake env lean "$TMP_AX_LEAN" 2>&1 | tee "$TMP_OUT"
  if [ "$MODE" = "all" ] || [ "$MODE" = "specs" ]; then
    run_unbuf lake env lean "$TMP_VGM_LEAN" 2>&1 | tee -a "$TMP_OUT"
  fi
else
  run_unbuf lake env lean "$TMP_AX_LEAN" 2>&1 | tee -a "$TMP_BUILD_OUT"
  if [ "$MODE" = "all" ] || [ "$MODE" = "specs" ]; then
    run_unbuf lake env lean "$TMP_VGM_LEAN" 2>&1 | tee -a "$TMP_BUILD_OUT"
  fi
fi

if grep -qF "declaration uses 'sorry'" "$TMP_OUT" || grep -qF "declaration uses 'sorry'" "$TMP_BUILD_OUT"; then
  echo "lean4-ci: found sorry in lake build output" >&2
  exit 1
fi

PYTHONDONTWRITEBYTECODE=1 python3 - "$ROOT" "$TMP_OUT" "$TMP_BUILD_OUT" "$MODE" <<'PY'
import glob, re, sys
from pathlib import Path

root = Path(sys.argv[1])
text = Path(sys.argv[2]).read_text(encoding="utf-8")
build_text = Path(sys.argv[3]).read_text(encoding="utf-8")
mode = sys.argv[4]

sys.path.insert(0, str(root / "scripts"))
import check_lean_nonvacuity as nonvac  # noqa: E402

allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"}
min_floor = {"all": 800, "specs": 600, "refinement": 180}[mode]

deps_re = re.compile(r"'([A-Za-z0-9_.']+)' depends on axioms: \[([^\]]*)\]")
none_re = re.compile(r"'([A-Za-z0-9_.']+)' does not depend on any axioms")

for label, src_text in (("primary", text), ("build", build_text)):
    bad = [
        a
        for m in deps_re.finditer(src_text)
        for a in re.findall(r"[A-Za-z0-9_.']+", m.group(2))
        if a not in allowed
    ]
    if bad:
        raise SystemExit(f"disallowed Lean axioms in {label} output: {sorted(set(bad))}")

deps = list(deps_re.finditer(text))
none = list(none_re.finditer(text))
printed = {m.group(1) for m in deps} | {m.group(1) for m in none}


def want_module(mod: str) -> bool:
    if mod == "Spec.VerifyGoModels":
        return mode in ("all", "specs")
    is_ref = mod.startswith("Spec.Refinement.")
    if mode == "specs":
        return not is_ref
    if mode == "refinement":
        return is_ref
    return True


declared: set[str] = set()
for p in sorted(glob.glob("Spec/**/*.lean", recursive=True)):
    rel = Path(p).with_suffix("")
    mod = ".".join(rel.parts)
    if not want_module(mod):
        continue
    parsed = nonvac.parse_lean_file(Path(p))
    for thm in parsed.theorems:
        if not thm.is_private:
            declared.add(thm.qualified_name)

if not declared:
    raise SystemExit(f"no theorem/lemma declarations found under Spec/ for mode={mode}")

shard_verified = printed & declared
if len(shard_verified) < min_floor:
    raise SystemExit(
        f"expected >= {min_floor} target-shard #print axioms declarations for mode={mode}, "
        f"got {len(shard_verified)} (total printed={len(printed)}, declared={len(declared)})"
    )

missing = sorted(declared - printed)
if missing:
    raise SystemExit(f"theorems missing #print axioms ({len(missing)}): {missing[:10]}")

print(
    f"lean4-ci PASS ({mode}): verified {len(shard_verified)} target-shard #print axioms "
    f"declarations across {len(declared)} public theorems"
)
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

if [ "$MODE" = "all" ] || [ "$MODE" = "specs" ]; then
  run_lean_exe export_artifacts Spec/Main.lean
  PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/verify/cryptoline/check_simd_export_parity.py"
  run_lean_exe verify_go_models Spec/VerifyGoModels.lean
fi

if grep -qF "declaration uses 'sorry'" "$TMP_BUILD_OUT"; then
  echo "lean4-ci: found sorry in lake exe output" >&2
  exit 1
fi
