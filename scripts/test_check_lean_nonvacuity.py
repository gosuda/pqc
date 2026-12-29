#!/usr/bin/env python3
"""Unit tests for scripts/check_lean_nonvacuity.py covering all 4 hardened rules."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import check_lean_nonvacuity as checker  # noqa: E402


VALID_SCALAR_SPEC = """\
namespace Spec

def montgomeryReduce (x : Nat) : Nat := x % 17

theorem montgomeryReduce_lt (x : Nat) : montgomeryReduce x < 17 := by
  unfold montgomeryReduce
  exact Nat.mod_lt x (by decide)

#print axioms Spec.montgomeryReduce_lt

end Spec
"""

VALID_FOO_SPEC = """\
namespace Spec.Foo

def specOp (x : Nat) : Nat := x + 1

theorem specOp_pos (x : Nat) : 0 < specOp x := by
  unfold specOp
  omega

#print axioms Spec.Foo.specOp_pos

end Spec.Foo
"""

VALID_RUNTIME = """\
namespace Spec.GoModel.Runtime

def helper (x : Nat) : Nat := x

end Spec.GoModel.Runtime
"""

VALID_GOMODEL_FOO = """\
import Spec.GoModel.Runtime

namespace Spec.GoModel.Foo

def goOp (x : Nat) : Nat := x + 1

end Spec.GoModel.Foo
"""

VALID_GOMODEL_BAR = """\
import Spec.GoModel.Runtime

namespace Spec.GoModel.Bar

def goBar (x : Nat) : Nat := x % 17

end Spec.GoModel.Bar
"""

VALID_REFINEMENT_FOO = """\
import Spec.Foo
import Spec.GoModel.Runtime
import Spec.GoModel.Foo

namespace Spec.Refinement.Foo

open Spec.GoModel.Runtime

private theorem helper_priv (x : Nat) : x = x := rfl

theorem foo_refines_spec (x : Nat) :
    let y := Spec.GoModel.Foo.goOp x
    y = Spec.Foo.specOp x := by
  unfold Spec.GoModel.Foo.goOp Spec.Foo.specOp
  omega

#print axioms Spec.Refinement.Foo.foo_refines_spec

end Spec.Refinement.Foo
"""

VALID_REFINEMENT_BAR = """\
import Spec.Scalar
import Spec.GoModel.Runtime
import Spec.GoModel.Bar

namespace Spec.Refinement.Bar

theorem bar_refines_scalar (x : Nat) :
    Spec.GoModel.Bar.goBar x = Spec.montgomeryReduce x := by
  unfold Spec.GoModel.Bar.goBar Spec.montgomeryReduce
  simp only [Nat.mod_eq_of_lt]
  omega

#print axioms bar_refines_scalar

end Spec.Refinement.Bar
"""

VALID_GO2LEAN_YML = """\
version: 1
lean_namespace: Spec.GoModel

units:
  - name: Foo
    go_pkg: example.org/foo
  - name: Bar
    go_pkg: example.org/bar

excluded_files:
  - name: IgnoredExcluded
"""

VALID_LAKEFILE = """\
import Lake
open Lake DSL

package «spec» where
  leanOptions := #[]

lean_lib «Spec» where
  roots := #[`Spec]

lean_lib «Refinement» where
  roots := #[`Spec.Refinement]
"""


def write_text(path: Path, content: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


def create_valid_repo(root: Path) -> None:
    write_text(root / "spec/lean4/Spec/Scalar.lean", VALID_SCALAR_SPEC)
    write_text(root / "spec/lean4/Spec/Foo.lean", VALID_FOO_SPEC)
    write_text(root / "spec/lean4/Spec/GoModel/Runtime.lean", VALID_RUNTIME)
    write_text(root / "spec/lean4/Spec/GoModel/Foo.lean", VALID_GOMODEL_FOO)
    write_text(root / "spec/lean4/Spec/GoModel/Bar.lean", VALID_GOMODEL_BAR)
    write_text(root / "spec/lean4/Spec/Refinement/Foo.lean", VALID_REFINEMENT_FOO)
    write_text(root / "spec/lean4/Spec/Refinement/Bar.lean", VALID_REFINEMENT_BAR)
    write_text(root / "verify/go2lean.yml", VALID_GO2LEAN_YML)
    write_text(root / "spec/lean4/lakefile.lean", VALID_LAKEFILE)


class TestCheckLeanNonVacuity(unittest.TestCase):
    def test_valid_mini_repo_passes_all_four_rules(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            res = checker.run_checks(root, require_refinement_lib=True)
            self.assertTrue(res["ok"], f"Unexpected violations: {res['violations']}")
            self.assertEqual(res["summary"]["rule1_independent_specs_checked"], 2)
            self.assertEqual(res["summary"]["rule2_refinement_files_checked"], 2)
            self.assertEqual(res["summary"]["rule2_refinement_theorems_checked"], 2)
            self.assertEqual(res["summary"]["rule4_units_covered"], 2)
            self.assertEqual(res["summary"]["rule4_units_total"], 2)

    def test_cli_json_and_refinement_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT_DIR / "check_lean_nonvacuity.py"),
                    "--root",
                    str(root),
                    "--refinement-only",
                    "spec/lean4/Spec/Refinement/Foo.lean",
                    "--skip-coverage",
                    "--require-refinement-lib",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertTrue(payload["ok"])
            self.assertEqual(payload["summary"]["rule2_refinement_files_checked"], 1)
            self.assertFalse(payload["summary"]["rule4_coverage_checked"])

    def test_cli_specs_only_checks_rules_1_and_3b_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            # Break Refinement completely; --specs-only must still pass on clean non-Refinement specs.
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                "import Spec.Foo\ntheorem broken : True := trivial\n",
            )
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT_DIR / "check_lean_nonvacuity.py"),
                    "--root",
                    str(root),
                    "--specs-only",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertTrue(payload["ok"])
            self.assertTrue(payload["summary"]["specs_only"])
            self.assertEqual(payload["summary"]["rule2_refinement_files_checked"], 0)
            self.assertFalse(payload["summary"]["rule4_coverage_checked"])

            # Introduce Rule 3b violation in a non-Refinement spec; --specs-only must fail.
            write_text(
                root / "spec/lean4/Spec/Foo.lean",
                "import Lean\n" + VALID_FOO_SPEC,
            )
            proc_bad = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPT_DIR / "check_lean_nonvacuity.py"),
                    "--root",
                    str(root),
                    "--specs-only",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 1, proc_bad.stdout + proc_bad.stderr)
            payload_bad = json.loads(proc_bad.stdout)
            self.assertTrue(
                any(v["rule"] == "Rule3" and "import Lean" in v["message"] for v in payload_bad["violations"]),
                payload_bad["violations"],
            )

    # ------------------------------------------------------------------
    # Rule 1: Independent Spec Hygiene (Recursive + Transitive)
    # ------------------------------------------------------------------
    def test_rule1_rejects_independent_spec_importing_gomodel(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Tainted.lean",
                "import Spec.GoModel.Foo\nnamespace Spec.Tainted\nend Spec.Tainted\n",
            )
            res = checker.run_checks(root)
            self.assertFalse(res["ok"])
            self.assertTrue(
                any(v["rule"] == "Rule1" and "Spec.GoModel.Foo" in v["message"] for v in res["violations"]),
                res["violations"],
            )

    def test_rule1_rejects_independent_spec_importing_gomodel_umbrella(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Tainted2.lean",
                "import Spec.GoModel\nnamespace Spec.Tainted2\nend Spec.Tainted2\n",
            )
            res = checker.run_checks(root)
            self.assertFalse(res["ok"])
            self.assertTrue(any(v["rule"] == "Rule1" for v in res["violations"]))

    def test_rule1_rejects_nested_and_transitive_gomodel_imports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            # Exempt file imports GoModel; independent spec imports the exempt file transitively.
            write_text(
                root / "spec/lean4/Spec/ExportBridge.lean",
                "import Spec.GoModel.Foo\nnamespace Spec.ExportBridge\nend Spec.ExportBridge\n",
            )
            write_text(
                root / "spec/lean4/Spec/IndirectTaint.lean",
                "import Spec.ExportBridge\nnamespace Spec.IndirectTaint\nend Spec.IndirectTaint\n",
            )
            # Nested independent spec under Spec/Sub/ directly imports GoModel.
            write_text(
                root / "spec/lean4/Spec/Sub/NestedTaint.lean",
                "import Spec.GoModel.Bar\nnamespace Spec.Sub.NestedTaint\nend Spec.Sub.NestedTaint\n",
            )
            res = checker.run_checks(root)
            self.assertFalse(res["ok"])
            r1 = [v for v in res["violations"] if v["rule"] == "Rule1"]
            self.assertTrue(
                any("IndirectTaint.lean" in v["file"] and "transitively imports" in v["message"] for v in r1),
                r1,
            )
            self.assertTrue(
                any("Sub/NestedTaint.lean" in v["file"] and "Spec.GoModel.Bar" in v["message"] for v in r1),
                r1,
            )

    def test_rule1_allows_exempt_files_and_commented_imports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            for exempt in ("GoModel.lean", "VerifyGoModels.lean", "Main.lean", "ExportCustom.lean"):
                write_text(
                    root / "spec/lean4/Spec" / exempt,
                    "import Spec.GoModel.Foo\n",
                )
            write_text(
                root / "spec/lean4/Spec/CleanComments.lean",
                "-- import Spec.GoModel.Foo\n"
                "/- outer /- import Spec.GoModel.Bar -/ still comment -/\n"
                "namespace Spec.CleanComments\n"
                "def x : Nat := 1\n"
                "end Spec.CleanComments\n",
            )
            res = checker.run_checks(root)
            self.assertTrue(res["ok"], f"Unexpected violations: {res['violations']}")

    # ------------------------------------------------------------------
    # Rule 2: Refinement Bidirectional Coupling (Signature-Only)
    # ------------------------------------------------------------------
    def test_rule2_rejects_refinement_with_only_runtime_gomodel_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                """\
import Spec.Foo
import Spec.GoModel.Runtime

namespace Spec.Refinement.Foo

theorem only_runtime (x : Nat) : Spec.GoModel.Runtime.helper x = Spec.Foo.specOp x := by
  unfold Spec.GoModel.Runtime.helper
  omega

#print axioms Spec.Refinement.Foo.only_runtime

end Spec.Refinement.Foo
""",
            )
            res = checker.run_checks(root, skip_coverage=True)
            self.assertFalse(res["ok"])
            r2 = [v for v in res["violations"] if v["rule"] == "Rule2"]
            self.assertGreaterEqual(len(r2), 2, r2)

    def test_rule2_rejects_refinement_missing_independent_spec_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                """\
import Spec.GoModel.Foo

namespace Spec.Refinement.Foo

theorem only_gm (x : Nat) : Spec.GoModel.Foo.goOp x = x + 1 := by
  unfold Spec.GoModel.Foo.goOp
  omega

#print axioms Spec.Refinement.Foo.only_gm

end Spec.Refinement.Foo
""",
            )
            res = checker.run_checks(root, skip_coverage=True)
            self.assertFalse(res["ok"])
            r2 = [v for v in res["violations"] if v["rule"] == "Rule2"]
            self.assertTrue(any("independent Spec.*" in v["message"] for v in r2), r2)

    def test_rule2_rejects_disconnected_and_proof_body_only_references(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                """\
import Spec.Foo
import Spec.Scalar
import Spec.GoModel.Runtime
import Spec.GoModel.Foo

namespace Spec.Refinement.Foo

theorem missing_spec (x : Nat) : Spec.GoModel.Foo.goOp x = x + 1 := by
  unfold Spec.GoModel.Foo.goOp
  omega

#print axioms Spec.Refinement.Foo.missing_spec

theorem proof_body_only_spec (x : Nat) : Spec.GoModel.Foo.goOp x = x + 1 := by
  have _ := Spec.Foo.specOp x
  unfold Spec.GoModel.Foo.goOp
  omega

#print axioms Spec.Refinement.Foo.proof_body_only_spec

theorem proof_body_only_gomodel (x : Nat) : Spec.Foo.specOp x = x + 1 := by
  have _ := Spec.GoModel.Foo.goOp x
  unfold Spec.Foo.specOp
  omega

#print axioms Spec.Refinement.Foo.proof_body_only_gomodel

theorem eq_compiler_body_only (x : Nat) : x = x
  | _ => by
    have _ := Spec.GoModel.Foo.goOp x
    have _ := Spec.Foo.specOp x
    omega

#print axioms Spec.Refinement.Foo.eq_compiler_body_only

theorem fake_spec_symbol (x : Nat) : Spec.GoModel.Foo.goOp x = Spec.undeclaredFakeSymbol := by
  unfold Spec.GoModel.Foo.goOp
  omega

#print axioms Spec.Refinement.Foo.fake_spec_symbol

end Spec.Refinement.Foo
""",
            )
            res = checker.run_checks(root, skip_coverage=True)
            self.assertFalse(res["ok"])
            msgs = [v["message"] for v in res["violations"] if v["rule"] == "Rule2"]
            self.assertTrue(any("missing_spec" in m and "independent Spec.*" in m for m in msgs), msgs)
            self.assertTrue(any("proof_body_only_spec" in m and "independent Spec.*" in m for m in msgs), msgs)
            self.assertTrue(any("proof_body_only_gomodel" in m and "Spec.GoModel.*" in m for m in msgs), msgs)
            self.assertTrue(any("eq_compiler_body_only" in m and "Spec.GoModel.*" in m for m in msgs), msgs)
            self.assertTrue(any("eq_compiler_body_only" in m and "independent Spec.*" in m for m in msgs), msgs)
            self.assertTrue(any("fake_spec_symbol" in m and "independent Spec.*" in m for m in msgs), msgs)

    def test_rule2_supports_opened_namespace_symbols_precisely(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                """\
import Spec.Foo
import Spec.GoModel.Foo

namespace Spec.Refinement.Foo

open Spec.Foo

theorem opened_spec_ok (x : Nat) : Spec.GoModel.Foo.goOp x = specOp x := by
  unfold Spec.GoModel.Foo.goOp specOp
  omega

#print axioms Spec.Refinement.Foo.opened_spec_ok

end Spec.Refinement.Foo
""",
            )
            res = checker.run_checks(root, skip_coverage=True)
            self.assertTrue(res["ok"], f"Unexpected violations: {res['violations']}")

    # ------------------------------------------------------------------
    # Indented Declarations (Rules 2, 3a, 3b)
    # ------------------------------------------------------------------
    def test_indented_declarations_caught_by_rules_2_3a_3b(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                """\
import Spec.Foo
import Spec.GoModel.Foo

  namespace Spec.Refinement.Foo

    theorem indented_disconnected (x : Nat) : x = x := by
      omega

    theorem indented_trivial (x : Nat) :
        Spec.GoModel.Foo.goOp x = Spec.Foo.specOp x := by rfl

    #print axioms Spec.Refinement.Foo.indented_trivial

  end Spec.Refinement.Foo
""",
            )
            res = checker.run_checks(root, skip_coverage=True)
            self.assertFalse(res["ok"])
            viols = res["violations"]
            self.assertTrue(
                any(v["rule"] == "Rule2" and "indented_disconnected" in v["message"] for v in viols),
                viols,
            )
            self.assertTrue(
                any(
                    v["rule"] == "Rule3"
                    and "indented_disconnected" in v["message"]
                    and "#print axioms" in v["message"]
                    for v in viols
                ),
                viols,
            )
            self.assertTrue(
                any(
                    v["rule"] == "Rule3"
                    and "indented_trivial" in v["message"]
                    and "by rfl" in v["message"]
                    for v in viols
                ),
                viols,
            )

    # ------------------------------------------------------------------
    # Rule 3a: Hardened Anti-Trivial Proof Ban
    # ------------------------------------------------------------------
    def test_rule3_rejects_all_trivial_refinement_proof_forms(self) -> None:
        trivial_proofs = [
            ("trivial_rfl", ":= rfl"),
            ("trivial_eq_refl", ":= Eq.refl _"),
            ("trivial_eq_refl_explicit", ":= @Eq.refl Nat (Spec.Foo.specOp x)"),
            ("trivial_by_rfl", ":= by rfl"),
            ("trivial_by_exact_rfl", ":= by exact rfl"),
            ("trivial_by_exact_eq_refl", ":= by exact Eq.refl _"),
            ("trivial_by_trivial", ":= by trivial"),
            ("trivial_by_rfl_comment", ":= by\n  -- sneaky comment\n  rfl"),
            ("trivial_by_simp", ":= by simp"),
            ("trivial_by_simp_only_bare", ":= by simp only"),
            ("trivial_by_simp_list", ":= by simp [Spec.GoModel.Foo.goOp, Spec.Foo.specOp]"),
            ("trivial_by_simp_only", ":= by\n  /- /- nested -/ -/\n  simp only [Spec.GoModel.Foo.goOp]"),
            ("trivial_by_simp_at", ":= by simp [Spec.GoModel.Foo.goOp] at *"),
            ("trivial_by_simp_all", ":= by simp_all"),
            ("trivial_by_simp_all_list", ":= by simp_all [Spec.GoModel.Foo.goOp]"),
            ("trivial_by_simpa", ":= by simpa"),
            ("trivial_by_simpa_list", ":= by simpa [Spec.GoModel.Foo.goOp]"),
            ("trivial_by_bullet_rfl", ":= by · rfl"),
            ("trivial_by_brace_rfl", ":= by { rfl }"),
            ("trivial_by_paren_rfl", ":= by (rfl)"),
            ("trivial_by_bullet_simp", ":= by · simp [Spec.GoModel.Foo.goOp]"),
            ("trivial_by_nested_wrap", ":= by { · (exact rfl) }"),
            ("trivial_by_simp_minus_zeta", ":= by simp -zeta [Spec.GoModel.Foo.goOp]"),
            ("trivial_by_simp_plus_arith", ":= by simp +arith [Spec.GoModel.Foo.goOp]"),
            ("trivial_by_simp_config", ":= by simp (config := { zeta := false }) [Spec.GoModel.Foo.goOp]"),
            ("trivial_eq_compiler_rfl", "\n  | _ => rfl"),
            (
                "trivial_eq_compiler_multi",
                "\n  | 0 => by { rfl }\n  | _ => by simp +arith [Spec.GoModel.Foo.goOp]",
            ),
        ]
        for thm_name, proof in trivial_proofs:
            with self.subTest(thm_name=thm_name):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    create_valid_repo(root)
                    write_text(
                        root / "spec/lean4/Spec/Refinement/Foo.lean",
                        f"""\
import Spec.Foo
import Spec.GoModel.Foo

namespace Spec.Refinement.Foo

theorem {thm_name} (x : Nat) :
    let y := Spec.GoModel.Foo.goOp x
    y = Spec.Foo.specOp x {proof}

#print axioms Spec.Refinement.Foo.{thm_name}

end Spec.Refinement.Foo
""",
                    )
                    res = checker.run_checks(root, skip_coverage=True)
                    self.assertFalse(res["ok"], f"Expected failure for {thm_name}")
                    self.assertTrue(
                        any(v["rule"] == "Rule3" and thm_name in v["message"] for v in res["violations"]),
                        res["violations"],
                    )

    def test_rule3_allows_multistep_and_nontrivial_eq_compiler_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Refinement/Foo.lean",
                """\
import Spec.Foo
import Spec.GoModel.Foo

namespace Spec.Refinement.Foo

theorem multistep_ok (x : Nat) : Spec.GoModel.Foo.goOp x = Spec.Foo.specOp x := by
  unfold Spec.GoModel.Foo.goOp Spec.Foo.specOp
  simp [Nat.add_comm]

#print axioms Spec.Refinement.Foo.multistep_ok

theorem simp_at_then_omega_ok (x : Nat) (h : x = x) :
    Spec.GoModel.Foo.goOp x = Spec.Foo.specOp x := by
  simp [Spec.GoModel.Foo.goOp] at h
  omega

#print axioms Spec.Refinement.Foo.simp_at_then_omega_ok

theorem eq_compiler_nontrivial_ok (x : Nat) :
    Spec.GoModel.Foo.goOp x = Spec.Foo.specOp x
  | 0 => rfl
  | n + 1 => by
    unfold Spec.GoModel.Foo.goOp Spec.Foo.specOp
    omega

#print axioms Spec.Refinement.Foo.eq_compiler_nontrivial_ok

end Spec.Refinement.Foo
""",
            )
            res = checker.run_checks(root, skip_coverage=True)
            self.assertTrue(res["ok"], f"Unexpected violations: {res['violations']}")

    # ------------------------------------------------------------------
    # Rule 3b: Soundness Token Ban, `import Lean` Ban & #print axioms
    # ------------------------------------------------------------------
    def test_rule3_rejects_forbidden_soundness_tokens_and_import_lean(self) -> None:
        adversarial_snippets = [
            ("sorry", "theorem bad (x : Nat) : x = x := by /- /- c -/ -/ sorry\n#print axioms Spec.Foo.bad\n"),
            ("partial", "partial def loop (x : Nat) : Nat := loop x\n"),
            ("axiom", "axiom bogus : False\n"),
            ("native_decide", "theorem bad : 1 = 1 := by native_decide\n#print axioms Spec.Foo.bad\n"),
            ("unsafe", "unsafe def danger : Nat := 0\n"),
            ("extern", '@[extern "c_func"] def extFn (x : Nat) : Nat := x\n'),
            ("implemented_by", "@[implemented_by specOp] def fastOp (x : Nat) : Nat := x + 1\n"),
            ("opaque", "opaque hiddenVal : Nat := 0\n"),
            ("admit", "theorem bad : True := by admit\n#print axioms Spec.Foo.bad\n"),
            ("ofReduceBool", "def cheat := Lean.ofReduceBool\n"),
            ("reduceBool", "def cheat := Lean.reduceBool\n"),
            ("trustCompiler", "def cheat := Lean.trustCompiler\n"),
            ("addDecl", "def cheat := addDecl\n"),
            ("axiomDecl", "def cheat := axiomDecl\n"),
        ]
        for token, snippet in adversarial_snippets:
            with self.subTest(token=token):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    create_valid_repo(root)
                    write_text(
                        root / "spec/lean4/Spec/Foo.lean",
                        VALID_FOO_SPEC.replace("end Spec.Foo", snippet + "\nend Spec.Foo"),
                    )
                    res = checker.run_checks(root)
                    self.assertFalse(res["ok"], f"Expected rejection for `{token}`")
                    self.assertTrue(
                        any(v["rule"] == "Rule3" and f"`{token}`" in v["message"] for v in res["violations"]),
                        res["violations"],
                    )

        for imp_line in ("import Lean", "import Lean.Meta"):
            with self.subTest(imp_line=imp_line):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    create_valid_repo(root)
                    write_text(
                        root / "spec/lean4/Spec/Foo.lean",
                        f"{imp_line}\n{VALID_FOO_SPEC}",
                    )
                    res = checker.run_checks(root)
                    self.assertFalse(res["ok"], f"Expected rejection for `{imp_line}`")
                    self.assertTrue(
                        any(v["rule"] == "Rule3" and imp_line in v["message"] for v in res["violations"]),
                        res["violations"],
                    )

    def test_rule3_ignores_forbidden_words_in_comments_and_strings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            harmless = (
                "-- sorry partial axiom native_decide unsafe extern implemented_by opaque admit ofReduceBool reduceBool trustCompiler addDecl axiomDecl\n"
                "-- import Lean\n"
                "/- outer /- sorry opaque admit addDecl axiomDecl -/ native_decide unsafe -/\n"
                'def docMsg : String := "sorry partial axiom opaque admit ofReduceBool reduceBool trustCompiler addDecl axiomDecl"\n'
            )
            write_text(
                root / "spec/lean4/Spec/Foo.lean",
                VALID_FOO_SPEC.replace("end Spec.Foo", harmless + "\nend Spec.Foo"),
            )
            res = checker.run_checks(root)
            self.assertTrue(res["ok"], f"Unexpected violations: {res['violations']}")

    def test_rule3_rejects_missing_print_axioms(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/Spec/Foo.lean",
                """\
namespace Spec.Foo

def specOp (x : Nat) : Nat := x + 1

lemma forgot_axioms (x : Nat) : 0 < specOp x := by
  unfold specOp
  omega

end Spec.Foo
""",
            )
            res = checker.run_checks(root)
            self.assertFalse(res["ok"])
            self.assertTrue(
                any(
                    v["rule"] == "Rule3" and "Spec.Foo.forgot_axioms" in v["message"]
                    for v in res["violations"]
                ),
                res["violations"],
            )

    # ------------------------------------------------------------------
    # Rule 4: Coverage (Signature-Verified) & Lakefile Hygiene
    # ------------------------------------------------------------------
    def test_rule4_rejects_import_only_unit_without_signature_reference(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            # Import Spec.GoModel.Bar in Refinement/Bar.lean, but only reference Foo in signature
            # (and mention Bar only in a private helper and proof body).
            write_text(
                root / "spec/lean4/Spec/Refinement/Bar.lean",
                """\
import Spec.Foo
import Spec.Scalar
import Spec.GoModel.Runtime
import Spec.GoModel.Foo
import Spec.GoModel.Bar

namespace Spec.Refinement.Bar

private theorem priv_bar (x : Nat) : Spec.GoModel.Bar.goBar x = Spec.montgomeryReduce x := by
  unfold Spec.GoModel.Bar.goBar Spec.montgomeryReduce
  omega

theorem only_foo_in_sig (x : Nat) : Spec.GoModel.Foo.goOp x = Spec.Foo.specOp x := by
  have _ := Spec.GoModel.Bar.goBar x
  unfold Spec.GoModel.Foo.goOp Spec.Foo.specOp
  omega

#print axioms only_foo_in_sig

end Spec.Refinement.Bar
""",
            )
            res = checker.run_checks(root)
            self.assertFalse(res["ok"])
            self.assertEqual(res["summary"]["rule4_units_uncovered"], ["Spec.GoModel.Bar"])
            self.assertTrue(
                any(
                    v["rule"] == "Rule4"
                    and "Spec.GoModel.Bar" in v["message"]
                    and "signature" in v["message"]
                    for v in res["violations"]
                ),
                res["violations"],
            )

    def test_rule4_rejects_uncovered_go2lean_unit_and_allows_skip_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "verify/go2lean.yml",
                VALID_GO2LEAN_YML.replace(
                    "  - name: Bar",
                    "  - name: Bar\n  - name: UncoveredUnit\n  - lean_module: Spec.GoModel.ExplicitMod",
                ),
            )
            res_fail = checker.run_checks(root)
            self.assertFalse(res_fail["ok"])
            uncovered = res_fail["summary"]["rule4_units_uncovered"]
            self.assertEqual(
                uncovered,
                ["Spec.GoModel.UncoveredUnit", "Spec.GoModel.ExplicitMod"],
            )

            res_skip = checker.run_checks(root, skip_coverage=True)
            self.assertTrue(res_skip["ok"], f"Unexpected violations: {res_skip['violations']}")

    def test_rule4_lakefile_refinement_lib_gate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            create_valid_repo(root)
            write_text(
                root / "spec/lean4/lakefile.lean",
                """\
import Lake
open Lake DSL

package «spec» where

lean_lib «Spec» where
  roots := #[`Spec]
""",
            )
            res_without_flag = checker.run_checks(root, require_refinement_lib=False)
            self.assertTrue(res_without_flag["ok"], res_without_flag["violations"])

            res_with_flag = checker.run_checks(root, require_refinement_lib=True)
            self.assertFalse(res_with_flag["ok"])
            self.assertTrue(
                any(v["rule"] == "Rule4" and "lakefile.lean" in v["file"] for v in res_with_flag["violations"]),
                res_with_flag["violations"],
            )


if __name__ == "__main__":
    unittest.main()
