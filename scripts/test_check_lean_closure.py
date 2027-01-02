import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from check_lean_closure import ROOT, differences, load

SCRIPT = ROOT / 'scripts' / 'check_lean_closure.py'
MODEL = '''namespace Spec

def seed : Nat := 7
def wrapped : Nat := seed

class Adapter where
  value : Nat

instance : Adapter := ⟨5⟩

def observed [Adapter] : Nat := Adapter.value

inductive Token where
  | mark : Bool → Token

noncomputable def eliminateToken (t : Token) : Nat := Token.rec (motive := fun _ => Nat) (fun _ => 0) t

structure Config where
  field : Bool

def projected (c : Config) : Bool := c.field

theorem helper : True := True.intro

def truthIdentity (_ : True) : Nat := 0

end Spec
'''
REFINEMENT = '''import Spec.Model

namespace Spec.Refinement

inductive Generated where
  | build : Nat → Generated

inductive Mode where
  | alpha | beta | gamma
  deriving DecidableEq

#check instDecidableEqMode.proof_1

structure PropLaws : Prop where
  verified : True

#check PropLaws.verified

def equationProbe : Bool → Nat
  | false => 0
  | true => 1

#check equationProbe.eq_1
#check Generated.build.injEq

theorem definitionOnly (x : Nat) : x = x ∧ wrapped = wrapped := ⟨rfl, rfl⟩
theorem instanceOnly : observed = observed := rfl
theorem inductiveOnly (x : Token) : x = x := rfl
theorem recursorOnly (x : Token) : eliminateToken x = eliminateToken x := rfl
theorem projectionOnly (x : Config) : projected x = projected x := rfl
theorem viaTheorem : truthIdentity helper = truthIdentity helper := rfl
theorem proofOnly : True := helper
theorem polymorphic.{u} (α : Type u) (x : α) : x = x := rfl
private theorem hidden : True := True.intro

end Spec.Refinement
'''


class LeanClosureTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def cli(self, *args, success=True):
        command = [sys.executable, '-B', str(SCRIPT), *map(str, args)]
        run = subprocess.run(command, cwd=self.root, text=True, capture_output=True, timeout=30)
        self.assertEqual(run.returncode, 0 if success else 1, run.stdout + run.stderr)
        return run.stderr

    def test_kernel_closure_and_proof_assumptions(self):
        lean_root = self.root / 'spec' / 'lean4'
        refinement = lean_root / 'Spec' / 'Refinement' / 'Probe.lean'
        refinement.parent.mkdir(parents=True)
        model = lean_root / 'Spec' / 'Model.lean'
        (lean_root / 'lakefile.lean').write_text(
            'import Lake\nopen Lake DSL\npackage probe\nlean_lib Spec\n', encoding='utf-8')
        (lean_root / 'lean-toolchain').write_bytes((ROOT / 'spec' / 'lean4' / 'lean-toolchain').read_bytes())
        refinement.write_text(REFINEMENT, encoding='utf-8')
        model.write_text(MODEL, encoding='utf-8')
        baseline = self.root / 'baseline.json'
        candidate = self.root / 'candidate.json'
        self.cli('--root', self.root, '--out', baseline)
        original = load(baseline)
        self.assertNotIn(str(self.root), baseline.read_text(encoding='utf-8'))
        self.assertEqual(set(original['theorems']), {
            'Spec.Refinement.' + name for name in
            ('definitionOnly', 'instanceOnly', 'inductiveOnly', 'recursorOnly', 'projectionOnly',
             'viaTheorem', 'proofOnly', 'polymorphic')
        })

        # Change proofs (including a theorem referenced in a protected type),
        # rename binders and universe parameters, and add irrelevant metadata.
        normalized = REFINEMENT.replace('polymorphic.{u} (α : Type u) (x : α) : x = x := rfl',
                                         'polymorphic.{v} (β : Type v) (y : β) : y = y := by exact Eq.refl y')
        refinement.write_text('/- move source locations -/\n' + normalized, encoding='utf-8')
        model.write_text(MODEL.replace('True := True.intro', 'True := by exact ⟨⟩'), encoding='utf-8')
        self.cli('--root', self.root, '--reference', baseline, '--out', candidate)
        self.assertEqual(candidate.read_bytes(), baseline.read_bytes())

        # Change only definitions in a different module; all refinement statements stay fixed.
        model.write_text(MODEL.replace(':= 7', ':= 9').replace('⟨5⟩', '⟨6⟩').replace('Bool → Token', 'Nat → Token')
                         .replace('  field : Bool', '  field : Bool\n  extra : Nat'), encoding='utf-8')
        message = self.cli('--root', self.root, '--reference', baseline, '--out', candidate, success=False)
        changed = differences(original, load(candidate))
        self.assertEqual({line.split(':')[0] for line in changed}, {
            'Spec.Refinement.definitionOnly', 'Spec.Refinement.instanceOnly', 'Spec.Refinement.inductiveOnly',
            'Spec.Refinement.recursorOnly', 'Spec.Refinement.projectionOnly',
        })
        self.assertIn('changed closure', message)

        # A new permitted assumption is still an independently reviewed change.
        model.write_text(MODEL.replace('True := True.intro', 'True := Classical.choice ⟨True.intro⟩'),
                         encoding='utf-8')
        self.cli('--root', self.root, '--reference', baseline, '--out', candidate, success=False)
        changed = differences(original, load(candidate))
        self.assertEqual(changed, [
            "Spec.Refinement.proofOnly: changed axioms [] -> ['Classical.choice']",
            "Spec.Refinement.viaTheorem: changed axioms [] -> ['Classical.choice']",
        ])

        # Replacing only a dependency's proof must not let a new axiom through.
        model.write_text(MODEL.replace('theorem helper : True := True.intro',
                                       'axiom fabricated : True\ntheorem helper : True := fabricated'),
                         encoding='utf-8')
        self.assertIn('disallowed axiom Spec.fabricated', self.cli('--root', self.root, '--out', candidate,
                                                                  success=False))

        # The proof reduces to True.intro; the disallowed axiom is in the statement.
        model.write_text(MODEL + '\naxiom forbiddenIndex : Nat\ndef indexed (_ : Nat) : Prop := True\n',
                         encoding='utf-8')
        refinement.write_text(REFINEMENT + '\ntheorem axiomInType : indexed forbiddenIndex := True.intro\n',
                              encoding='utf-8')
        message = self.cli('--root', self.root, '--out', candidate, success=False)
        self.assertIn('axiomInType', message)
        self.assertIn('disallowed axiom forbiddenIndex', message)

        # An identifier passed through macro expansion is exported, not a generated equation.
        model.write_text(MODEL, encoding='utf-8')
        refinement.write_text(REFINEMENT + '''
macro "publish_probe" n:ident : command => `(theorem $n : True := True.intro)
publish_probe Outside.eq_1
''', encoding='utf-8')
        message = self.cli('--root', self.root, '--out', candidate, success=False)
        self.assertIn('kernel public theorem missing from source inventory: Outside.eq_1', message)

        # Even with a genuine deriving parent, an unrelated macro theorem
        # cannot be omitted just because its name resembles a lifted proof.
        refinement.write_text(REFINEMENT + '''
namespace Spec.Refinement
macro "publish_probe" n:ident : command => `(theorem $n : True := True.intro)
publish_probe instDecidableEqMode.proof_999
end Spec.Refinement
''', encoding='utf-8')
        message = self.cli('--root', self.root, '--out', candidate, success=False)
        self.assertIn('kernel public theorem missing from source inventory: '
                      'Spec.Refinement.instDecidableEqMode.proof_999', message)

    def test_saved_inventories_compare_without_lean(self):
        baseline = self.root / 'baseline.json'
        candidate = self.root / 'candidate.json'
        entry = {'sha256': '0' * 64, 'axioms': []}
        inventory = {'format': 1, 'toolchain': {'pin': 'leanprover/lean4:test', 'version': 'test', 'commit': 'test'},
                     'theorems': {'Spec.Refinement.old': entry}}
        baseline.write_text(json.dumps(inventory), encoding='utf-8')
        self.cli('--reference', baseline, '--current', baseline)
        inventory['theorems'] = {'Spec.Refinement.new': entry}
        candidate.write_text(json.dumps(inventory), encoding='utf-8')
        message = self.cli('--reference', baseline, '--current', candidate, success=False)
        self.assertIn('missing theorem: Spec.Refinement.old', message)
        self.assertIn('added theorem: Spec.Refinement.new', message)
        entry['axioms'] = ['sorryAx']
        candidate.write_text(json.dumps(inventory), encoding='utf-8')
        self.assertIn('disallowed axioms: sorryAx', self.cli('--reference', baseline, '--current', candidate,
                                                             success=False))


if __name__ == '__main__':
    unittest.main()
