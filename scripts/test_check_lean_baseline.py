import json
import tempfile
import unittest
from pathlib import Path

from check_lean_baseline import fingerprints, main


class LeanBaselineTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.spec = self.root / 'spec' / 'lean4' / 'Spec'
        self.ref = self.spec / 'Refinement' / 'Packet.lean'
        self.ref.parent.mkdir(parents=True)
        self.original = self.spec / 'Protocol.lean'
        self.original.write_text('def version := 3\n')
        self.baseline = self.root / 'baseline.json'
        self.additions = self.root / 'additions.json'
        self.write_inventory(self.baseline, fingerprints(self.spec))
        self.ref.write_text('theorem added : 3 = 3 := by rfl\n')
        added = fingerprints(self.spec)
        del added['Protocol.lean']
        self.write_inventory(self.additions, added)

    def write_inventory(self, path, entries):
        path.write_text(json.dumps({'sha256': entries, 'revision': 'test'}))

    def run_gate(self):
        main(self.root, self.baseline, self.additions)

    def test_gate_accepts_exact_disjoint_union(self):
        self.run_gate()

    def test_gate_rejects_missing_or_empty_inventory(self):
        for path in (self.baseline, self.additions):
            with self.subTest(path=path.name):
                contents = path.read_text()
                self.write_inventory(path, {})
                with self.assertRaisesRegex(SystemExit, 'nonempty revision and sha256 map'):
                    self.run_gate()
                path.unlink()
                with self.assertRaisesRegex(SystemExit, path.name):
                    self.run_gate()
                path.write_text(contents)

    def test_gate_rejects_original_source_drift(self):
        self.original.write_text('def version := 4\n')
        with self.assertRaisesRegex(SystemExit, 'Protocol[.]lean'):
            self.run_gate()

    def test_gate_rejects_missing_reviewed_statement(self):
        self.ref.unlink()
        with self.assertRaisesRegex(SystemExit, 'Refinement/Packet[.]lean:added'):
            self.run_gate()

    def test_gate_rejects_changed_reviewed_statement(self):
        self.ref.write_text('theorem added : 4 = 4 := by rfl\n')
        with self.assertRaisesRegex(SystemExit, 'Refinement/Packet[.]lean:added'):
            self.run_gate()

    def test_gate_rejects_overlap_even_with_matching_fingerprint(self):
        self.write_inventory(self.additions, fingerprints(self.spec))
        with self.assertRaisesRegex(SystemExit, 'duplicate fingerprints across inventories'):
            self.run_gate()

    def test_gate_rejects_duplicate_json_key(self):
        contents = self.additions.read_text()
        key, value = next(iter(json.loads(contents)['sha256'].items()))
        entry = f'{json.dumps(key)}: {json.dumps(value)}'
        self.additions.write_text(contents.replace(entry, f'{entry}, {entry}'))
        with self.assertRaisesRegex(SystemExit, 'duplicate JSON key: Refinement/Packet[.]lean:added'):
            self.run_gate()

    def test_gate_rejects_unregistered_theorem(self):
        with self.ref.open('a') as f:
            f.write('theorem unregistered : 4 = 4 := by rfl\n')
        with self.assertRaisesRegex(SystemExit, 'Refinement/Packet[.]lean:unregistered'):
            self.run_gate()

    def test_reviewed_statement_and_literal_cannot_drift(self):
        with tempfile.TemporaryDirectory() as tmp:
            spec = Path(tmp)
            definition = spec / 'Protocol.lean'
            definition.write_text('def version := 3\n')
            ref = spec / 'Refinement' / 'Packet.lean'
            ref.parent.mkdir()
            statement = 'theorem domain : "pkt:3" = "pkt:3" := by rfl\n'
            ref.write_text(statement)
            original = fingerprints(spec)
            self.assertIn('Refinement/Packet.lean:domain', original)
            ref.write_text(statement.replace('by rfl', 'by decide'))
            self.assertEqual(fingerprints(spec), original)
            ref.write_text(statement.replace('pkt:3', 'pkt:2'))
            self.assertNotEqual(fingerprints(spec), original)
            ref.write_text(statement)
            definition.write_text('def version := 2\n')
            self.assertNotEqual(fingerprints(spec), original)
            definition.write_text('def version := 3\n')
            ref.unlink()
            self.assertNotEqual(fingerprints(spec), original)
