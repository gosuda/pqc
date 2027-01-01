import json
import tempfile
import unittest
from pathlib import Path

from check_lean_baseline import fingerprints, main


class LeanBaselineTests(unittest.TestCase):
    def test_gate_rejects_missing_or_empty_inventory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            baseline = root / 'baseline.json'
            for expected in ({}, {'Missing.lean': '0' * 64}):
                baseline.write_text(json.dumps({'sha256': expected, 'revision': 'test'}))
                with self.assertRaisesRegex(SystemExit, 'Lean baseline mismatch'):
                    main(root, baseline)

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
