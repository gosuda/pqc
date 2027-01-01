import copy
import tempfile
import unittest
from pathlib import Path

from proof_receipt import fingerprint, restore, seal, verify


class ProofReceiptTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name) / 'proofs'
        self.cache.mkdir()
        self.report = self.cache / 'report.txt'
        self.report.write_text('run output\n')
        self.env = {'GITHUB_SHA': '3' * 40, 'GITHUB_RUN_ID': '36', 'GITHUB_RUN_ATTEMPT': '1'}
        self.inputs = fingerprint('proverif', 'inputs:version1')
        self.receipt = dict(layer='proverif', status='LIVE_PROVED', tool='proverif-2.05',
                            execution='fresh', cache_hit='false', commit_sha=self.env['GITHUB_SHA'])
        seal(self.receipt, self.cache, self.inputs, self.env)

    def test_exact_cache_preserves_origin(self):
        self.assertTrue(restore(self.cache, self.inputs, True))
        current = dict(self.env, GITHUB_RUN_ID='42', GITHUB_SHA='1' * 40)
        data = dict(self.receipt, execution='reused', cache_hit='true', commit_sha=current['GITHUB_SHA'])
        seal(data, self.cache, self.inputs, current)
        self.assertEqual(data['origin'], self.receipt['origin'])
        self.assertEqual(data['run_id'], '42')
        self.assertEqual(data['origin']['run_id'], '36')

    def test_rejects_modified_report(self):
        self.report.write_text('altered')
        self.assertFalse(restore(self.cache, self.inputs, True))
        self.assertFalse(self.cache.exists())

    def test_rejects_missing_provenance(self):
        (self.cache / 'proof-origin.json').unlink()
        self.assertFalse(restore(self.cache, self.inputs, True))

    def test_changed_toolchain(self):
        self.assertFalse(restore(self.cache, fingerprint('proverif', 'inputs:version2'), True))

    def test_rejects_stale_proof(self):
        for key in ('sha', 'inputs', 'target', 'tool', 'run_id', 'attempt', 'output_sha256'):
            with self.subTest(key=key):
                data = copy.deepcopy(self.receipt)
                data['origin'][key] = '99'
                with self.assertRaises(ValueError):
                    verify(data, 'proverif', self.inputs, self.env)
        with self.assertRaises(ValueError):
            verify(self.receipt, 'proverif', self.inputs, dict(self.env, GITHUB_RUN_ATTEMPT='2'))
