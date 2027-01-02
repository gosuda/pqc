import copy
import io
import json
import os
import zipfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from proof_receipt import fingerprint, main, origin_receipt, restore, seal, toolchain, verify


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

    def archive(self, attempt):
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, 'w') as z:
            z.writestr('audit-receipt-proverif.json', json.dumps(dict(self.receipt, attempt=attempt)))
        return stream.getvalue()

    def test_producer_attempt_and_job(self):
        items = [{'id': n, 'name': 'audit-receipt-proverif', 'expired': False} for n in (1, 2)]
        listings = json.dumps({'artifacts': items}).encode()
        step = {'name': 'Upload proverif proof receipt', 'conclusion': 'success'}
        for result in ('success', 'skipped', 'failure'):
            jobs = json.dumps({'jobs': [{'conclusion': result, 'steps': [step]}]}).encode()
            with patch('subprocess.check_output', side_effect=[listings, self.archive('2'), self.archive('1'), jobs]) as gh:
                if result == 'success':
                    origin_receipt('proverif', self.receipt['origin'], 'owner/project')
                    self.assertIn('/attempts/1/jobs?', gh.call_args.args[0][-1])
                else:
                    with self.assertRaisesRegex(ValueError, 'did not succeed'):
                        origin_receipt('proverif', self.receipt['origin'], 'owner/project')
        for attempts in [('1', '1'), ('2', '3')]:
            replies = [listings, *(self.archive(x) for x in attempts)]
            with patch('subprocess.check_output', side_effect=replies), self.assertRaisesRegex(ValueError, 'ambiguous'):
                origin_receipt('proverif', self.receipt['origin'], 'owner/project')

    def test_expired_origin_forces_fresh_run(self):
        env = dict(self.env, GITHUB_RUN_ID='44', GITHUB_REPOSITORY='owner/project')
        reply = b'{"artifacts":[{"name":"audit-receipt-proverif","expired":true}]}'
        with patch('subprocess.check_output', return_value=reply):
            self.assertFalse(restore(self.cache, self.inputs, True, layer='proverif', env=env))
        self.assertFalse(self.cache.exists())

    def test_invalid_restore_modes(self):
        for layer, mode in [('proverif', 'incremental'), ('lean4-refinement', 'reused'), ('ctaudit', 'reused'),
                            ('proverif', 'fresh')]:
            with self.subTest(layer=layer, execution=mode), self.assertRaises(ValueError):
                verify(dict(self.receipt, layer=layer, cache_hit='true', execution=mode), layer, self.inputs, self.env)
        verify(dict(self.receipt, layer='lean4-specs', cache_hit='true', execution='incremental'),
               'lean4-specs', self.inputs, self.env)

    def test_missing_report_is_not_a_hit(self):
        self.report.rename(self.cache / 'other.txt')
        seal(self.receipt, self.cache, self.inputs, self.env)
        self.assertFalse(restore(self.cache, self.inputs, True, layer='proverif', env=self.env))
        self.assertFalse(self.cache.exists())

    def test_key_and_restore_environment(self):
        envfile = self.cache.parent / 'step-env'
        tree, version = 'f' * 64, 'tool-v1'
        key = fingerprint('proverif', tree + ':' + version)
        with patch.dict(os.environ, GITHUB_ENV=str(envfile)), patch('sys.argv', ['proof', 'key', 'proverif']), \
                patch('proof_receipt.tree_digest', return_value=tree), patch('proof_receipt.toolchain', return_value=version):
            main()
        self.assertEqual(envfile.read_text().splitlines(),
                         ['PROOF_KEY='+key, 'PROOF_TREE='+tree, 'PROOF_TOOLCHAIN='+version])
        with patch.dict(os.environ, GITHUB_ENV=str(envfile), CACHE_HIT='false', PROOF_KEY=key), \
                patch('sys.argv', ['proof', 'restore', 'proverif']), patch('proof_receipt.cache_path', return_value=self.cache.resolve()):
            main()
        self.assertEqual(envfile.read_text().splitlines()[-1], 'PROOF_RESTORED=false')
        self.assertFalse(self.cache.exists())

    def test_wrong_tree_rejected_before_origin_lookup(self):
        with patch('sys.argv', ['proof', 'verify']), patch('proof_receipt.tree_digest', return_value='f' * 64), \
                patch.object(Path, 'read_bytes', return_value=b'{"tree_sha256":"stale"}'), self.assertRaisesRegex(ValueError, 'wrong source tree'):
            main()

    def test_prover_binary_sha256_bound_in_toolchain(self):
        with tempfile.TemporaryDirectory() as fake_home:
            home = Path(fake_home)
            pv_bin = home / '.local/pqc-proverif/proverif'
            cv_dir = home / '.local/pqc-cryptoverif'
            cv_bin = cv_dir / 'cryptoverif'
            cv_def = cv_dir / 'default.ocvl'
            cv_pq = cv_dir / 'pq.ocvl'
            pv_bin.parent.mkdir(parents=True)
            cv_dir.mkdir(parents=True)
            pv_bin.write_bytes(b'proverif-bin-v1')
            cv_bin.write_bytes(b'cryptoverif-bin-v1')
            cv_def.write_bytes(b'default-ocvl-v1')
            cv_pq.write_bytes(b'pq-ocvl-v1')
            with patch.object(Path, 'home', return_value=home), \
                    patch('subprocess.check_output', return_value='go1.27.5\n'):
                pv_tc1 = toolchain('proverif')
                cv_tc1 = toolchain('cryptoverif')
                self.assertIn(':proverif:', pv_tc1)
                self.assertIn(':cryptoverif:', cv_tc1)
                pv_bin.write_bytes(b'proverif-bin-v2')
                self.assertNotEqual(pv_tc1, toolchain('proverif'))
                cv_def.write_bytes(b'default-ocvl-v2')
                cv_tc2 = toolchain('cryptoverif')
                self.assertNotEqual(cv_tc1, cv_tc2)
                cv_pq.write_bytes(b'pq-ocvl-v2')
                self.assertNotEqual(cv_tc2, toolchain('cryptoverif'))
                cv_pq.unlink()
                with self.assertRaisesRegex(ValueError, 'missing prover binary'):
                    toolchain('cryptoverif')
                pv_bin.unlink()
                with self.assertRaisesRegex(ValueError, 'missing prover binary'):
                    toolchain('proverif')
