import copy
import tempfile
import unittest
from pathlib import Path

from check_memory_sites import inventory, verify, digest


class MemoryReviewTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / 'read').mkdir()
        self.path = self.root / 'read/read.go'
        self.path.write_text('package read\nfunc first(p []byte) byte { return p[0] }\n')
        self.report = {'stats': {'modules': 1}, 'sources': {'read/read.go': digest(self.path)},
                       'sites': ['read\tread.first\tread/read.go:2\toob-index\tindex bound']}
        facts = inventory(self.report, self.root)['read/read.go']
        self.review = {'files': {'read/read.go': {'contract': 'header', 'fingerprint': facts}},
                       'contracts': {'header': {'assumption': 'nonempty input', 'evidence': ['read/read.go']}}}

    def test_source_contract(self):
        rows = verify(self.report, self.review, self.root)
        self.assertEqual(rows[0]['contract'], 'header')
        self.path.write_text('package read\nfunc first(p []byte) byte { return p[1] }\n')
        with self.assertRaisesRegex(ValueError, 'source differs'):
            verify(self.report, self.review, self.root)

    def test_equal_count_cannot_hide_replacement(self):
        for kind in ('oob-index', 'nil-field'):
            self.report['sites'] = [f'read\tread.other\tread/read.go:2\t{kind}\tindex bound']
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'obligations changed'):
                verify(self.report, self.review, self.root)

    def test_forbidden_or_missing_site(self):
        for location, kind in (('read/read.go:2', 'panic'), ('<unknown>:0', 'oob-index')):
            self.report['sites'] = [f'read\tread.first\t{location}\t{kind}\tindex bound']
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'unclassified'):
                inventory(self.report, self.root)

    def test_contract_scope_and_duplicates(self):
        for field, bad in [('assumption', ''), ('evidence', []), ('evidence', ['missing.go'])]:
            policy = copy.deepcopy(self.review)
            policy['contracts']['header'][field] = bad
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify(self.report, policy, self.root)
        self.review['contracts']['unused'] = self.review['contracts']['header']
        with self.assertRaisesRegex(ValueError, 'stale'):
            verify(self.report, self.review, self.root)
        del self.review['contracts']['unused']
        with self.assertRaisesRegex(ValueError, 'obligations changed'):
            verify(dict(self.report, sites=self.report['sites'] * 2), self.review, self.root)
        with self.assertRaisesRegex(ValueError, 'scope changed'):
            verify(self.report, dict(self.review, files={}), self.root)
        self.report['sites'][0] = self.report['sites'][0].replace('read\t', 'other\t')
        with self.assertRaisesRegex(ValueError, 'unclassified'):
            verify(self.report, self.review, self.root)
