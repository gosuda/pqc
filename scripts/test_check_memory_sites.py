import tempfile
import unittest
from pathlib import Path

from check_memory_sites import inventory, verify, digest


class MemoryReviewTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root / 'read.go'
        self.path.write_text('package read\nfunc first(p []byte) byte { return p[0] }\n')
        self.report = {'stats': {'modules': 1}, 'sources': {'read.go': digest(self.path)},
                       'sites': ['read\tread.first\tread.go:2\toob-index\tindex bound']}
        facts = inventory(self.report, self.root)['read.go']
        self.review = {'files': {'read.go': {'contract': 'header', 'fingerprint': facts}},
                       'contracts': {'header': {'assumption': 'nonempty input', 'evidence': ['read.go']}}}

    def test_source_contract(self):
        rows = verify(self.report, self.review, self.root)
        self.assertEqual(rows[0]['contract'], 'header')
        self.path.write_text('package read\nfunc first(p []byte) byte { return p[1] }\n')
        with self.assertRaisesRegex(ValueError, 'source differs'):
            verify(self.report, self.review, self.root)

    def test_equal_count_cannot_hide_replacement(self):
        for kind in ('oob-index', 'nil-field'):
            self.report['sites'] = [f'read\tread.other\tread.go:2\t{kind}\tindex bound']
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'obligations changed'):
                verify(self.report, self.review, self.root)

    def test_forbidden_or_missing_site(self):
        for location, kind in (('read.go:2', 'panic'), ('<unknown>:0', 'oob-index')):
            self.report['sites'] = [f'read\tread.first\t{location}\t{kind}\tindex bound']
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'unclassified'):
                inventory(self.report, self.root)
