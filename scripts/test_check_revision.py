import unittest

from check_revision import BASE, compare, fingerprint


class ReviewTests(unittest.TestCase):
    def setUp(self):
        self.old = {'statement:public': '1' * 64, 'closure:public': '2' * 64}
        self.new = dict(self.old, **{'closure:public': '3' * 64})
        self.record = dict(base=BASE, before_sha256=fingerprint(self.old), after_sha256=fingerprint(self.new),
                           changes={'closure:public': {'before': '2' * 64, 'after': '3' * 64}},
                           decision='APPROVED', authority='review-board', evidence='review-17',
                           reason='definition changed, statement preserved')

    def test_exact_approval(self):
        self.assertEqual(compare(self.old, self.new, self.record), 1)

    def test_unapproved_body_only_change(self):
        changed = dict(self.new, **{'closure:public': '4' * 64})
        with self.assertRaises(ValueError):
            compare(self.old, changed, self.record)

    def test_rejects_omitted_evidence(self):
        for field in self.record:
            data = self.record.copy()
            del data[field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                compare(self.old, self.new, data)

    def test_removal_cannot_be_approved_as_a_change(self):
        new = {'statement:public': '1' * 64}
        record = dict(self.record, changes={'closure:public': {'before': '2' * 64, 'after': None}},
                      after_sha256=fingerprint(new))
        with self.assertRaisesRegex(ValueError, 'removed'):
            compare(self.old, new, record)
