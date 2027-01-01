import unittest

from check_revision import BASE, compare, fingerprint, require_pin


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

    def test_no_authority_cannot_approve(self):
        env = dict(GITHUB_REPOSITORY='example/project', REVIEW_REPO='example/checks', REVIEW_SHA='2' * 40)
        self.assertEqual(require_pin(env), 'example/checks@' + '2' * 40)
        for field, bad in [('REVIEW_REPO', x) for x in ('', 'example/project', 'EXAMPLE/Project', 'other', 'a/b/c')] + [
                ('REVIEW_SHA', ''), ('REVIEW_SHA', 'f' * 39), ('REVIEW_SHA', 'z' * 40), ('GITHUB_REPOSITORY', '')]:
            with self.subTest(field=field, value=bad), self.assertRaises(ValueError):
                require_pin(dict(env, **{field: bad}))

    def test_decision_and_fingerprints(self):
        for field, bad in {'decision': 'PENDING', 'base': 'a' * 40, 'before_sha256': 'b' * 64,
                           'after_sha256': 'c' * 64, 'authority': True, 'evidence': [], 'reason': ' '}.items():
            with self.subTest(field=field), self.assertRaises(ValueError):
                compare(self.old, self.new, dict(self.record, **{field: bad}))
