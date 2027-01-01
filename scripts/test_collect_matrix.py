import unittest

from check_revision import fingerprint
from collect_matrix import BASIC, BOX, CASCADE, check_catalog, checked_events, checked_paths


def case(suite, scenario='basic'):
    return {'id': suite, 'scenario': scenario, 'expected': {'delivered': 0}, 'observed': {'delivered': 0}, 'passed': True}


class MatrixTests(unittest.TestCase):
    def test_incomplete_and_duplicate_sessions(self):
        rows = [dict(case(suite), pattern=p, transport=t) for suite, p, t in sorted(BASIC)]
        extra = [case(s, 'reject') for s in CASCADE]
        checked_events({'cases': rows + extra}, 'cascade')
        for bad in (rows + rows[:1] + extra, rows[1:] + extra, rows[:-1] + rows[:1] + extra, rows):
            with self.assertRaises(ValueError):
                checked_events({'cases': bad}, 'cascade')

    def test_post_failure_plaintext_is_not_success(self):
        rows = [case(s, 'bad-tag') for s in BOX]
        checked_events({'cases': rows}, 'box')
        rows[0]['observed']['delivered'] = 1
        with self.assertRaisesRegex(ValueError, 'failed or incomplete'):
            checked_events({'cases': rows}, 'box')

    def test_variant_identity_and_public_events(self):
        events = [{'event': 'failed-auth', 'delivered': 0}, {'event': 'retry', 'delivered': 1}]
        catalog = {'0x21': {'cases': 1, 'events': 2, 'sha256': fingerprint([['retry', events]])}}
        row = {'id': '0x21', 'scenario': 'retry', 'expected': events}
        check_catalog([row], ('scenario',), catalog)
        for cases in ([], [row, row], [dict(row, scenario='unused')], [dict(row, expected=[])],
                      [dict(row, expected=events[:1])], [dict(row, expected=events[::-1])]):
            with self.subTest(rows=cases), self.assertRaises(ValueError):
                check_catalog(cases, ('scenario',), catalog)

    def test_backend_evidence(self):
        op = dict(backend='Local', operation='Open', assumptions=['AEAD'], functional='core',
                  memory='bounds', constant_time='ctaudit', execution='archive')
        rows = [{'id': s, 'operations': [dict(op)]} for s in BOX | CASCADE]
        checked_paths({'rows': rows})
        rows[0]['operations'][0]['backend'] = 'unknown'
        with self.assertRaisesRegex(ValueError, 'unknown backend'):
            checked_paths({'rows': rows})
        rows[0]['operations'] = []
        with self.assertRaisesRegex(ValueError, 'unclassified'):
            checked_paths({'rows': rows})
