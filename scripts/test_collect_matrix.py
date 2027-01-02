import json
import tempfile
import unittest
from pathlib import Path

from check_revision import fingerprint
from collect_matrix import (
    BASIC, BOX, CASCADE, CONFIGS, byte_exchange, check_catalog, check_peers,
    checked_events, checked_paths, execution_witnesses, native_config,
)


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

    def test_byte_exchange_requires_execution_in_both_builds(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            digest = 'f' * 64
            for arch, mode in [('amd64', 'native'), ('arm64', 'native'), ('386', 'native-compatibility'),
                               ('s390x', 'emulated (qemu-s390x version 8 (user mode))')]:
                directory = root / f'bytes-{arch}'
                directory.mkdir()
                (directory / 'corpus.sha256').write_text(digest)
                rows = [f'target=linux/{arch} build={flavor} execution={mode} compiler=go1.27.5 corpus_sha256={digest}'
                        for flavor in ('default', 'purego')]
                (directory / 'exchange.txt').write_text('\n'.join([*rows, digest]))
            self.assertEqual(byte_exchange(root)['s390x'], digest)
            path = root / 'bytes-s390x/exchange.txt'
            original = path.read_text()
            for before, after in [('emulated', 'native'), ('purego', 'default'), (digest, 'e' * 64)]:
                path.write_text(original.replace(before, after, 1))
                with self.subTest(field=before), self.assertRaises(ValueError):
                    byte_exchange(root)

    def test_native_witnesses_do_not_transfer_across_suites(self):
        rows = [dict(case(sid), pattern='IK', transport='datagram', observed=[{'event': 'confirm'}])
                for sid in ('0x21', '0x22')]
        groups = {'cascade': {'confirm_resume': ['IK/datagram/basic/confirm']}}
        self.assertEqual(set(execution_witnesses(rows, 'cascade', groups)), {'0x21', '0x22'})
        rows[1]['observed'] = [{'event': 'start'}]
        with self.assertRaisesRegex(ValueError, '0x22: incomplete'):
            execution_witnesses(rows, 'cascade', groups)
        rows[1]['passed'] = False
        with self.assertRaisesRegex(ValueError, 'failed operation'):
            execution_witnesses(rows, 'cascade', groups)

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

    def test_single_go127_native_config_and_peers(self):
        self.assertEqual(CONFIGS, (('amd64', '1.27'), ('arm64', '1.27')))
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            sha = 'a' * 40
            digest_hex = 'b' * 64
            bins = '\n'.join(f'{digest_hex}  {n}-{m}' for n in ('boxmatrix', 'peermatrix') for m in ('native', 'purego'))
            (directory / 'binaries.sha256').write_text(bins + '\n')
            valid = {'os': 'linux', 'arch': 'amd64', 'go': 'go1.27.5', 'sha': sha}
            (directory / 'native.json').write_text(json.dumps(valid))
            parsed = native_config(directory, 'amd64', '1.27', sha)
            self.assertEqual(parsed['go'], 'go1.27.5')
            check_peers({'peers': [
                {'go': 'go1.27.5', 'os': 'linux', 'arch': 'amd64', 'purego': False, 'fips': False},
                {'go': 'go1.27.5', 'os': 'linux', 'arch': 'amd64', 'purego': True, 'fips': False},
            ]}, 'native-purego', parsed)
            with self.assertRaisesRegex(ValueError, 'peer configuration'):
                check_peers({'peers': [
                    {'go': 'go1.27.5', 'os': 'linux', 'arch': 'amd64', 'purego': False, 'fips': False},
                    {'go': 'go1.26.12', 'os': 'linux', 'arch': 'amd64', 'purego': True, 'fips': False},
                ]}, 'native-purego', parsed)
            for bad in (dict(valid, go='go1.26.12'), dict(valid, alternate='go1.26.12')):
                (directory / 'native.json').write_text(json.dumps(bad))
                with self.assertRaisesRegex(ValueError, 'toolchain'):
                    native_config(directory, 'amd64', '1.27', sha)
