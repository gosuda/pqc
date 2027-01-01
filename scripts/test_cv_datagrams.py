import unittest

from cv_datagrams import (
    PROTOCOL,
    RATCHET,
    SESSION,
    _capture_datagram_trace,
    instrument,
    parse_datagram_trace,
)
from protocol_overlay import ROOT, replace_once


class DatagramRuntimeTraceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lines = _capture_datagram_trace()

    def altered(self, where: str, old: str, *replacement: str) -> list[str]:
        begin = self.lines.index('PQC33H:begin ' + where)
        end = self.lines.index('PQC33H:end', begin)
        index = self.lines.index('PQC33H:op ' + old, begin, end)
        return self.lines[:index] + ['PQC33H:op ' + op for op in replacement] + self.lines[index + 1:]

    def test_live_trace_covers_both_directions(self) -> None:
        seal = ['aad', 'seal', 'mask']
        opened = ['unmask', 'aad', 'open', 'commit']
        roles = {'O_seal0': seal, 'O_open0': opened, 'O_seal1': seal, 'O_open1': opened}
        self.assertEqual(parse_datagram_trace(self.lines), {
            0x21: {'i2r': roles, 'r2i': roles},
            0x22: {'i2r': roles, 'r2i': roles},
            0x26: {'i2r': roles, 'r2i': roles},
        })

    def test_missing_duplicate_and_reordered_operations_fail(self) -> None:
        stage = '33 i2r seal0'
        cases = [
            self.altered(stage, 'mask 0 0'),
            self.altered(stage, 'mask 0 0', 'mask 0 0', 'mask 0 0'),
        ]
        reordered = self.lines.copy()
        aad = reordered.index('PQC33H:op aad 0 9', reordered.index('PQC33H:begin ' + stage))
        reordered[aad], reordered[aad + 1] = reordered[aad + 1], reordered[aad]
        cases.append(reordered)
        for index, lines in enumerate(cases):
            with self.subTest(case=index), self.assertRaisesRegex(ValueError, 'i2r seal0'):
                parse_datagram_trace(lines)

    def test_wrong_key_domain_frame_and_epoch_fail(self) -> None:
        resp = '34 r2i ratchet_resp'
        for stage, old, new in (
            (resp, 'domain cascade.v3.r.hp.i2r', 'domain cascade.v3.r.hp.r2i'),
            (resp, 'ratchet_hash 1 1 cascade.v3.ratchet.h', 'ratchet_hash 1 0 cascade.v3.ratchet.h'),
            (resp, 'frame 0 3 5 2', 'frame 0 3 4 2'),
            (resp, 'apply_done 1 true true false false true', 'apply_done 1 true false true false true'),
            ('38 r2i open1', 'aad 1 9', 'aad 0 9'),
        ):
            with self.subTest(stage=stage, changed=new), self.assertRaises(ValueError):
                parse_datagram_trace(self.altered(stage, old, new))

    def test_rejected_attempts_must_not_mark_or_promote(self) -> None:
        for action in ('replay_mark 0', 'commit 1 0 1', 'promote 1 0 false 1 false'):
            with self.subTest(action=action), self.assertRaisesRegex(ValueError, 'bad_aad1'):
                parse_datagram_trace(self.altered('33 i2r bad_aad1', 'open 1', 'open 1', action))
        with self.assertRaisesRegex(ValueError, 'duplicate1'):
            parse_datagram_trace(self.altered('33 r2i duplicate1', 'replay_check', 'replay_check', 'open 1'))

    def test_wrong_slot_may_try_aead_but_may_not_authenticate(self) -> None:
        stage = '33 i2r delayed0'
        miss = ('unmask_ctr', 'replay_check', 'aad 1 9', 'open 1')
        self.assertEqual(parse_datagram_trace(self.altered(stage, 'unmask_ctr', *miss)),
                         parse_datagram_trace(self.lines))
        with self.assertRaisesRegex(ValueError, 'delayed0'):
            parse_datagram_trace(self.altered(stage, 'unmask_ctr', *miss, 'authenticated 1 1'))

    def test_delay_requires_retention_then_eviction(self) -> None:
        with self.assertRaisesRegex(ValueError, 'delayed0'):
            parse_datagram_trace(self.altered('38 i2r delayed0', 'commit 0 1 3', 'commit 0 1 2'))
        with self.assertRaisesRegex(ValueError, 'grace'):
            parse_datagram_trace(self.altered('38 i2r grace', 'evict 0'))

    def test_missing_or_duplicate_sections_fail(self) -> None:
        start = self.lines.index('PQC33H:begin 38 r2i expired0')
        end = self.lines.index('PQC33H:end', start) + 1
        with self.assertRaisesRegex(ValueError, 'trace sections'):
            parse_datagram_trace(self.lines[:start] + self.lines[end:])
        with self.assertRaisesRegex(ValueError, 'duplicate datagram trace section'):
            parse_datagram_trace(self.lines[:end] + self.lines[start:])


class DatagramSourceBindingTests(unittest.TestCase):
    def test_mask_anchor_must_be_unique_and_active(self) -> None:
        src = (ROOT / SESSION).read_text(encoding='utf-8')
        site = 'cipher.NewCTR(hpBlock, sample).XORKeyStream(mask[:], zero[:])'
        for replacement in ('', f'/* ignored\n{site}\n*/', f'{site}\n{site}', f'`ignored\n{site}\n`'):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, 'unique active'):
                instrument(SESSION, replace_once(src, site, replacement))

    def test_direction_and_ratchet_input_drift_fail(self) -> None:
        for path, old, new in (
            (PROTOCOL, '{domainPQSHPI2R, sk.kHPI2R[:]},', '{domainPQSHPI2R, sk.kHPR2I[:]},'),
            (PROTOCOL, '{domainPQSRatchetRoot, out.rRootNext[:]},', '{domainPQSRatchetRoot, out.cI2R[:]},'),
            (SESSION, 'chain0: sendChain, hpKey: sendHP', 'chain0: recvChain, hpKey: sendHP'),
            (RATCHET, 'chain0: &s.recv.pendingSendChain, hpKey: &s.recv.pendingSendHPKey',
             'chain0: &s.recv.pendingSendChain, hpKey: &s.send.hpKey'),
            (RATCHET, 'CTR:       rf.ctR,', 'CTR:       rf.er2,'),
        ):
            src = (ROOT / path).read_text(encoding='utf-8')
            with self.subTest(path=path, changed=new), self.assertRaisesRegex(ValueError, 'unique active'):
                instrument(path, replace_once(src, old, new))


if __name__ == '__main__':
    unittest.main()
