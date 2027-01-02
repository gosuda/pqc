"""Regression tests for the bounded trace and manifest gates."""

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

from check_protocol_traces import (
    DELEGATE,
    DIRECT,
    IK,
    MODELS,
    SEALBOX_STREAM,
    check_go,
    compare,
    ik_flight,
    read_traces,
    sealbox_stream_role,
    stream_role,
)
from protocol_overlay import ROOT, instrument
from protocol_roles import check_roles

sys.path.insert(0, str(MODELS.parent))
from check_manifest import check


def role_trace(model, role, text):
    if model == IK:
        first = role == 'Initiator'
        expected = ik_flight(0, first) + ik_flight(1, not first)
    elif model == SEALBOX_STREAM:
        expected = sealbox_stream_role(role == 'SenderPSK')
    else:
        expected = stream_role(model == DELEGATE, role == 'Sender')
    compare(role, check_roles(text, model)[role], expected)


class RoleTests(unittest.TestCase):
    def test_incompatible_model_changes(self):
        cases = [
            (IK, 'Initiator', 'mix_k(ck_es, ss_sr1)', 'mix_k(ck_es, ss_sr2)'),
            (IK, 'Initiator', 'LBL_IK_F1B2, h1b,', 'LBL_IK_F1B2, h1a,'),
            (IK, 'Initiator', 'h1a, (ek1_pub, ek2_pub, ct_sr1)', 'h1a, (ek2_pub, ek1_pub, ct_sr1)'),
            (IK, 'Initiator', 'LBL_IK_F1I, (ipk0', 'LBL_IK_F1O, (ipk0'),
            (IK, 'Initiator', 'if got_confirm_r = want_confirm_r then', ''),
            (IK, 'Responder', 'LBL_IK_F1S1) in', 'LBL_IK_F1I) in'),
            (IK, 'Initiator', '(yr, er_pub, ct_ei1, ct_ei2)', '(yr, er_pub, ct_ei2, ct_ei1)'),
            (IK, 'Initiator', 'h2a, mode_bytes(mode)', 'h2a, mode_bytes(MODE_NOPSK)'),
            (IK, 'Initiator', 'h_mode, (ct_si1, ct_si2)', 'h_mode, (ct_si2, ct_si1)'),
            (IK, 'Initiator', 'h2s, f2_outer)', 'h2s, f2_inner)'),
            (IK, 'Initiator', 'LBL_IK_F2PRE, ck_sym', 'LBL_IK_F2POST, ck_sym'),
            (IK, 'Initiator', 'DOM_cascade_2ev3_2eh, LBL_IK_F1A', 'DOM_other, LBL_IK_F1A'),
            (DIRECT, 'Sender', 'CHUNK1, FT_FINAL', 'CHUNK0, FT_FINAL'),
            (DIRECT, 'Recipient', 'if ptRekey = EMPTY_PAYLOAD then', ''),
            (DIRECT, 'Recipient', 'if tail = EMPTY_TAIL then', '(* if tail = EMPTY_TAIL then *)'),
            (DELEGATE, 'Recipient', 'digestData, ephVK)', 'digestData, senderVK)'),
            (DELEGATE, 'Sender', 'noncePrefix0, EPOCH0, SEQ2', 'noncePrefix0, EPOCH0, SEQ1'),
            (DELEGATE, 'Sender', 'EPOCH1, SEQ0, FT_FINAL', 'EPOCH0, SEQ0, FT_FINAL'),
            (SEALBOX_STREAM, 'SenderPSK', 'h4(DOM_gosuda_2eorg_2fpqc_2fcascade_2fck0_2dpsk_2fv3, SUITE_ID', 'h4(DOM_other, SUITE_ID'),
            (SEALBOX_STREAM, 'SenderPSK', 'EPOCH0, SEQ1)', 'EPOCH0, SEQ0)'),
            (SEALBOX_STREAM, 'RecipientPSK', 'if tail = EMPTY_TAIL then\n  if lengthFinal = payloadLength(ptFinal) then', '(* if tail = EMPTY_TAIL then *)\n  if lengthFinal = payloadLength(ptFinal) then'),
        ]
        for model, role, old, new in cases:
            with self.subTest(model=model, edit=old):
                text = (MODELS / (model + '.pv')).read_text()
                role_trace(model, role, text)
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    role_trace(model, role, text.replace(old, new, 1))

    def test_missing_duplicate_or_reordered_operation(self):
        path = MODELS / (DIRECT + '.pv')
        lines = path.read_text().splitlines()
        i = next(i for i, line in enumerate(lines) if 'let chainData =' in line)
        j = next(i for i, line in enumerate(lines) if 'let keyMaterial1 =' in line)
        for count in (0, 2):
            with self.assertRaises(ValueError):
                role_trace(DIRECT, 'Sender', '\n'.join(lines[:i] + [lines[i]] * count + lines[i+1:]))
        lines[i], lines[j] = lines[j], lines[i]
        with self.assertRaises(ValueError):
            role_trace(DIRECT, 'Sender', '\n'.join(lines))

    def test_overlay_refuses_changed_trace_sites(self):
        path = 'cascade/handshake_ik.go'
        src = (ROOT / path).read_text()
        instrument(path, src)
        with self.assertRaises(ValueError):
            instrument(path, src.replace('mixKey(ssSR2)', 'mixKey(ssSR1)'))

    def test_go_execution_drift(self):
        first = ik_flight(0, True)
        swapped = first.copy()
        swapped[0], swapped[1] = swapped[1], swapped[0]
        for traces, cause in [([], 'expected 1 runs'), ([first, first], 'expected 1 runs'),
                              ([swapped], 'operation 1 mismatch'), ([first[:-1]], '.*mismatch')]:
            with self.subTest(cause=cause), self.assertRaisesRegex(ValueError, '36 ik 0 send: ' + cause):
                check_go({'36 ik 0 send': traces})

    def test_malformed_trace(self):
        start = 'PQC32:begin 36 ik 0 send'
        for lines in ([start, 'PQC32:op mix es'], [start, start], ['PQC32:end']):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                read_traces(lines)


class ManifestTests(unittest.TestCase):
    def test_invalid_inventory(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / 'models'
            shutil.copytree(MODELS, directory)
            check(directory)
            path = directory / 'manifest.txt'
            original = path.read_text()
            entry = IK + '.pv 4'
            for changed in [original.replace(entry, DIRECT + '.pv 4'), original.replace(entry, ''),
                            original.replace(entry, IK + '.pv 5').replace(DIRECT + '.pv 4', DIRECT + '.pv 3')]:
                path.write_text(changed)
                with self.assertRaises(ValueError):
                    check(directory)
            path.write_text(original)
            model = directory / (DELEGATE + '.pv')
            text = model.read_text()
            for changed in [text + '\nphase 1;', text.replace('DelegateAccepted', 'Sent'),
                            text + '\nevent DataAccepted(bitstring).']:
                model.write_text(changed)
                with self.assertRaises(ValueError):
                    check(directory)
            model.write_text(text)
            resolver = directory / 'cascade_v3_ik_psk_resolver.pv'
            rtext = resolver.read_text()
            for changed in [
                rtext.replace('FallbackSessionHijack', 'FallbackSessionAccepted'),
                rtext.replace('query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;\n  event(FallbackSessionHijack(ipk0, ipk1, rpk0, rpk1, k1, k2)).', ''),
            ]:
                resolver.write_text(changed)
                with self.assertRaises(ValueError):
                    check(directory)
