"""Regression tests for the generated CryptoVerif header correspondence."""

from pathlib import Path
import unittest

from cv_header import header_roles


_MODEL = (Path(__file__).resolve().parents[1] / 'verify' / 'cryptoverif' / 'generated'
          / 'cascade_v3_header_mask.ocv')


class HeaderRolesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.model = _MODEL.read_text(encoding='utf-8')

    def rejects(self, old: str, new: str, section: str) -> None:
        self.assertIn(old, self.model)
        with self.assertRaisesRegex(ValueError, section):
            header_roles(self.model.replace(old, new, 1))

    def test_common_steps_ignore_whitespace_and_nested_comments(self) -> None:
        model = self.model.replace('aad_frame(EP0, hdr_plain, uaad)',
                                   'aad_frame (EP0, (* outer (* nested *) *)\n hdr_plain, uaad)')
        self.assertEqual(header_roles(model), {
            'O_seal0': ['aad', 'seal', 'mask'],
            'O_open0': ['unmask', 'aad', 'open', 'commit'],
            'O_seal1': ['aad', 'seal', 'mask'],
            'O_open1': ['unmask', 'aad', 'open', 'commit'],
        })

    def test_oracle_set_and_leak_scope(self) -> None:
        for old, new, section in (
            ('O_seal0(', 'O_seal1(', 'O_seal0'),
            ('O_open1(', 'O_open_extra(', 'O_open1'),
            ('(O_leak_ep0() :=', '(O_leak_new() :=', 'O_leak_ep0'),
            ('return(r_root0))', 'return(k_hp0))', 'O_leak_ep0'),
            ('return(r_root0))', 'return(r_root0)) | (O_leak_ep0() := return(r_root0))', 'O_seal1'),
        ):
            with self.subTest(old=old, new=new):
                self.rejects(old, new, section)

    def test_split_and_ratchet_bind_separate_keys(self) -> None:
        for old, new in (
            ('mk_ep0(k_seg0, k_hp0, r_root0)', 'mk_ep0(k_hp0, k_seg0, r_root0)'),
            ('hkdf_ep0(ck_init, LBL_SPLIT0)', 'hkdf_ep0(ck_init, LBL_RATCHET1)'),
            ('r_pair(ss_r, ct_r)', 'r_pair(ct_r, ss_r)'),
            ('r_encap_r(ek_r, r_es)', 'r_encap_r(ek_r, r_seed)'),
            ('hkdf_ep1(ss_r, r_root0, LBL_RATCHET1)', 'hkdf_ep1(ss_r, ck_init, LBL_RATCHET1)'),
            ('hkdf_ep1(ss_r, r_root0, LBL_RATCHET1)', 'hkdf_ep1(r_root0, ss_r, LBL_RATCHET1)'),
            ('mk_ep1(k_seg1, k_hp1)', 'mk_ep1(k_seg1, k_hp0)'),
            ('let ek_r = r_pkgen(r_seed) in', '(* let ek_r = r_pkgen(r_seed) in *)'),
        ):
            with self.subTest(old=old, new=new):
                self.rejects(old, new, 'Ostart')

    def test_mask_and_aead_primitives_and_sample_declarations(self) -> None:
        for old, new in (
            ('random_split_2(split2_t, aead_key, hp_key', 'random_split_2(split2_t, aead_key, aead_key'),
            ('PRP_cipher(hp_key', 'PRP_cipher(aead_key'),
            ('AEAD_INDdollar_CPA_nonce(aead_key', 'AEAD_INDdollar_CPA_nonce(hp_key'),
            ('letfun sample16(c: block_t) = c.', 'letfun sample16(c: block_t) = zero_blk.'),
            ('table recv_seen1(nonce).', 'table recv_seen0(nonce).'),
        ):
            with self.subTest(old=old, new=new):
                self.rejects(old, new, 'declarations')

    def test_seal_bindings_for_each_epoch(self) -> None:
        for epoch, s, message in ((0, '', 'm'), (1, '1', 'm1_sel')):
            other = 1 - epoch
            aad = f'aad_frame(EP{epoch}, hdr_plain{s}, uaad{s})'
            enc = f'aead_enc(pt2bs({message}), {aad}, k_seg{epoch}, n{s})'
            for old, new in (
                (f'n{s} <-R nonce;', f'n{s} <-R block_t;'),
                (enc, enc.replace(f', n{s})', f', nd{s})')),
                (enc, enc.replace(f'k_seg{epoch}', f'k_hp{epoch}')),
                (enc, enc.replace(f'EP{epoch}', f'EP{other}')),
                (enc, enc.replace(f'hdr_plain{s}', f'hdr_wire{s}')),
                (enc, enc.replace(f'uaad{s}', 'Z_pt')),
                (f'sample16(ct{s}), k_hp{epoch}', f'sample16(ct{s}), k_hp{other}'),
                (f'sample16(ct{s}), k_hp{epoch}', f'sample16(hdr_plain{s}), k_hp{epoch}'),
                (f'xor_blk(hdr_plain{s}, mask{s})', f'xor_blk(ct{s}, mask{s})'),
                (f'SendEpoch{epoch}(n{s}, hdr_plain{s}, uaad{s}, {message})',
                 f'SendEpoch{epoch}(n{s}, hdr_wire{s}, uaad{s}, {message})'),
                (f'return(n{s}, hdr_wire{s}, ct{s})', f'return(n{s}, hdr_plain{s}, ct{s})'),
            ):
                with self.subTest(epoch=epoch, old=old, new=new):
                    self.rejects(old, new, f'O_seal{epoch}')

    def test_open_bindings_for_each_epoch(self) -> None:
        for epoch, s, message in ((0, '', 'm'), (1, '1', 'm1_out')):
            other = 1 - epoch
            aad = f'aad_frame(EP{epoch}, hdr_plain{s}, uaad{s})'
            dec = f'aead_dec(ct{s}, {aad}, k_seg{epoch}, nd{s})'
            begin = f'get recv_seen{epoch}(=nd{s}) in yield else'
            mask = f'let mask{s} = prp_enc(sample16(ct{s}), k_hp{epoch}) in'
            commit = f'insert recv_seen{epoch}(nd{s});'
            for old, new in (
                (begin, begin.replace(f'=nd{s}', f'nd{s}')),
                (f'{begin}\n          {mask}', f'{begin}\n          {mask.replace(f"k_hp{epoch}", f"k_hp{other}")}'),
                (f'{begin}\n          {mask}', f'{begin}\n          {mask.replace(f"sample16(ct{s})", f"sample16(hdr_wire{s})")}'),
                (f'xor_blk(hdr_wire{s}, mask{s})', f'xor_blk(ct{s}, mask{s})'),
                (dec, dec.replace(f', nd{s})', f', n{s})')),
                (dec, dec.replace(f'k_seg{epoch}', f'k_seg{other}')),
                (dec, dec.replace(f'EP{epoch}', f'EP{other}')),
                (dec, dec.replace(f'hdr_plain{s}', f'hdr_wire{s}')),
                (dec, dec.replace(f'uaad{s}', 'Z_pt')),
                (commit, commit.replace(f'nd{s}', f'n{s}')),
                (commit, commit.replace(f'recv_seen{epoch}', f'recv_seen{other}')),
                (f'RecvEpoch{epoch}(nd{s}, hdr_plain{s}, uaad{s}, {message})',
                 f'RecvEpoch{epoch}(nd{s}, hdr_plain{s}, uaad{s}, Z_pt)'),
            ):
                with self.subTest(epoch=epoch, old=old, new=new):
                    self.rejects(old, new, f'O_open{epoch}')

    def test_reordered_duplicate_and_commented_operations(self) -> None:
        for epoch, s, message in ((0, '', 'm'), (1, '1', 'm1_out')):
            auth = (f'let aead_injbot(pt2bs({message})) = aead_dec(ct{s}, '
                    f'aad_frame(EP{epoch}, hdr_plain{s}, uaad{s}), k_seg{epoch}, nd{s}) in')
            commit = f'insert recv_seen{epoch}(nd{s});'
            steps = f'{auth}\n          {commit}'
            for replacement in (f'{commit}\n{auth}', f'{steps}\n{commit}', f'{auth}\n(* (* hidden *) {commit} *)'):
                with self.subTest(epoch=epoch, replacement=replacement):
                    self.rejects(steps, replacement, f'O_open{epoch}')
            mask = f'let hdr_wire{s} = xor_blk(hdr_plain{s}, mask{s}) in'
            with self.subTest(epoch=epoch, omitted='mask'):
                self.rejects(mask, f'(* {mask} *)', f'O_seal{epoch}')


if __name__ == '__main__':
    unittest.main()
