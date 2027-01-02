import unittest
from pathlib import Path

from cv_handshake import handshake_roles


_MODELS = Path(__file__).resolve().parents[1] / "verify" / "cryptoverif" / "generated"
_EXPECTED = {
    ("xx", "default"): {
        "Initiator": "mix:e open:f2 seal:f3a mix:sr seal:f3b open:f4 mix:si split accept".split(),
        "Responder": "mix:e seal:f2 open:f3a mix:sr open:f3b seal:f4 mix:si split finish confirmed".split(),
    },
    ("xx", "pq"): {
        "Initiator": "mix:e open:f2 seal:f3a mix:sr seal:f3b open:f4 mix:si split accept".split(),
        "Responder": "mix:e seal:f2 open:f3a mix:sr open:f3b seal:f4 mix:si split finish confirmed".split(),
    },
    ("ik", "default"): {
        "Initiator": "mix:sr seal:f1i mix:e mix:se open:f2pre split accept".split(),
        "Responder": "mix:sr open:f1i mix:e mix:se seal:f2pre split finish confirmed".split(),
    },
    ("ik", "pq"): {
        "Initiator": "mix:sr seal:f1i mix:e open:f2pre mix:si split accept".split(),
        "Responder": "mix:sr open:f1i mix:e mix:si seal:f2pre split finish confirmed".split(),
    },
}


def _model(pattern: str, library: str) -> str:
    variant = "pq" if library == "pq" else "classical"
    return (_MODELS / f"cascade_v3_{pattern}_{variant}_sound.ocv").read_text(encoding="utf-8")


class HandshakeRolesTest(unittest.TestCase):
    def test_normal_roles(self) -> None:
        for pattern in ("xx", "ik"):
            for library in ("default", "pq"):
                with self.subTest(pattern=pattern, library=library):
                    self.assertEqual(handshake_roles(_model(pattern, library), pattern, library), _EXPECTED[(pattern, library)])

    def test_layout_and_experiments_do_not_change_projection(self) -> None:
        text = _model("ik", "pq")
        text = text.replace("h2b, k_f2pre, N_F2PRE", "h2b, (* outer (* nested *) *)\n k_f2pre, N_F2PRE")
        text = text.replace("return(ek_fs, ct_e_fs).", "return(ct_e_fs, ek_fs).")
        text = text.replace("LBL_KCI)) in", "LBL_FIN)) in")
        self.assertEqual(handshake_roles(text, "ik", "pq"), _EXPECTED[("ik", "pq")])

    def test_working_body_drift(self) -> None:
        open_f2 = "let aead_injbot(msg_f2(=pkr)) = aead_dec(f2_ct, h2, k_hyb1, N_F2) in"
        seal_f3a = "let block3a = aead_enc(msg_f3a(ct_sr), h2, k_hyb2, N_F3A) in"
        confirm = "let conf_ct = aead_enc(LBL_CONFIRM, h_fin, k_conf, N_TR_CONF) in"
        outer = "let f2_outer = aead_enc(msg_f2pre(ct_si), h2b, k_f2pre, N_F2PRE) in"
        transcript = "let h_fin = tr_ik_fin(h2b, f2_outer) in"
        mutations = (
            ("xx", "default", "swap frames", f"{open_f2}\n    {seal_f3a}", f"{seal_f3a}\n    {open_f2}"),
            ("xx", "default", "wrong role", "let Responder(", "let Other("),
            ("xx", "default", "wrong oracle", "O_R2(block3a:", "O_R3(block3a:"),
            ("xx", "default", "changed oracle boundary", "return(block3a, block3b);", "return(block3a, block3b)."),
            ("xx", "default", "duplicate operation", seal_f3a, f"{seal_f3a}\n    {seal_f3a}"),
            ("xx", "default", "missing operation", seal_f3a, ""),
            ("xx", "default", "comment-only operation", seal_f3a, f"(* {seal_f3a} *)"),
            ("xx", "default", "changed key", open_f2, open_f2.replace("k_hyb1", "k_hyb2")),
            ("xx", "default", "changed nonce", open_f2, open_f2.replace("N_F2", "N_F3A")),
            ("xx", "default", "changed AAD", "msg_f3b(pki), h3a, k_hyb2a", "msg_f3b(pki), h2, k_hyb2a"),
            ("xx", "default", "changed contribution", "h3a, kem_broken_ss(ct_sr)", "h3a, kem_broken_ss(ct_ei)"),
            ("xx", "default", "changed directional split", "k_conf, k_i2r_init: aead_key, k_r2i_init: aead_key", "k_conf, k_r2i_init: aead_key, k_i2r_init: aead_key"),
            ("xx", "default", "changed event key order", "InitAccept(pki, pkr, h_fin, k_i2r_init, k_r2i_init)", "InitAccept(pki, pkr, h_fin, k_r2i_init, k_i2r_init)"),
            ("xx", "default", "missing model confirmation", confirm, ""),
            ("ik", "default", "changed run bindings", "run Responder(hk_es, hk_ee, hk_se, s_r, pk_r, pk_i)", "run Responder(hk_es, hk_ee, hk_se, s_i, pk_i, pk_r)"),
            ("ik", "default", "changed oracle inputs", "O_I2(E_R: G, ct_ei: kem_ct, f2_outer: bitstring)", "O_I2(E_R: G, f2_outer: bitstring, ct_ei: kem_ct)"),
            ("ik", "pq", "changed decapsulation key", "sk_decap(ct_si, sk_skgen(si_seed))", "sk_decap(ct_si, sk_skgen(sr_seed))"),
            ("ik", "pq", "changed key-chain inputs", "hkdf_ck2(ck1b, ss_e, h2b", "hkdf_ck2(ss_e, ck1b, h2b"),
            ("ik", "pq", "changed model seal order", f"{outer}\n    {transcript}", f"{transcript}\n    {outer}"),
            ("xx", "default", "changed primitive outputs", "aead_enc, aead_dec, aead_injbot, Z_aead", "aead_dec, aead_enc, aead_injbot, Z_aead"),
            ("ik", "pq", "changed KEM primitive", "expand IND_CCA2_KEM(", "expand OTHER_KEM("),
        )
        for pattern, library, case, old, new in mutations:
            with self.subTest(case=case):
                text = _model(pattern, library)
                self.assertIn(old, text)
                with self.assertRaises(ValueError):
                    handshake_roles(text.replace(old, new, 1), pattern, library)

    def test_duplicate_role(self) -> None:
        text = _model("xx", "pq")
        start = text.index("let Responder(")
        end = text.index("let FS_Session(")
        with self.assertRaises(ValueError):
            handshake_roles(text[:end] + text[start:end] + text[end:], "xx", "pq")

    def test_duplicate_role_run(self) -> None:
        text = _model("xx", "pq")
        branch = "(foreach i <= N_init do run Initiator(seed_i, pk_i, pk_r, si_dh, sr_dh))"
        self.assertIn(branch, text)
        with self.assertRaises(ValueError):
            handshake_roles(text.replace(branch, f"{branch} | {branch}", 1), "xx", "pq")

    def test_wrong_variant(self) -> None:
        for pattern in ("xx", "ik"):
            for library in ("default", "pq"):
                text = _model(pattern, library)
                with self.subTest(pattern=pattern, library=library):
                    with self.assertRaises(ValueError):
                        handshake_roles(text, pattern, "pq" if library == "default" else "default")
                    with self.assertRaises(ValueError):
                        handshake_roles(text, "ik" if pattern == "xx" else "xx", library)

    def test_both_roles_bind_directional_keys(self) -> None:
        for pattern in ("xx", "ik"):
            for library in ("default", "pq"):
                text = _model(pattern, library)
                for role, direction in (("Initiator", "init"), ("Responder", "resp")):
                    with self.subTest(pattern=pattern, library=library, role=role):
                        keys = f"k_i2r_{direction}, k_r2i_{direction}"
                        self.assertIn(keys, text)
                        swapped = text.replace(keys, f"k_r2i_{direction}, k_i2r_{direction}", 1)
                        with self.assertRaisesRegex(ValueError, role):
                            handshake_roles(swapped, pattern, library)


if __name__ == "__main__":
    unittest.main()
