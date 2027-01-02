package emit

import (
	"fmt"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
)

const pvV3IKThreeStageTemplate = `%s
(* CascadePQS v3 IK, suites 0x24 and 0x25, SSA-extracted straight-line role subset
   for live runtime correspondence verification (scripts/check_protocol_traces.py). *)

set selFun = Term.
set ignoreTypes = false.
set featureNames = true.
set featureDepth = true.
set featureWidth = true.
free c : channel.

type suite_hdr.
type context_t.
type psk_mode.
type psk_t.
type dh_sk.
type dh_pk.
type kem_sk.
type kem_pk.
type kem_rand.
type cpace_g.
type cpace_pt.
type ck.
type hs_key_iv.
type key.

free HDR_IK_24, HDR_IK_25 : suite_hdr [private].
free MODE_NOPSK, MODE_PSK : psk_mode [private].
free ZERO_PSK : psk_t [private].
fun mode_bytes(psk_mode) : bitstring [typeConverter].

fun pk_dh(dh_sk) : dh_pk.
fun dh_pair(dh_pk, dh_pk) : bitstring [private].
reduc forall a : dh_sk, p : dh_pk; dh_i(a, p) = dh_pair(pk_dh(a), p).
reduc forall b : dh_sk, p : dh_pk; dh_r(b, p) = dh_pair(p, pk_dh(b)).

fun kem_pk_of(kem_sk) : kem_pk.
fun kem_ct(kem_pk, kem_rand) : bitstring.
fun kem_ss(kem_pk, kem_rand) : bitstring.
reduc forall sk : kem_sk, r : kem_rand;
  kem_dec(kem_ct(kem_pk_of(sk), r), sk) = kem_ss(kem_pk_of(sk), r).

fun cpace_sid(suite_hdr, context_t) : bitstring.
fun cpace_gen(bitstring, bitstring, bitstring) : cpace_g.
fun cpace_pub(cpace_g, dh_sk) : cpace_pt.
fun cpace_shared(cpace_pt, cpace_pt) : bitstring.
fun cpace_isk(bitstring, bitstring, bitstring, cpace_pt, bitstring, cpace_pt, bitstring) : bitstring.

fun sha512_h0(bitstring, suite_hdr, context_t, bitstring) : bitstring.
fun sha512(bitstring) : bitstring.
fun mix_h(bitstring, bitstring, bitstring, bitstring) : bitstring.
fun init_ck(bitstring, bitstring) : ck.
fun mix_k(ck, bitstring) : ck.
fun derive_key_iv(bitstring, bitstring, ck, bitstring) : hs_key_iv.
fun confirm_tag(bitstring, bitstring, ck, bitstring) : bitstring.
fun hkdf_extract_psk(bitstring, psk_t) : bitstring.
fun hkdf_bs(bitstring, bitstring) : bitstring.
fun hkdf_tr(bitstring, ck, bitstring) : key.

fun hs_seal(hs_key_iv, bitstring, bitstring, bitstring) : bitstring.
reduc forall k : hs_key_iv, ctx : bitstring, label : bitstring, m : bitstring;
  hs_open(hs_seal(k, ctx, label, m), k, ctx, label) = m.
fun tr_seal(key, bitstring) : bitstring.
reduc forall k : key, m : bitstring; tr_open(tr_seal(k, m), k) = m.

nounif x : dh_sk; attacker(pk_dh(x)).
nounif x : kem_sk; attacker(kem_pk_of(x)).
nounif g : cpace_g, x : dh_sk; attacker(cpace_pub(g, x)).
nounif d : bitstring, l : bitstring, h : bitstring, x : bitstring; attacker(mix_h(d, l, h, x)).
nounif p : kem_pk, r : kem_rand; attacker(kem_ct(p, r)).

__CONST_DECL__

free m_i2r : bitstring [private].
free m_r2i : bitstring [private].

event RespFinished(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event InitAccepted(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).
event RespConfirmed(dh_pk, kem_pk, kem_pk, dh_pk, kem_pk, kem_pk, key, key).

query ipk0 : dh_pk, ipk1 : kem_pk, ipk2 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk, ki2r : key, kr2i : key;
  attacker(m_i2r);
  attacker(m_r2i);
  event(InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, ki2r, kr2i)) ==> event(RespFinished(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, ki2r, kr2i));
  event(RespConfirmed(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, ki2r, kr2i)) ==> event(InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, ki2r, kr2i)).

let Initiator(hdr : suite_hdr, context : context_t, mode : psk_mode, psk : psk_t,
              is0 : dh_sk, is1 : kem_sk, is2 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk, rpk2 : kem_pk) =
  let psk_prk = hkdf_extract_psk(__DOM_PSK_SALT__, psk) in
  let kp = hkdf_bs(__DOM_CPACE__, psk_prk) in
  let ks = hkdf_bs(__DOM_SYM__, psk_prk) in
  let h0 = sha512_h0(__DOM_H0__, hdr, context, (rpk0, rpk1, rpk2)) in
  let ck0 = init_ck(__DOM_CK0__, h0) in
  let sid_i = cpace_sid(hdr, context) in
  let gi = cpace_gen(kp, __DOM_CPACE_CI__, sid_i) in
  new xi : dh_sk;
  let yi = cpace_pub(gi, xi) in
  new ei : dh_sk;
  let ei_pub = pk_dh(ei) in
  new ek1 : kem_sk;
  new ek2 : kem_sk;
  let ek1_pub = kem_pk_of(ek1) in
  let ek2_pub = kem_pk_of(ek2) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (hdr, yi, ei_pub)) in
  let dh_es = dh_i(ei, rpk0) in
  let ck_es = mix_k(ck0, sha512(dh_es)) in
  let k_f1o = derive_key_iv(__DOM_K__, LBL_IK_F1O, ck_es, h1a) in
  new rand_sr1 : kem_rand;
  let ct_sr1 = kem_ct(rpk1, rand_sr1) in
  let ss_sr1 = kem_ss(rpk1, rand_sr1) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek1_pub, ek2_pub, ct_sr1)) in
  let ck_sr1 = mix_k(ck_es, ss_sr1) in
  let k_f1s1 = derive_key_iv(__DOM_K__, LBL_IK_F1S1, ck_sr1, h1b) in
  new rand_sr2 : kem_rand;
  let ct_sr2 = kem_ct(rpk2, rand_sr2) in
  let ss_sr2 = kem_ss(rpk2, rand_sr2) in
  let h1b2 = mix_h(__DOM_H__, LBL_IK_F1B2, h1b, ct_sr2) in
  let ck_sr2 = mix_k(ck_sr1, ss_sr2) in
  let k_f1i = derive_key_iv(__DOM_K__, LBL_IK_F1I, ck_sr2, h1b2) in
  let ipk0 = pk_dh(is0) in
  let ipk1 = kem_pk_of(is1) in
  let ipk2 = kem_pk_of(is2) in
  let f1_inner = hs_seal(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (ipk0, ipk1, ipk2, PSK_HINT)) in
  let f1_s1 = hs_seal(k_f1s1, __DOM_CTX_HS__, LBL_IK_F1S1, (ct_sr2, f1_inner)) in
  let f1_outer = hs_seal(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (ek1_pub, ek2_pub, ct_sr1, f1_s1)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b2, f1_outer) in
  out(c, (hdr, yi, ei_pub, f1_outer));

  in(c, (yr : cpace_pt, er_pub : dh_pk, ct_ei1 : bitstring, ct_ei2 : bitstring, f2_outer : bitstring));
  let ss_ei1 = kem_dec(ct_ei1, ek1) in
  let ss_ei2 = kem_dec(ct_ei2, ek2) in
  let z = cpace_shared(yi, yr) in
  let sid = cpace_sid(hdr, context) in
  let isk = cpace_isk(CPACE_ISK, sid, z, yi, __DOM_CPACE_AD__, yr, __DOM_CPACE_AD__) in
  let dh_ee = dh_i(ei, er_pub) in
  let dh_se = dh_i(is0, er_pub) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (yr, er_pub, ct_ei1, ct_ei2)) in
  let h_mode = mix_h(__DOM_H__, LBL_MODE, h2a, mode_bytes(mode)) in
  let ck_isk = mix_k(ck_sr2, isk) in
  let ck_ee = mix_k(ck_isk, sha512(dh_ee)) in
  let ck_se = mix_k(ck_ee, sha512(dh_se)) in
  let ck_ei1 = mix_k(ck_se, ss_ei1) in
  let ck_ei2 = mix_k(ck_ei1, ss_ei2) in
  let ck_sym = mix_k(ck_ei2, ks) in
  let k_f2pre = derive_key_iv(__DOM_K__, LBL_IK_F2PRE, ck_sym, h_mode) in
  let (ct_si1 : bitstring, ct_si2 : bitstring, f2_inner : bitstring) = hs_open(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si1 = kem_dec(ct_si1, is1) in
  let ss_si2 = kem_dec(ct_si2, is2) in
  let ck_si1 = mix_k(ck_sym, ss_si1) in
  let ck_si2 = mix_k(ck_si1, ss_si2) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h_mode, (ct_si1, ct_si2)) in
  let want_confirm_r = confirm_tag(__DOM_CONFIRM__, ROLE_R1, ck_si2, h2s) in
  let k_f2post = derive_key_iv(__DOM_K__, LBL_IK_F2POST, ck_si2, h2s) in
  let (got_confirm_r : bitstring, app_payload : bitstring) = hs_open(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST) in
  if got_confirm_r = want_confirm_r then
  let h2c = mix_h(__DOM_H__, LBL_IK_F2C, h2s, f2_outer) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_si2, h2c) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_si2, h2c) in
  event InitAccepted(ipk0, ipk1, ipk2, rpk0, rpk1, rpk2, ki2r, kr2i);
  out(c, tr_seal(ki2r, m_i2r));
  in(c, transport_r : bitstring);
  let received_r = tr_open(transport_r, kr2i) in 0.

let Responder(hdr : suite_hdr, context : context_t, mode : psk_mode, psk : psk_t,
              rs0 : dh_sk, rs1 : kem_sk, rs2 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk, exp_ipk2 : kem_pk) =
  let psk_prk = hkdf_extract_psk(__DOM_PSK_SALT__, psk) in
  let kp = hkdf_bs(__DOM_CPACE__, psk_prk) in
  let ks = hkdf_bs(__DOM_SYM__, psk_prk) in
  in(c, (=hdr, yi : cpace_pt, ei_pub : dh_pk, f1_outer : bitstring));
  let rpk0 = pk_dh(rs0) in
  let rpk1 = kem_pk_of(rs1) in
  let rpk2 = kem_pk_of(rs2) in
  let h0 = sha512_h0(__DOM_H0__, hdr, context, (rpk0, rpk1, rpk2)) in
  let ck0 = init_ck(__DOM_CK0__, h0) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (hdr, yi, ei_pub)) in
  let dh_es = dh_r(rs0, ei_pub) in
  let ck_es = mix_k(ck0, sha512(dh_es)) in
  let k_f1o = derive_key_iv(__DOM_K__, LBL_IK_F1O, ck_es, h1a) in
  let (ek1_pub : kem_pk, ek2_pub : kem_pk, ct_sr1 : bitstring, f1_s1 : bitstring) = hs_open(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek1_pub, ek2_pub, ct_sr1)) in
  let ss_sr1 = kem_dec(ct_sr1, rs1) in
  let ck_sr1 = mix_k(ck_es, ss_sr1) in
  let k_f1s1 = derive_key_iv(__DOM_K__, LBL_IK_F1S1, ck_sr1, h1b) in
  let (ct_sr2 : bitstring, f1_inner : bitstring) = hs_open(f1_s1, k_f1s1, __DOM_CTX_HS__, LBL_IK_F1S1) in
  let h1b2 = mix_h(__DOM_H__, LBL_IK_F1B2, h1b, ct_sr2) in
  let ss_sr2 = kem_dec(ct_sr2, rs2) in
  let ck_sr2 = mix_k(ck_sr1, ss_sr2) in
  let k_f1i = derive_key_iv(__DOM_K__, LBL_IK_F1I, ck_sr2, h1b2) in
  let f1_identity = hs_open(f1_inner, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b2, f1_outer) in
  let (=exp_ipk0, =exp_ipk1, =exp_ipk2, hint : bitstring) = f1_identity in

  new rand_ei1 : kem_rand;
  let ct_ei1 = kem_ct(ek1_pub, rand_ei1) in
  let ss_ei1 = kem_ss(ek1_pub, rand_ei1) in
  new rand_ei2 : kem_rand;
  let ct_ei2 = kem_ct(ek2_pub, rand_ei2) in
  let ss_ei2 = kem_ss(ek2_pub, rand_ei2) in
  new rand_si1 : kem_rand;
  let ct_si1 = kem_ct(exp_ipk1, rand_si1) in
  let ss_si1 = kem_ss(exp_ipk1, rand_si1) in
  new rand_si2 : kem_rand;
  let ct_si2 = kem_ct(exp_ipk2, rand_si2) in
  let ss_si2 = kem_ss(exp_ipk2, rand_si2) in
  let sid = cpace_sid(hdr, context) in
  let gr = cpace_gen(kp, __DOM_CPACE_CI__, sid) in
  new xr : dh_sk;
  let yr = cpace_pub(gr, xr) in
  let z = cpace_shared(yi, yr) in
  let isk = cpace_isk(CPACE_ISK, sid, z, yi, __DOM_CPACE_AD__, yr, __DOM_CPACE_AD__) in
  new er : dh_sk;
  let er_pub = pk_dh(er) in
  let dh_ee = dh_r(er, ei_pub) in
  let dh_se = dh_r(er, exp_ipk0) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (yr, er_pub, ct_ei1, ct_ei2)) in
  let h_mode = mix_h(__DOM_H__, LBL_MODE, h2a, mode_bytes(mode)) in
  let ck_isk = mix_k(ck_sr2, isk) in
  let ck_ee = mix_k(ck_isk, sha512(dh_ee)) in
  let ck_se = mix_k(ck_ee, sha512(dh_se)) in
  let ck_ei1 = mix_k(ck_se, ss_ei1) in
  let ck_ei2 = mix_k(ck_ei1, ss_ei2) in
  let ck_sym = mix_k(ck_ei2, ks) in
  let k_f2pre = derive_key_iv(__DOM_K__, LBL_IK_F2PRE, ck_sym, h_mode) in
  let ck_si1 = mix_k(ck_sym, ss_si1) in
  let ck_si2 = mix_k(ck_si1, ss_si2) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h_mode, (ct_si1, ct_si2)) in
  let confirm_r = confirm_tag(__DOM_CONFIRM__, ROLE_R1, ck_si2, h2s) in
  let k_f2post = derive_key_iv(__DOM_K__, LBL_IK_F2POST, ck_si2, h2s) in
  let f2_inner = hs_seal(k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, (confirm_r, APP_PAYLOAD)) in
  let f2_outer = hs_seal(k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si1, ct_si2, f2_inner)) in
  let h2c = mix_h(__DOM_H__, LBL_IK_F2C, h2s, f2_outer) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_si2, h2c) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_si2, h2c) in
  event RespFinished(exp_ipk0, exp_ipk1, exp_ipk2, rpk0, rpk1, rpk2, ki2r, kr2i);
  out(c, (yr, er_pub, ct_ei1, ct_ei2, f2_outer));
  in(c, transport_i : bitstring);
  let received_i = tr_open(transport_i, ki2r) in
  event RespConfirmed(exp_ipk0, exp_ipk1, exp_ipk2, rpk0, rpk1, rpk2, ki2r, kr2i);
  out(c, tr_seal(kr2i, m_r2i)).

let Peers(hdr : suite_hdr, context : context_t, mode : psk_mode, psk : psk_t) =
  new is0 : dh_sk;
  new is1 : kem_sk;
  new is2 : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  new rs2 : kem_sk;
  let ipk0 = pk_dh(is0) in
  let ipk1 = kem_pk_of(is1) in
  let ipk2 = kem_pk_of(is2) in
  let rpk0 = pk_dh(rs0) in
  let rpk1 = kem_pk_of(rs1) in
  let rpk2 = kem_pk_of(rs2) in
  out(c, (ipk0, ipk1, ipk2, rpk0, rpk1, rpk2));
  ((!Initiator(hdr, context, mode, psk, is0, is1, is2, rpk0, rpk1, rpk2)) |
   (!Responder(hdr, context, mode, psk, rs0, rs1, rs2, ipk0, ipk1, ipk2))).

process
  out(c, (HDR_IK_24, HDR_IK_25, MODE_NOPSK, MODE_PSK, ZERO_PSK));
  in(c, (hdr : suite_hdr, context : context_t, mode : psk_mode, psk : psk_t));
  Peers(hdr, context, mode, psk)
`

const pvV3IKPSKResolverTemplate = `%s
(* SSA-extracted CascadePQS v3 IK PSKResolver ErrPSKNotFound fallback model
   (non-biprocess standard trace model; no phase).
   Verifies:
   1. Honest resolved PSK session confidentiality: attacker(m_resolved_i2r) is false.
   2. Fallback transport key secrecy (tr_i2r_fallback and tr_r2i_fallback) even when
      the fallback initiator static keys (is0_fb, is1_fb) are attacker-known:
      attacker(m_fb_keys) is false solely due to fresh per-session new psk_dummy
      feeding both k_pake (CPace) and k_sym (applyResolvedPSKLocked).
   3. Honest resolved PSK session mutual agreement:
      RespResolvedConfirmed ==> InitResolvedAccepted.
   4. Unreachability of fallback session hijack/confirmation even for an attacker
      holding (is0_fb, is1_fb): not event(FallbackSessionHijack(...)) is true.
   Note: computational/timing indistinguishability, dh_pair role-oriented encoding,
   and candidate-PSK caller decryption-failure distinguishability are recorded in
   verify/deviations.json. *)

set selFun = Term.
free c : channel.

type dh_sk.
type dh_pk.
type kem_sk.
type kem_pk.
type kem_rand.
type cpace_g.
type cpace_pt.
type key.

fun pk_dh(dh_sk) : dh_pk.
fun dh_pair(dh_pk, dh_pk) : bitstring [private].
reduc forall a : dh_sk, p : dh_pk; dh_i(a, p) = dh_pair(pk_dh(a), p).
reduc forall b : dh_sk, p : dh_pk; dh_r(b, p) = dh_pair(p, pk_dh(b)).

fun kem_pk_of(kem_sk) : kem_pk.
fun kem_ct(kem_pk, kem_rand) : bitstring.
fun kem_ss(kem_pk, kem_rand) : bitstring.
reduc forall sk : kem_sk, r : kem_rand;
  kem_dec(kem_ct(kem_pk_of(sk), r), sk) = kem_ss(kem_pk_of(sk), r).

fun cpace_gen(bitstring, bitstring, bitstring) : cpace_g.
fun cpace_pub(cpace_g, dh_sk) : cpace_pt.
fun cpace_shared(cpace_pt, cpace_pt) : bitstring.
fun cpace_isk(bitstring, bitstring, bitstring, cpace_pt, bitstring, cpace_pt, bitstring) : bitstring.

fun sha512_h0(bitstring, bitstring) : bitstring.
fun mix_h(bitstring, bitstring, bitstring, bitstring) : bitstring.
fun mix_k(bitstring, bitstring, bitstring) : bitstring.
fun hkdf_k(bitstring, bitstring, bitstring, bitstring) : key.
fun hkdf_cf(bitstring, bitstring, bitstring, bitstring) : bitstring.
fun hkdf_tr(bitstring, bitstring, bitstring) : key.
fun hkdf_bs(bitstring, bitstring, bitstring) : bitstring.

fun aead_enc(key, bitstring, bitstring) : bitstring.
reduc forall k : key, aad : bitstring, m : bitstring;
  aead_dec(aead_enc(k, aad, m), k, aad) = m.
fun aead_enc_hs(key, bitstring, bitstring, bitstring) : bitstring.
reduc forall k : key, ctx : bitstring, lbl : bitstring, m : bitstring;
  aead_dec_hs(aead_enc_hs(k, ctx, lbl, m), k, ctx, lbl) = m.
fun aead_enc_cf(key, bitstring, bitstring, bitstring) : bitstring.
reduc forall k : key, ctx : bitstring, lbl : bitstring, cf : bitstring;
  aead_verify_cf(aead_enc_cf(k, ctx, lbl, cf), k, ctx, lbl, cf) = true.

nounif x : dh_sk; attacker(pk_dh(x)).
nounif x : kem_sk; attacker(kem_pk_of(x)).
nounif g : cpace_g, x : dh_sk; attacker(cpace_pub(g, x)).
nounif d : bitstring, l : bitstring, h : bitstring, x : bitstring; attacker(mix_h(d, l, h, x)).
nounif p : kem_pk, r : kem_rand; attacker(kem_ct(p, r)).

__CONST_DECL__

free psk_resolved : bitstring [private].
free m_resolved_i2r : bitstring [private].
free m_fb_keys : bitstring [private].

event InitResolvedAccepted(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespResolvedConfirmed(dh_pk, kem_pk, dh_pk, kem_pk, key, key).
event RespFallbackEmittedDone(dh_pk, kem_pk, dh_pk, kem_pk).
event FallbackSessionHijack(dh_pk, kem_pk, dh_pk, kem_pk, key, key).

query attacker(m_resolved_i2r).
query attacker(m_fb_keys).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(RespResolvedConfirmed(ipk0, ipk1, rpk0, rpk1, k1, k2)) ==> event(InitResolvedAccepted(ipk0, ipk1, rpk0, rpk1, k1, k2)).
query ipk0 : dh_pk, ipk1 : kem_pk, rpk0 : dh_pk, rpk1 : kem_pk, k1 : key, k2 : key;
  event(FallbackSessionHijack(ipk0, ipk1, rpk0, rpk1, k1, k2)).

let InitiatorResolved(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_psk = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_resolved) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_psk, TAG_CPACE) in
  let k_sym = hkdf_bs(__DOM_SYM__, prk_psk, TAG_SYM) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pub(gen, x_i) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_i(e_i, rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1), HINT_KNOWN)) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  out(c, (HDR_IK, y_i, pk_dh(e_i), f1_outer));

  in(c, (y_r : cpace_pt, e_r : dh_pk, ct_ei : bitstring, f2_outer : bitstring));
  let ss_ei = kem_dec(ct_ei, ek_i) in
  let z_cp = cpace_shared(y_i, y_r) in
  let k_cpace = cpace_isk(CPACE_ISK, sid, z_cp, y_i, __DOM_CPACE_AD__, y_r, __DOM_CPACE_AD__) in
  let h2a = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (y_r, e_r, ct_ei)) in
  let h2b = mix_h(__DOM_H__, LBL_MODE, h2a, MODE_PSK) in
  let ck2a = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace), TAG_IK_EE, dh_i(e_i, e_r)), TAG_IK_SE, dh_i(is0, e_r)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym) in
  let k_f2pre = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a, h2b) in
  let (ct_si : bitstring, f2_inner : bitstring) = aead_dec_hs(f2_outer, k_f2pre, __DOM_CTX_HS__, LBL_IK_F2PRE) in
  let ss_si = kem_dec(ct_si, is1) in
  let ck_fin = mix_k(ck2a, TAG_IK_KSI, ss_si) in
  let h2s = mix_h(__DOM_H__, LBL_IK_F2S, h2b, ct_si) in
  let k_f2post = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin, h2s) in
  let cf_ok = aead_verify_cf(f2_inner, k_f2post, __DOM_CTX_HS__, LBL_IK_F2POST, hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin, h2s)) in
  let h_fin = mix_h(__DOM_H__, LBL_IK_F2C, h2s, f2_outer) in
  let ki2r = hkdf_tr(__DOM_TR_I2R__, ck_fin, h_fin) in
  let kr2i = hkdf_tr(__DOM_TR_R2I__, ck_fin, h_fin) in
  event InitResolvedAccepted(pk_dh(is0), kem_pk_of(is1), rpk0, rpk1, ki2r, kr2i);
  out(c, aead_enc(ki2r, TAG_TR_I2R, m_resolved_i2r)).

let ResponderResolver(rs0 : dh_sk, rs1 : kem_sk, exp_ipk0 : dh_pk, exp_ipk1 : kem_pk) =
  new x_r : dh_sk;
  new e_r : dh_sk;
  new r_ei : kem_rand;
  new r_si : kem_rand;
  in(c, (=HDR_IK, y_i : cpace_pt, e_i_pub : dh_pk, f1_outer : bitstring));
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, pk_dh(rs0), kem_pk_of(rs1))) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, e_i_pub)) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_r(rs0, e_i_pub)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let (ek_i_pub : kem_pk, ct_sr : bitstring, inner_enc : bitstring) = aead_dec_hs(f1_outer, k_f1o, __DOM_CTX_HS__, LBL_IK_F1O) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (ek_i_pub, ct_sr)) in
  let ss_sr = kem_dec(ct_sr, rs1) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let (ipk0 : dh_pk, ipk1 : kem_pk, hint : bitstring) = aead_dec_hs(inner_enc, k_f1i, __DOM_CTX_HS__, LBL_IK_F1I) in
  let h1c = mix_h(__DOM_H__, LBL_IK_F1C, h1b, f1_outer) in
  let ct_ei = kem_ct(ek_i_pub, r_ei) in
  let ss_ei = kem_ss(ek_i_pub, r_ei) in
  let ct_si = kem_ct(ipk1, r_si) in
  let ss_si = kem_ss(ipk1, r_si) in
  if ipk0 = exp_ipk0 && ipk1 = exp_ipk1 && hint = HINT_KNOWN then
    (let prk_ok = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_resolved) in
     let k_pake_ok = hkdf_bs(__DOM_CPACE__, prk_ok, TAG_CPACE) in
     let k_sym_ok = hkdf_bs(__DOM_SYM__, prk_ok, TAG_SYM) in
     let gen_ok = cpace_gen(k_pake_ok, __DOM_CPACE_CI__, sid) in
     let y_r_ok = cpace_pub(gen_ok, x_r) in
     let z_cp_ok = cpace_shared(y_i, y_r_ok) in
     let k_cpace_ok = cpace_isk(CPACE_ISK, sid, z_cp_ok, y_i, __DOM_CPACE_AD__, y_r_ok, __DOM_CPACE_AD__) in
     let h2a_ok = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (y_r_ok, pk_dh(e_r), ct_ei)) in
     let h2b_ok = mix_h(__DOM_H__, LBL_MODE, h2a_ok, MODE_PSK) in
     let ck2a_ok = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace_ok), TAG_IK_EE, dh_r(e_r, e_i_pub)), TAG_IK_SE, dh_r(e_r, ipk0)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym_ok) in
     let k_f2pre_ok = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a_ok, h2b_ok) in
     let ck_fin_ok = mix_k(ck2a_ok, TAG_IK_KSI, ss_si) in
     let h2s_ok = mix_h(__DOM_H__, LBL_IK_F2S, h2b_ok, ct_si) in
     let k_f2post_ok = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin_ok, h2s_ok) in
     let conf_ok = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin_ok, h2s_ok) in
     let f2_inner_ok = aead_enc_cf(k_f2post_ok, __DOM_CTX_HS__, LBL_IK_F2POST, conf_ok) in
     let f2_outer_ok = aead_enc_hs(k_f2pre_ok, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner_ok)) in
     let h_fin_ok = mix_h(__DOM_H__, LBL_IK_F2C, h2s_ok, f2_outer_ok) in
     let ki2r_ok = hkdf_tr(__DOM_TR_I2R__, ck_fin_ok, h_fin_ok) in
     let kr2i_ok = hkdf_tr(__DOM_TR_R2I__, ck_fin_ok, h_fin_ok) in
     out(c, (y_r_ok, pk_dh(e_r), ct_ei, f2_outer_ok));
     in(c, ct_i2r : bitstring);
     let pt_i2r = aead_dec(ct_i2r, ki2r_ok, TAG_TR_I2R) in
     event RespResolvedConfirmed(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r_ok, kr2i_ok))
  else
    (* applyResolvedPSKLocked ErrPSKNotFound fallback: sample fresh per-session psk_dummy,
       derive both k_pake (CPace) and k_sym, and emit Flight 2 without aborting. Even when
       the attacker possesses the initiator static identity (is0_fb, is1_fb), fallback
       transport keys stay secret and FallbackSessionHijack is unreachable. *)
    (new psk_dummy : bitstring;
     let prk_fb = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, psk_dummy) in
     let k_pake_fb = hkdf_bs(__DOM_CPACE__, prk_fb, TAG_CPACE) in
     let k_sym_fb = hkdf_bs(__DOM_SYM__, prk_fb, TAG_SYM) in
     let gen_fb = cpace_gen(k_pake_fb, __DOM_CPACE_CI__, sid) in
     let y_r_fb = cpace_pub(gen_fb, x_r) in
     let z_cp_fb = cpace_shared(y_i, y_r_fb) in
     let k_cpace_fb = cpace_isk(CPACE_ISK, sid, z_cp_fb, y_i, __DOM_CPACE_AD__, y_r_fb, __DOM_CPACE_AD__) in
     let h2a_fb = mix_h(__DOM_H__, LBL_IK_F2A, h1c, (y_r_fb, pk_dh(e_r), ct_ei)) in
     let h2b_fb = mix_h(__DOM_H__, LBL_MODE, h2a_fb, MODE_PSK) in
     let ck2a_fb = mix_k(mix_k(mix_k(mix_k(mix_k(ck1b, TAG_CPACE, k_cpace_fb), TAG_IK_EE, dh_r(e_r, e_i_pub)), TAG_IK_SE, dh_r(e_r, ipk0)), TAG_IK_KE, ss_ei), TAG_SYM, k_sym_fb) in
     let k_f2pre_fb = hkdf_k(__DOM_K__, LBL_IK_F2PRE, ck2a_fb, h2b_fb) in
     let ck_fin_fb = mix_k(ck2a_fb, TAG_IK_KSI, ss_si) in
     let h2s_fb = mix_h(__DOM_H__, LBL_IK_F2S, h2b_fb, ct_si) in
     let k_f2post_fb = hkdf_k(__DOM_K__, LBL_IK_F2POST, ck_fin_fb, h2s_fb) in
     let conf_fb = hkdf_cf(__DOM_CONFIRM__, ROLE_R1, ck_fin_fb, h2s_fb) in
     let f2_inner_fb = aead_enc_cf(k_f2post_fb, __DOM_CTX_HS__, LBL_IK_F2POST, conf_fb) in
     let f2_outer_fb = aead_enc_hs(k_f2pre_fb, __DOM_CTX_HS__, LBL_IK_F2PRE, (ct_si, f2_inner_fb)) in
     let h_fin_fb = mix_h(__DOM_H__, LBL_IK_F2C, h2s_fb, f2_outer_fb) in
     let ki2r_fb = hkdf_tr(__DOM_TR_I2R__, ck_fin_fb, h_fin_fb) in
     let kr2i_fb = hkdf_tr(__DOM_TR_R2I__, ck_fin_fb, h_fin_fb) in
     out(c, (y_r_fb, pk_dh(e_r), ct_ei, f2_outer_fb));
     event RespFallbackEmittedDone(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1));
     out(c, (aead_enc(ki2r_fb, TAG_PROBE_I2R, m_fb_keys), aead_enc(kr2i_fb, TAG_PROBE_R2I, m_fb_keys)));
     in(c, ct_fb : bitstring);
     let pt_fb = aead_dec(ct_fb, ki2r_fb, TAG_TR_I2R) in
     event FallbackSessionHijack(ipk0, ipk1, pk_dh(rs0), kem_pk_of(rs1), ki2r_fb, kr2i_fb)).

let InitiatorUnknownHint(is0 : dh_sk, is1 : kem_sk, rpk0 : dh_pk, rpk1 : kem_pk) =
  new x_i : dh_sk;
  new e_i : dh_sk;
  new ek_i : kem_sk;
  new r_sr : kem_rand;
  let prk_zero = mix_k(__DOM_PSK_SALT__, TAG_PSK_EX, HINT_UNKNOWN) in
  let k_pake = hkdf_bs(__DOM_CPACE__, prk_zero, TAG_CPACE) in
  let h0 = sha512_h0(__DOM_H0__, (HDR_IK, rpk0, rpk1)) in
  let ck0 = mix_k(__DOM_CK0__, TAG_CK0, h0) in
  let sid = (HDR_IK, CTX_APP) in
  let gen = cpace_gen(k_pake, __DOM_CPACE_CI__, sid) in
  let y_i = cpace_pub(gen, x_i) in
  let h1a = mix_h(__DOM_H__, LBL_IK_F1A, h0, (HDR_IK, y_i, pk_dh(e_i))) in
  let ck1a = mix_k(ck0, TAG_IK_ES, dh_i(e_i, rpk0)) in
  let k_f1o = hkdf_k(__DOM_K__, LBL_IK_F1O, ck1a, h1a) in
  let ct_sr = kem_ct(rpk1, r_sr) in
  let ss_sr = kem_ss(rpk1, r_sr) in
  let h1b = mix_h(__DOM_H__, LBL_IK_F1B, h1a, (kem_pk_of(ek_i), ct_sr)) in
  let ck1b = mix_k(ck1a, TAG_IK_KSR, ss_sr) in
  let k_f1i = hkdf_k(__DOM_K__, LBL_IK_F1I, ck1b, h1b) in
  let inner_enc = aead_enc_hs(k_f1i, __DOM_CTX_HS__, LBL_IK_F1I, (pk_dh(is0), kem_pk_of(is1), HINT_UNKNOWN)) in
  let f1_outer = aead_enc_hs(k_f1o, __DOM_CTX_HS__, LBL_IK_F1O, (kem_pk_of(ek_i), ct_sr, inner_enc)) in
  out(c, (HDR_IK, y_i, pk_dh(e_i), f1_outer)).

process
  new is0 : dh_sk;
  new is1 : kem_sk;
  new is0_fb : dh_sk;
  new is1_fb : kem_sk;
  new rs0 : dh_sk;
  new rs1 : kem_sk;
  out(c, (pk_dh(is0), kem_pk_of(is1), pk_dh(rs0), kem_pk_of(rs1)));
  (* Fallback peer static keys are attacker-known so fallback secrecy and hijack
     unreachability genuinely depend on fresh per-session new psk_dummy. *)
  out(c, (is0_fb, is1_fb, pk_dh(is0_fb), kem_pk_of(is1_fb)));
  (
    (!InitiatorResolved(is0, is1, pk_dh(rs0), kem_pk_of(rs1))) |
    (!InitiatorUnknownHint(is0_fb, is1_fb, pk_dh(rs0), kem_pk_of(rs1))) |
    (!ResponderResolver(rs0, rs1, pk_dh(is0), kem_pk_of(is1)))
  )
`

func emitCascadeIKThreeStage(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := verifyCascadeIKContract(fam, false); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"h0", "ck0", "h", "k", "confirm", "ctx_handshake",
		"psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
		"PSK_HINT", "APP_PAYLOAD", "CPACE_ISK",
		"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1S1", "LBL_IK_F1B2", "LBL_IK_F1I", "LBL_IK_F1C",
		"LBL_IK_F2A", "LBL_MODE", "LBL_IK_F2PRE", "LBL_IK_F2S", "ROLE_R1", "LBL_IK_F2POST", "LBL_IK_F2C",
	}
	hdr := BuildHeader("CascadePQS v3 IK 3-stage correspondence model (suites 0x24/0x25)", fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(pvV3IKThreeStageTemplate, hdr), ir.ConstDecl(consts...), dc), nil
}

func emitCascadeIKPSKResolver(prog *ir.ProgramIR, _ ir.ScenarioSpec) (string, error) {
	fam, err := requireFamily(prog, "cascade_pqs")
	if err != nil {
		return "", err
	}
	if err := verifyCascadeIKContract(fam, true); err != nil {
		return "", err
	}
	dc, err := requireDomains(fam,
		"h0", "ck0", "h", "k", "confirm", "ctx_handshake",
		"psk_salt", "cpace", "sym", "cpace_ci", "cpace_ad", "tr_i2r", "tr_r2i",
	)
	if err != nil {
		return "", err
	}
	consts := []string{
		dc["h0"], dc["ck0"], dc["h"], dc["k"], dc["confirm"], dc["ctx_handshake"],
		dc["psk_salt"], dc["cpace"], dc["sym"], dc["cpace_ci"], dc["cpace_ad"], dc["tr_i2r"], dc["tr_r2i"],
		"HDR_IK", "CTX_APP", "MODE_PSK", "HINT_KNOWN", "HINT_UNKNOWN", "CPACE_ISK",
		"TAG_CK0", "TAG_PSK_EX", "TAG_CPACE", "TAG_SYM", "TAG_IK_ES", "TAG_IK_KSR",
		"TAG_IK_EE", "TAG_IK_SE", "TAG_IK_KE", "TAG_IK_KSI", "TAG_TR_I2R",
		"TAG_PROBE_I2R", "TAG_PROBE_R2I",
		"LBL_IK_F1A", "LBL_IK_F1O", "LBL_IK_F1B", "LBL_IK_F1I", "LBL_IK_F1C",
		"LBL_IK_F2A", "LBL_MODE", "LBL_IK_F2PRE", "LBL_IK_F2S", "LBL_IK_F2POST", "LBL_IK_F2C", "ROLE_R1",
	}
	hdr := BuildHeader("CascadePQS v3 IK PSKResolver ErrPSKNotFound fallback model", fam.GoFiles)
	return replacePQSCPaceDomains(fmt.Sprintf(pvV3IKPSKResolverTemplate, hdr), ir.ConstDecl(consts...), dc), nil
}
