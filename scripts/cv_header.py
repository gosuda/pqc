"""Extract the checked header steps from the generated CryptoVerif process."""

from cv_syntax import TOKEN, Reader, active

# These declarations give the checked process calls their meaning. Proof tactics
# and queries are not process steps and are checked by the proof runner instead.
_DECLARATIONS = """
param N_pkt0, N_pkt1, N_dec0, N_dec1.
type keyseed [large, fixed].
type pkey [bounded].
type skey [bounded].
type encapseed [large, fixed].
type kem_sec [large, fixed].
type kem_ct [bounded].
type encap_out [bounded].
type aead_key [large, fixed].
type hp_key [large, fixed].
type root_key [large, fixed].
type block_t [large, fixed].
type nonce [large, fixed].
type split3_t [fixed].
type split2_t [fixed].
type tup_ep0 [bounded].
type tup_ep1 [bounded].
type plaintext [fixed].
proba Penc_r.
proba Pkeycoll_r.
proba Pctxtcoll_r.
expand IND_CCA2_KEM(keyseed, pkey, skey, encapseed, kem_sec, kem_ct, encap_out,
    r_pkgen, r_skgen, r_encap, r_encap_r, r_pair, r_get_sec, r_get_ct, r_decap, r_injbot,
    Penc_r, Pkeycoll_r, Pctxtcoll_r).
proba Pprf_ep0.
expand PRF_1(root_key, bitstring, split3_t, hkdf_ep0, Pprf_ep0).
expand random_split_3(split3_t, aead_key, hp_key, root_key, tup_ep0, mk_ep0, split_ep0).
proba Pprf_ep1.
expand PRF_2(kem_sec, root_key, bitstring, split2_t, hkdf_ep1, Pprf_ep1).
expand random_split_2(split2_t, aead_key, hp_key, tup_ep1, mk_ep1, split_ep1).
proba Pprp.
expand PRP_cipher(hp_key, block_t, prp_enc, prp_dec, Pprp).
expand Xor(block_t, xor_blk, zero_blk).
proba Paead_enc.
proba Paead_ctxt.
expand AEAD_INDdollar_CPA_nonce(aead_key, bitstring, block_t, bitstring, nonce, block_t,
    aead_enc, aead_dec, aead_injbot, Z_aead, enc_len, truncate, Paead_enc, Paead_ctxt).
letfun sample16(c: block_t) = c.
fun pt2bs(plaintext): bitstring [data].
fun aad_frame(bitstring, block_t, bitstring): bitstring [data].
const Z_pt: bitstring.
equation forall x: plaintext; Z_aead(pt2bs(x)) = Z_pt.
equation forall s: block_t; truncate(s, enc_len(Z_pt)) = s.
const EP0, EP1, LBL_SPLIT0, LBL_RATCHET1: bitstring.
table recv_seen0(nonce).
table recv_seen1(nonce).
event SendEpoch0(nonce, block_t, bitstring, plaintext).
event RecvEpoch0(nonce, block_t, bitstring, plaintext).
event SendEpoch1(nonce, block_t, bitstring, plaintext).
event RecvEpoch1(nonce, block_t, bitstring, plaintext).
"""


class _Process(Reader):

    def steps(self, *operations: tuple[str, ...]) -> list[str]:
        common: list[str] = []
        for statement, *steps in operations:
            self.take(statement)
            common.extend(steps)
        return common


def _seal(process: _Process, epoch: int) -> list[str]:
    s = '1' if epoch else ''
    arg = '_1' if epoch else ''
    message = 'm1_sel' if epoch else 'm'
    process.scope = f'O_seal{epoch}'
    return process.steps(
        (f'(foreach i{s} <= N_pkt{epoch} do',),
        (f'O_seal{epoch}(hdr0{arg}: block_t, hdr1{arg}: block_t, uaad{s}: bitstring, '
         f'm0{arg}: plaintext, m1{arg}: plaintext) :=',),
        (f'n{s} <-R nonce;',),
        (f'let hdr_plain{s} = if b_hdr{epoch} then hdr0{arg} else hdr1{arg} in',),
        (f'let {message} = if b_ep{epoch} then m0{arg} else m1{arg} in',),
        (f'event SendEpoch{epoch}(n{s}, hdr_plain{s}, uaad{s}, {message});',),
        (f'let ct{s} = aead_enc(pt2bs({message}), aad_frame(EP{epoch}, hdr_plain{s}, uaad{s}), '
         f'k_seg{epoch}, n{s}) in', 'aad', 'seal'),
        (f'let mask{s} = prp_enc(sample16(ct{s}), k_hp{epoch}) in',),
        (f'let hdr_wire{s} = xor_blk(hdr_plain{s}, mask{s}) in', 'mask'),
        (f'return(n{s}, hdr_wire{s}, ct{s}))',),
    )


def _open(process: _Process, epoch: int) -> list[str]:
    s = '1' if epoch else ''
    message = 'm1_out' if epoch else 'm'
    process.scope = f'O_open{epoch}'
    return process.steps(
        (f'(foreach j{s} <= N_dec{epoch} do',),
        (f'O_open{epoch}(nd{s}: nonce, hdr_wire{s}: block_t, ct{s}: block_t, uaad{s}: bitstring) :=',),
        (f'get recv_seen{epoch}(=nd{s}) in yield else',),
        (f'let mask{s} = prp_enc(sample16(ct{s}), k_hp{epoch}) in',),
        (f'let hdr_plain{s} = xor_blk(hdr_wire{s}, mask{s}) in', 'unmask'),
        (f'let aead_injbot(pt2bs({message})) = aead_dec(ct{s}, aad_frame(EP{epoch}, hdr_plain{s}, uaad{s}), '
         f'k_seg{epoch}, nd{s}) in', 'aad', 'open'),
        (f'insert recv_seen{epoch}(nd{s});', 'commit'),
        (f'event RecvEpoch{epoch}(nd{s}, hdr_plain{s}, uaad{s}, {message});',),
        ('return())',),
    )


def header_roles(text: str) -> dict[str, list[str]]:
    """Return ordered common steps after validating every active header oracle."""
    tokens = TOKEN.findall(active(text))
    if tokens.count('process') != 1:
        raise ValueError('header model must have one process')
    boundary = tokens.index('process')
    if tokens[:2] != ['proof', '{'] or '}' not in tokens[2:boundary]:
        raise ValueError('header model is missing its proof block')
    declarations = tokens.index('}', 2, boundary) + 1
    expected = TOKEN.findall(_DECLARATIONS)
    query_start = declarations + len(expected)
    if query_start > boundary or tokens[declarations:query_start] != expected:
        raise ValueError('header model declarations differ')
    # Leave query bodies to the proof runner, but reject extra active declarations.
    start = True
    for token in tokens[query_start:boundary]:
        if start and token != 'query':
            raise ValueError('header model has an unexpected declaration before process')
        start = token == '.'
    if not start or ':=' in tokens[:boundary]:
        raise ValueError('header model has unexpected syntax before process')

    process = _Process(tokens, boundary + 1, 'Ostart')
    process.take('Ostart() := ck_init <-R root_key;')
    process.take('let mk_ep0(k_seg0, k_hp0, r_root0) = split_ep0(hkdf_ep0(ck_init, LBL_SPLIT0)) in')
    process.take('b_ep0 <-R bool; b_hdr0 <-R bool; b_ep1 <-R bool; b_hdr1 <-R bool;')
    process.take('r_seed <-R keyseed; let ek_r = r_pkgen(r_seed) in')
    process.take('r_es <-R encapseed; let r_pair(ss_r, ct_r) = r_encap_r(ek_r, r_es) in')
    process.take('let mk_ep1(k_seg1, k_hp1) = split_ep1(hkdf_ep1(ss_r, r_root0, LBL_RATCHET1)) in')
    process.take('return(ek_r, ct_r); (')
    roles = {'O_seal0': _seal(process, 0)}
    process.take('|')
    roles['O_open0'] = _open(process, 0)
    process.scope = 'O_leak_ep0'
    process.take('| (O_leak_ep0() := return(r_root0)) |')
    roles['O_seal1'] = _seal(process, 1)
    process.take('|')
    roles['O_open1'] = _open(process, 1)
    process.take(')')
    if process.pos != len(process.tokens):
        raise ValueError('header model has unexpected tokens after its oracles')
    return roles


def header_oracles(text: str) -> dict[str, str]:
    """Return the validated body KDF/PRP oracle symbols for header masking and ratcheting."""
    header_roles(text)
    tokens = TOKEN.findall(active(text))
    expected = {
        'epoch0_split': 'hkdf_ep0',
        'epoch1_ratchet': 'hkdf_ep1',
        'header_mask_prp': 'prp_enc',
    }
    for phase, sym in expected.items():
        if sym not in tokens:
            raise ValueError(f'missing header oracle symbol {sym} for {phase}')
    if len(set(expected.values())) != len(expected):
        raise ValueError('duplicate header oracle symbol')
    return expected
