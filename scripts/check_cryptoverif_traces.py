#!/usr/bin/env python3
"""Check the common operations of two-stage Cascade models and Go executions."""

import argparse
import json
from pathlib import Path
import re

from check_protocol_traces import compare
from cv_handshake import handshake_oracles, handshake_roles
from cv_header import header_oracles, header_roles
from cv_inventory import EXPECTED, HEADER, inventory
from cv_replay import SUITES, capture, project
from protocol_overlay import ROOT

# Independent of both parser and replay. A mix denotes consumption of the
# corresponding KEM or DH input, not the equivalence of two complete KDFs.
COMMON = {
    'xx': {
        'Initiator': 'mix:e open:f2 seal:f3a mix:sr seal:f3b open:f4 mix:si split accept',
        'Responder': 'mix:e seal:f2 open:f3a mix:sr open:f3b seal:f4 mix:si split finish confirmed',
    },
    'ik_default': {
        'Initiator': 'mix:sr seal:f1i mix:e mix:se open:f2pre split accept',
        'Responder': 'mix:sr open:f1i mix:e mix:se seal:f2pre split finish confirmed',
    },
    'ik_pq': {
        'Initiator': 'mix:sr seal:f1i mix:e open:f2pre mix:si split accept',
        'Responder': 'mix:sr open:f1i mix:e mix:si seal:f2pre split finish confirmed',
    },
    'header': {
        'O_seal0': 'aad seal mask', 'O_seal1': 'aad seal mask',
        'O_open0': 'unmask aad open commit', 'O_open1': 'unmask aad open commit',
    },
}

DIFFERENCES = {
    'model-only': ['N_TR_CONF is a separate confirmation ciphertext',
                   'FS, KCI and O_leak_ep0 are not replayed'],
    'go-only': ['IK F1O and F2POST', 'handshake confirmation tags',
                'candidate receive slots and pending epoch promotion'],
    'reordered': [],
    'abstracted': ['classical and PQ reductions abstract opposite contributions',
                   'XX on 0x21 and 0x26 mixes CPace ISK in flight 2 and EE in flight 3; 0x22 mixes EE in flight 2',
                   'symbolic transcript tuples and key splits are not byte encodings',
                   'Go confirms the responder-side peer on authenticated traffic',
                   'fixed blocks and random nonces versus a 9-byte header and packet sequence',
                   'model nonce lookup precedes unmasking; Go checks the decoded sequence',
                   'one model epoch split represents both directional Go key schedules'],
}

CV_DIFF_DEVIATION_IDS = {
    ('model-only', 'N_TR_CONF is a separate confirmation ciphertext'): 'cv.diff.model_only.n_tr_conf',
    ('model-only', 'FS, KCI and O_leak_ep0 are not replayed'): 'cv.diff.model_only.subexperiments_not_replayed',
    ('go-only', 'IK F1O and F2POST'): 'cv.diff.go_only.ik_f1o_f2post',
    ('go-only', 'handshake confirmation tags'): 'cv.diff.go_only.confirm_tags',
    ('go-only', 'candidate receive slots and pending epoch promotion'): 'cv.diff.go_only.recv_slots_promotion',
    ('abstracted', 'classical and PQ reductions abstract opposite contributions'): 'cv.diff.abstracted.dual_reductions',
    ('abstracted', 'XX on 0x21 and 0x26 mixes CPace ISK in flight 2 and EE in flight 3; 0x22 mixes EE in flight 2'): 'cv.diff.abstracted.xx_cpace_ee',
    ('abstracted', 'symbolic transcript tuples and key splits are not byte encodings'): 'cv.diff.abstracted.symbolic_tuples',
    ('abstracted', 'Go confirms the responder-side peer on authenticated traffic'): 'cv.diff.abstracted.responder_confirmation',
    ('abstracted', 'fixed blocks and random nonces versus a 9-byte header and packet sequence'): 'cv.diff.abstracted.header_blocks_vs_9b',
    ('abstracted', 'model nonce lookup precedes unmasking; Go checks the decoded sequence'): 'cv.diff.abstracted.nonce_lookup_before_unmask',
    ('abstracted', 'one model epoch split represents both directional Go key schedules'): 'cv.diff.abstracted.single_epoch_split',
}

# Model comments describe these labels; check Go constants against YAML,
# check each .ocv Bound domains comment against Go, and check body oracle
# distinctness separately.
DOMAINS = {
    'h0': 'H0', 'ck0': 'CK0', 'h': 'H', 'k': 'K', 'confirm': 'Confirm',
    'tr_i2r': 'TransportI2R', 'tr_r2i': 'TransportR2I',
    'hp_i2r': 'HPI2R', 'hp_r2i': 'HPR2I', 'ratchet_0': 'Ratchet0',
    'ratchet_hp_i2r': 'RatchetHPI2R', 'ratchet_hp_r2i': 'RatchetHPR2I',
    'ratchet_root': 'RatchetRoot',
}

HANDSHAKE_DOMAIN_KEYS = ('h0', 'ck0', 'k', 'confirm', 'tr_i2r', 'tr_r2i')
HEADER_DOMAIN_KEYS = ('hp_i2r', 'hp_r2i', 'ratchet_0', 'ratchet_hp_i2r', 'ratchet_root')
BOUND_DOMAINS_RE = re.compile(r'\(\*\s*Bound domains:\s*([^\n*]+?)\s*\*\)')

_XX_PQ = 'cascade_v3_xx_pq_sound.ocv'
_XX_CL = 'cascade_v3_xx_classical_sound.ocv'
_IK_PQ = 'cascade_v3_ik_pq_sound.ocv'
_IK_CL = 'cascade_v3_ik_classical_sound.ocv'

# Exhaustive mapping from go2pv ssa-schedule.json Cascade roles and domains to
# either verified CryptoVerif body oracle symbols or layer=="L6" deviation IDs.
SSA_TO_CV_PROJECTION = {
    'cascade_pqs': {
        'roles': {
            'common_init_transcript': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr'), (_XX_CL, 'e'), (_IK_CL, 'sr')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'common_mix_hash': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'common_derive_key_iv': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'e'), (_IK_CL, 'f2pre')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'common_confirm_tag': {'oracles': [], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'common_split_keys': {'oracles': [(_XX_PQ, 'split'), (_IK_PQ, 'split'), (_XX_CL, 'split'), (_IK_CL, 'split'), (HEADER, 'epoch0_split')], 'deviations': ['cv.diff.abstracted.single_epoch_split']},
            'common_hs_seal': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'common_hs_open': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'common_cpace_isk': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'common_derive_psk': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'e')], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'common_derive_id': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'common_mix_pqss': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.dual_reductions']},
            'common_dh_static0': {'oracles': [(_XX_CL, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.diff.abstracted.dual_reductions']},
            'common_decaps_static': {'oracles': [(_XX_PQ, 'sr'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.dual_reductions']},
            'xx_write_f1': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': []},
            'xx_gen_f1_s0': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'xx_read_f1': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': []},
            'xx_write_f2': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': ['cv.diff.abstracted.xx_cpace_ee']},
            'xx_cpace_f2': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'xx_mix_f2': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': ['cv.diff.abstracted.dual_reductions', 'cv.diff.abstracted.xx_cpace_ee']},
            'xx_seal_f2': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'xx_process_f2': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': ['cv.diff.abstracted.xx_cpace_ee']},
            'xx_open_f2': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'xx_write_f3': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': []},
            'xx_build_f3a': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': []},
            'xx_mix_f3_client': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': ['cv.diff.abstracted.dual_reductions', 'cv.diff.abstracted.xx_cpace_ee']},
            'xx_seal_f3b': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'xx_read_f3': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': []},
            'xx_open_f3a': {'oracles': [(_XX_PQ, 'e'), (_XX_CL, 'e')], 'deviations': []},
            'xx_mix_f3_server': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': ['cv.diff.abstracted.dual_reductions', 'cv.diff.abstracted.xx_cpace_ee']},
            'xx_open_f3b': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'xx_write_f4': {'oracles': [(_XX_PQ, 'si'), (_XX_CL, 'si')], 'deviations': []},
            'xx_seal_f4': {'oracles': [(_XX_PQ, 'sr'), (_XX_CL, 'sr')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'xx_process_f4': {'oracles': [(_XX_PQ, 'si'), (_XX_CL, 'si')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'xx_finalize': {'oracles': [(_XX_PQ, 'si'), (_XX_PQ, 'split'), (_XX_CL, 'si'), (_XX_CL, 'split')], 'deviations': ['cv.diff.abstracted.dual_reductions']},
            'ik_write_f1': {'oracles': [(_IK_PQ, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post']},
            'ik_seal_f1_layers': {'oracles': [(_IK_PQ, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post', 'cv.scope.cascade_3stage_out_of_scope']},
            'ik_seal_f1_inner': {'oracles': [(_IK_PQ, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.scope.cascade_3stage_out_of_scope']},
            'ik_open_f1_layers': {'oracles': [(_IK_PQ, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post']},
            'ik_open_f1_outer': {'oracles': [(_IK_PQ, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post', 'cv.scope.cascade_3stage_out_of_scope']},
            'ik_open_f1_inner': {'oracles': [(_IK_PQ, 'sr'), (_IK_CL, 'sr')], 'deviations': ['cv.scope.cascade_3stage_out_of_scope']},
            'ik_resolve_psk': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'ik_write_f2': {'oracles': [(_IK_PQ, 'e'), (_IK_CL, 'e')], 'deviations': []},
            'ik_stage0_server': {'oracles': [(_IK_CL, 'e'), (_IK_CL, 'se')], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'ik_cpace_f2': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'ik_stage0_client': {'oracles': [(_IK_CL, 'e'), (_IK_CL, 'se')], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'ik_mix_f2_pre': {'oracles': [(_IK_PQ, 'e'), (_IK_CL, 'e'), (_IK_CL, 'se')], 'deviations': ['cv.diff.abstracted.dual_reductions']},
            'ik_seal_f2_layers': {'oracles': [(_IK_PQ, 'si'), (_IK_PQ, 'split'), (_IK_CL, 'f2pre'), (_IK_CL, 'split')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post', 'cv.diff.go_only.confirm_tags']},
            'ik_process_f2': {'oracles': [(_IK_PQ, 'e'), (_IK_CL, 'e')], 'deviations': []},
            'ik_open_f2_layers': {'oracles': [(_IK_PQ, 'si'), (_IK_CL, 'f2pre')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post']},
            'ik_open_f2_inner': {'oracles': [(_IK_PQ, 'split'), (_IK_CL, 'split')], 'deviations': ['cv.diff.go_only.ik_f1o_f2post', 'cv.diff.go_only.confirm_tags']},
            'ik_finalize_split': {'oracles': [(_IK_PQ, 'split'), (_IK_CL, 'split')], 'deviations': []},
            'ratchet_hash': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'ratchet_rk': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.diff.abstracted.single_epoch_split']},
            'ratchet_keys': {'oracles': [(HEADER, 'epoch1_ratchet'), (HEADER, 'header_mask_prp')], 'deviations': ['cv.diff.abstracted.single_epoch_split', 'cv.trust.header_mask_prp_vs_aes_ctr']},
            'ratchet_verify_resp': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'header_mask_datagram': {'oracles': [(HEADER, 'header_mask_prp')], 'deviations': ['cv.trust.header_mask_prp_vs_aes_ctr']},
            'header_build_aad': {'oracles': [(HEADER, 'header_mask_prp')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'datagram_segment': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
        },
        'domains': {
            'h0': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr'), (_XX_CL, 'e'), (_IK_CL, 'sr')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'ck0': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr'), (_XX_CL, 'e'), (_IK_CL, 'sr')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'h': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'k': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'e'), (_IK_CL, 'f2pre')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'confirm': {'oracles': [], 'deviations': ['cv.diff.go_only.confirm_tags', 'cv.trust.comment_vs_oracle_boundary']},
            'tr_i2r': {'oracles': [(_XX_PQ, 'split'), (_IK_PQ, 'split'), (_XX_CL, 'split'), (_IK_CL, 'split')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'tr_r2i': {'oracles': [(_XX_PQ, 'split'), (_IK_PQ, 'split'), (_XX_CL, 'split'), (_IK_CL, 'split')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'hp_i2r': {'oracles': [(HEADER, 'epoch0_split'), (HEADER, 'header_mask_prp')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'hp_r2i': {'oracles': [(HEADER, 'epoch0_split'), (HEADER, 'header_mask_prp')], 'deviations': ['cv.diff.abstracted.single_epoch_split', 'cv.trust.comment_vs_oracle_boundary']},
            'ratchet_0': {'oracles': [(HEADER, 'epoch0_split')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'ratchet_hp_i2r': {'oracles': [(HEADER, 'epoch1_ratchet'), (HEADER, 'header_mask_prp')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'ratchet_hp_r2i': {'oracles': [(HEADER, 'epoch1_ratchet'), (HEADER, 'header_mask_prp')], 'deviations': ['cv.diff.abstracted.single_epoch_split']},
            'ratchet_root': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.trust.comment_vs_oracle_boundary']},
            'ratchet_c_i2r': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.diff.abstracted.single_epoch_split']},
            'ratchet_c_r2i': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.diff.abstracted.single_epoch_split']},
            'ratchet_h': {'oracles': [(HEADER, 'epoch1_ratchet')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'ratchet_confirm': {'oracles': [], 'deviations': ['cv.diff.go_only.confirm_tags']},
            'ctx_handshake': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'sr')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'psk_salt': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'e')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'sym': {'oracles': [(_XX_PQ, 'e'), (_IK_PQ, 'e')], 'deviations': ['cv.diff.abstracted.symbolic_tuples']},
            'cpace': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'cpace_ad': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'cpace_ci': {'oracles': [], 'deviations': ['cv.scope.cpace_pake_out_of_scope']},
            'psk_next': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'psk_id': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'id': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'seg_k': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'seg_iv': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'seg_nxt': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
        },
    },
    'cascade_stream': {
        'roles': {
            'stream_seal_frame': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'stream_read_frame': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'stream_process_frame': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'stream_advance_seg': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'stream_build_aad': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'stream_segment_mat': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
        },
        'domains': {
            'seg_k': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'seg_iv': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
            'seg_nxt': {'oracles': [], 'deviations': ['cv.scope.cascade_stream_and_resolver_out_of_scope']},
        },
    },
}


def check_domains(spec: str, source: str) -> dict[str, str]:
    section = spec.split('\ndomains:\n', 1)[-1].split('\nstages:', 1)[0]
    checked = {}
    for field, suffix in DOMAINS.items():
        values = re.findall(rf'^  {field}: (\S+)$', section, re.M)
        go = re.findall(rf'^\s*domainPQS{suffix}\s*=\s*"([^"]+)"$', source, re.M)
        if len(values) != 1 or values != go or values[0] in checked.values():
            raise ValueError(f'invalid Cascade domain binding: {field}')
        checked[field] = values[0]
    return checked


def check_model_domain_comments(files: dict[str, str], go_domains: dict[str, str]) -> dict[str, dict[str, str]]:
    if files.keys() != EXPECTED.keys():
        raise ValueError('incomplete model set for domain comment check')
    bound: dict[str, dict[str, str]] = {}
    for name, text in files.items():
        matches = BOUND_DOMAINS_RE.findall(text)
        if len(matches) != 1:
            raise ValueError(f'{name}: expected exactly one Bound domains comment, found {len(matches)}')
        parsed: dict[str, str] = {}
        for item in matches[0].split():
            if '=' not in item:
                raise ValueError(f'{name}: malformed Bound domains token {item!r}')
            k, v = item.split('=', 1)
            if not k or not v or k in parsed:
                raise ValueError(f'{name}: invalid or duplicate Bound domains key {k!r}')
            parsed[k] = v
        want_keys = HEADER_DOMAIN_KEYS if name == HEADER else HANDSHAKE_DOMAIN_KEYS
        if tuple(parsed.keys()) != want_keys:
            raise ValueError(f'{name}: Bound domains keys {tuple(parsed.keys())} != {want_keys}')
        for k, v in parsed.items():
            if go_domains.get(k) != v:
                raise ValueError(f'{name}: Bound domain {k}={v!r} does not match Go domain {go_domains.get(k)!r}')
        bound[name] = parsed
    return bound


def check_oracle_distinctness(files: dict[str, str]) -> dict[str, dict[str, str]]:
    if files.keys() != EXPECTED.keys():
        raise ValueError('incomplete model set for oracle check')
    result: dict[str, dict[str, str]] = {}
    for name, text in files.items():
        library, _ = EXPECTED[name]
        pattern = name.removeprefix('cascade_v3_').split('_')[0]
        oracles = header_oracles(text) if name == HEADER else handshake_oracles(text, pattern, library)
        if len(set(oracles.values())) != len(oracles):
            raise ValueError(f'{name}: colliding body oracle symbols {oracles}')
        result[name] = oracles
    return result


EXPECTED_CV_SCHEDULE_SUBSEQ = {
    'xx_steps': [
        'mix_hash:xx.f1',
        'mix_hash:xx.f2a',
        'mix_hash:mode',
        'mix_hash:xx.f2c',
        'derive_key_iv:xx.f2',
        'guard:verifyConfirmTag',
        'mix_hash:xx.f3a',
        'mix_hash:xx.f3b',
        'derive_key_iv:xx.f3a',
        'derive_key_iv:xx.f3b',
        'guard:canDecapsXXStaticCore',
        'mix_hash:xx.f4',
        'split_transport',
    ],
    'ik_steps': [
        'mix_hash:ik.f1a',
        'derive_key_iv:ik.f1o',
        'mix_hash:ik.f1b',
        'mix_hash:ik.f1c',
        'guard:ErrPSKNotFound',
        'mix_hash:ik.f2a',
        'mix_hash:mode',
        'derive_key_iv:ik.f2pre',
        'mix_hash:ik.f2s',
        'mix_hash:ik.f2c',
        'split_transport',
    ],
    'ratchet_steps': [
        'hash:cascade.v3.ratchet.h',
        'hash:cascade.v3.ratchet.confirm',
        'hkdf_expand:cascade.v3.r.c.i2r',
        'hkdf_expand:cascade.v3.r.hp.i2r',
        'hkdf_expand:cascade.v3.r.root',
        'guard:verifyConfirmTag',
    ],
    'header_steps': [
        'aead_seal',
        'assign:buildDatagramAAD',
    ],
    'datagram_steps': [
        'hkdf_expand:cascade.v3.seg.k',
        'hkdf_expand:cascade.v3.seg.iv',
        'hkdf_expand:cascade.v3.seg.nxt',
    ],
}

EXPECTED_ROLE_STEP_OPS = {
    'ik_mix_f2_pre': ['mix_key', 'mix_dh', 'mix_dh', 'mix_key', 'mix_key'],
    'xx_mix_f2': ['mix_key', 'mix_dh', 'mix_key', 'mix_key'],
    'xx_finalize': ['mix_dh', 'mix_key', 'split_transport'],
}


def _check_ordered_subseq(label: str, actual: list[str], required: list[str]) -> None:
    cursor = 0
    for want in required:
        try:
            idx = actual.index(want, cursor)
        except ValueError as exc:
            raise ValueError(
                f'{label}: missing ordered SSA step {want!r} at or after index {cursor} (actual={actual})'
            ) from exc
        cursor = idx + 1


def check_ssa_projection(
    schedule_data: dict,
    oracles: dict[str, dict[str, str]],
    deviations_data: dict,
    go_domains: dict[str, str] | None = None,
) -> dict[str, dict[str, int]]:
    l6_ids = {
        e['id']
        for e in deviations_data.get('entries', [])
        if e.get('layer') == 'L6'
    }
    families = schedule_data.get('families', {})
    cv_sched = schedule_data.get('cascade_cv_schedule')
    if not isinstance(cv_sched, dict):
        raise ValueError('ssa-schedule.json missing cascade_cv_schedule projection')
    want_sched_keys = {'domains', *EXPECTED_CV_SCHEDULE_SUBSEQ.keys()}
    if set(cv_sched.keys()) != want_sched_keys:
        raise ValueError(f'cascade_cv_schedule keys {sorted(cv_sched.keys())} != {sorted(want_sched_keys)}')
    for section, required in EXPECTED_CV_SCHEDULE_SUBSEQ.items():
        actual_steps = cv_sched.get(section)
        if not isinstance(actual_steps, list) or not actual_steps:
            raise ValueError(f'cascade_cv_schedule.{section} must be a non-empty step list')
        _check_ordered_subseq(f'cascade_cv_schedule.{section}', actual_steps, required)

    summary: dict[str, dict[str, int]] = {}
    for fam_name, spec in SSA_TO_CV_PROJECTION.items():
        if fam_name not in families:
            raise ValueError(f'ssa-schedule.json missing expected family {fam_name}')
        fam = families[fam_name]
        roles_by_name = {r['name']: r for r in fam.get('roles', [])}
        actual_roles = set(roles_by_name.keys())
        actual_domains = set(fam.get('domains', {}).keys())
        mapped_roles = set(spec['roles'].keys())
        mapped_domains = set(spec['domains'].keys())
        if actual_roles != mapped_roles:
            raise ValueError(
                f'{fam_name}: SSA roles mismatch projection: '
                f'unmapped={sorted(actual_roles - mapped_roles)} stale={sorted(mapped_roles - actual_roles)}'
            )
        if actual_domains != mapped_domains:
            raise ValueError(
                f'{fam_name}: SSA domains mismatch projection: '
                f'unmapped={sorted(actual_domains - mapped_domains)} stale={sorted(mapped_domains - actual_domains)}'
            )
        step_total = 0
        for rname, rdata in roles_by_name.items():
            rsteps = rdata.get('steps')
            if not isinstance(rsteps, list) or not rsteps:
                raise ValueError(f'{fam_name}.{rname}: missing or empty extracted SSA steps')
            step_total += len(rsteps)
            if fam_name == 'cascade_pqs' and rname in EXPECTED_ROLE_STEP_OPS:
                ops = [s.get('op', '') for s in rsteps if s.get('op') != 'assign']
                if ops != EXPECTED_ROLE_STEP_OPS[rname]:
                    raise ValueError(
                        f'{fam_name}.{rname}: SSA step op sequence {ops} != {EXPECTED_ROLE_STEP_OPS[rname]}'
                    )
        if fam_name == 'cascade_pqs':
            if cv_sched['domains'] != fam.get('domains'):
                raise ValueError('cascade_cv_schedule.domains differs from families.cascade_pqs.domains')
            if go_domains is not None:
                for k, v in go_domains.items():
                    if cv_sched['domains'].get(k) != v:
                        raise ValueError(f'cascade_cv_schedule.domains[{k!r}]={cv_sched["domains"].get(k)!r} != {v!r}')
        for kind_name, table in (('role', spec['roles']), ('domain', spec['domains'])):
            for item_name, entry in table.items():
                ora_refs = entry['oracles']
                dev_refs = entry['deviations']
                if not ora_refs and not dev_refs:
                    raise ValueError(f'{fam_name}.{kind_name}.{item_name}: must map to an oracle or L6 deviation')
                for model_name, phase in ora_refs:
                    if model_name not in oracles or phase not in oracles[model_name]:
                        raise ValueError(f'{fam_name}.{kind_name}.{item_name}: unknown oracle ({model_name}, {phase})')
                for dev_id in dev_refs:
                    if dev_id not in l6_ids:
                        raise ValueError(f'{fam_name}.{kind_name}.{item_name}: unknown or non-L6 deviation {dev_id}')
        summary[fam_name] = {'roles': len(actual_roles), 'domains': len(actual_domains), 'steps': step_total}
    return summary


def _common_key(pattern: str, library: str) -> str:
    return f'ik_{library}' if pattern == 'ik' else pattern


def model_roles(files: dict[str, str]) -> dict:
    if files.keys() != EXPECTED.keys():
        raise ValueError('incomplete model set')
    result = {}
    for name, text in files.items():
        library, count = EXPECTED[name]
        pattern = name.removeprefix('cascade_v3_').split('_')[0]
        roles = header_roles(text) if name == HEADER else handshake_roles(text, pattern, library)
        key = _common_key(pattern, library)
        if roles.keys() != COMMON[key].keys():
            raise ValueError(f'{name}: unexpected roles')
        for role, actual in roles.items():
            compare(f'{name}/{role}', actual, COMMON[key][role].split())
        result[name] = {'library': library, 'queries': count, 'pattern': pattern, 'roles': roles}
    return result


def match(models: dict, flights: dict, datagrams: dict) -> dict:
    if models.keys() != EXPECTED.keys() or sum(m['queries'] for m in models.values()) != 30:
        raise ValueError('expected five models and 30 queries')
    wanted = {f'{suite} {pattern}' for suite in SUITES for pattern in ('xx', 'ik')}
    if flights.keys() != wanted or datagrams.keys() != set(SUITES):
        raise ValueError('unexpected suite or missing execution')
    executions = {}
    for suite in SUITES:
        run = {}
        for pattern in ('xx', 'ik'):
            groups = flights[f'{suite} {pattern}']
            if len(groups) != 1:
                raise ValueError(f'{suite:02x}/{pattern}: expected one exchange')
            if pattern == 'ik':
                run[pattern] = {
                    'operations': groups[0],
                    'common': {
                        'default': project(groups[0], pattern, suite, 'default'),
                        'pq': project(groups[0], pattern, suite, 'pq'),
                    },
                }
            else:
                run[pattern] = {'operations': groups[0], 'common': project(groups[0], pattern, suite)}
        header = datagrams[suite]
        if header.keys() != {'i2r', 'r2i'}:
            raise ValueError(f'{suite:02x}: expected both datagram directions')
        run['header'] = header
        for filename, model in models.items():
            pattern = model['pattern']
            if pattern == 'header':
                actual = header.values()
            elif pattern == 'ik':
                actual = [run['ik']['common'][model['library']]]
            else:
                actual = [run[pattern]['common']]
            for observed in actual:
                if observed.keys() != model['roles'].keys():
                    raise ValueError(f'{filename}: incomplete Go role set')
                for role, steps in model['roles'].items():
                    compare(f'{suite:02x}/{filename}/{role}', observed[role], steps)
        executions[f'0x{suite:02x}'] = run
    return executions


def main() -> None:
    from check_deviations import check_deviations
    from cv_datagrams import CHECKS, datagram_traces

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    check_deviations(ROOT)
    domains = check_domains((ROOT / 'spec/protocol/cascade_pqs.yml').read_text(encoding='utf-8'),
                            (ROOT / 'cascade/protocol_gen.go').read_text(encoding='utf-8'))
    files = inventory()
    model_domains = check_model_domain_comments(files, domains)
    oracles = check_oracle_distinctness(files)
    schedule_data = json.loads((ROOT / 'verify/proverif/generated/ssa-schedule.json').read_text(encoding='utf-8'))
    deviations_data = json.loads((ROOT / 'verify/deviations.json').read_text(encoding='utf-8'))
    ssa_projection = check_ssa_projection(schedule_data, oracles, deviations_data, go_domains=domains)
    models = model_roles(files)
    executions = match(models, capture(), datagram_traces())
    report = {
        'models': models,
        'executions': executions,
        'differences': DIFFERENCES,
        'go_domains': domains,
        'model_domains': model_domains,
        'body_oracles': oracles,
        'ssa_projection': ssa_projection,
        'datagram_checks': CHECKS,
    }
    if args.out:
        args.out.write_text(json.dumps(report, sort_keys=True, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(models)} CryptoVerif models, 8 handshake roles and 4 header oracles '
          f'across {len(executions)} suites (SSA projection + body oracle distinctness verified)')


if __name__ == '__main__':
    main()
