#!/usr/bin/env python3
"""Check the common operations of two-stage Cascade models and Go executions."""

import argparse
import json
from pathlib import Path
import re

from check_protocol_traces import compare
from cv_handshake import handshake_roles
from cv_header import header_roles
from cv_inventory import EXPECTED, HEADER, inventory
from cv_replay import SUITES, capture, project
from protocol_overlay import ROOT

# Independent of both parser and replay. A mix denotes consumption of the
# corresponding KEM input, not the equivalence of two complete KDFs.
COMMON = {
    'xx': {
        'Initiator': 'mix:e open:f2 seal:f3a mix:sr seal:f3b open:f4 mix:si split accept',
        'Responder': 'mix:e seal:f2 open:f3a mix:sr open:f3b seal:f4 mix:si split finish confirmed',
    },
    'ik': {
        'Initiator': 'mix:sr seal:f1i mix:e open:f2pre mix:si split accept',
        'Responder': 'mix:sr open:f1i mix:e ready:f2pre mix:si split finish confirmed',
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
    'reordered': ['IK mixes DH-SE before F2PRE in Go, in the final derivation in the models',
                  'ready:f2pre compares key preparation; Go seals after mixing si, the model before'],
    'abstracted': ['classical and PQ reductions abstract opposite contributions',
                   'XX on 0x21 and 0x26 mixes CPace ISK in flight 2 and EE in flight 3; 0x22 mixes EE in flight 2',
                   'symbolic transcript tuples and key splits are not byte encodings',
                   'Go confirms the responder-side peer on authenticated traffic',
                   'fixed blocks and random nonces versus a 9-byte header and packet sequence',
                   'model nonce lookup precedes unmasking; Go checks the decoded sequence',
                   'one model epoch split represents both directional Go key schedules'],
}

# Model comments describe these labels but are not cryptographic operations.
# Check the Go constants against their YAML source separately from the roles.
DOMAINS = {
    'h0': 'H0', 'ck0': 'CK0', 'h': 'H', 'k': 'K', 'confirm': 'Confirm',
    'tr_i2r': 'TransportI2R', 'tr_r2i': 'TransportR2I',
    'hp_i2r': 'HPI2R', 'hp_r2i': 'HPR2I', 'ratchet_0': 'Ratchet0',
    'ratchet_hp_i2r': 'RatchetHPI2R', 'ratchet_hp_r2i': 'RatchetHPR2I',
    'ratchet_root': 'RatchetRoot',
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


def model_roles(files: dict[str, str]) -> dict:
    if files.keys() != EXPECTED.keys():
        raise ValueError('incomplete model set')
    result = {}
    for name, text in files.items():
        library, count = EXPECTED[name]
        pattern = name.removeprefix('cascade_v3_').split('_')[0]
        roles = header_roles(text) if name == HEADER else handshake_roles(text, pattern, library)
        if roles.keys() != COMMON[pattern].keys():
            raise ValueError(f'{name}: unexpected roles')
        for role, actual in roles.items():
            compare(f'{name}/{role}', actual, COMMON[pattern][role].split())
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
            run[pattern] = {'operations': groups[0], 'common': project(groups[0], pattern, suite)}
        header = datagrams[suite]
        if header.keys() != {'i2r', 'r2i'}:
            raise ValueError(f'{suite:02x}: expected both datagram directions')
        run['header'] = header
        for filename, model in models.items():
            pattern = model['pattern']
            actual = header.values() if pattern == 'header' else [run[pattern]['common']]
            for observed in actual:
                if observed.keys() != model['roles'].keys():
                    raise ValueError(f'{filename}: incomplete Go role set')
                for role, steps in model['roles'].items():
                    compare(f'{suite:02x}/{filename}/{role}', observed[role], steps)
        executions[f'0x{suite:02x}'] = run
    return executions


def main() -> None:
    from cv_datagrams import CHECKS, datagram_traces

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    domains = check_domains((ROOT / 'spec/protocol/cascade_pqs.yml').read_text(),
                            (ROOT / 'cascade/protocol_gen.go').read_text())
    models = model_roles(inventory())
    executions = match(models, capture(), datagram_traces())
    report = {'models': models, 'executions': executions, 'differences': DIFFERENCES,
              'go_domains': domains, 'datagram_checks': CHECKS}
    if args.out:
        args.out.write_text(json.dumps(report, sort_keys=True, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(models)} CryptoVerif models, 8 handshake roles and 4 header oracles '
          f'across {len(executions)} suites')


if __name__ == '__main__':
    main()
