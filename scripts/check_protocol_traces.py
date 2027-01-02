#!/usr/bin/env python3
"""Compare selected operations, labels and counters, not payloads or every branch.

Only bracketed IK flights, signed AuthBox streams, and SealBox PSK streams are
sampled. The unbracketed XX exchange bootstraps the archived resumption PSK
before the IK test starts.
"""

import argparse
import json
from pathlib import Path

from protocol_overlay import ROOT, replay

IK = 'cascade_v3_ik_3stage'
DIRECT = 'authbox_stream_direct_rekey'
DELEGATE = 'authbox_stream_delegate_rekey'
SEALBOX_STREAM = 'sealbox_stream'
MODELS = ROOT / 'verify/proverif/generated'


def ik_flight(step: int, sending: bool) -> list[str]:
    """Order of key derivation and use differs between sealing and opening."""
    events = []

    def mix(label):
        events.extend(['mix ' + label, 'extract'])

    def hash_label(label):
        events.append(f'hash {label} cascade.v3.h')

    def envelope(label):
        events.append(f'derive ik.{label} cascade.v3.k')
        if not sending:
            events.append('open')

    if step == 0:
        hash_label('ik.f1a')
        mix('es')
        envelope('f1o')
        hash_label('ik.f1b')
        mix('static 0')
        envelope('f1s1')
        hash_label('ik.f1b2')
        mix('static 1')
        envelope('f1i')
        if sending:
            events.extend(['seal'] * 3)
        hash_label('ik.f1c')
    else:
        hash_label('ik.f2a')
        hash_label('mode')
        for source in ('isk', 'ee', 'se'):
            mix(source)
        events.append('ephemeral PQ')
        mix('PQ 0')
        mix('PQ 1')
        mix('sym')
        envelope('f2pre')
        events.append('static PQ')
        mix('PQ 0')
        mix('PQ 1')
        hash_label('ik.f2s')
        events.append('confirm r1 cascade.v3.confirm')
        envelope('f2post')
        events.extend(['seal', 'seal'] if sending else ['verify r1'])
        hash_label('ik.f2c')
        events.append('split cascade.v3.tr.i2r cascade.v3.tr.r2i')
    return events


def stream_role(delegated: bool, sending: bool) -> list[str]:
    dom = 'gosuda.pqc.authstream.v3.'
    events = ['init gosuda.pqc.stream.init.v3', 'chain0 ' + dom + 'init']
    if delegated:
        frame = 'frame 3 0 0 false'
        events.extend(['delegate ' + dom + 'delegate', 'sign delegate ' + dom + 'delegate.sig', frame]
                      if sending else [frame, 'delegate ' + dom + 'delegate', 'verify delegate ' + dom + 'delegate.sig'])
        events.append('chain delegate ' + dom + 'chain')
    seq = int(delegated)
    for chunk in (0, 1):
        if chunk:
            events.append(f'frame 2 0 {seq + 1} true')
            events.append(f'rotate 0 {seq + 1} gosuda.pqc.stream.rekey.v3')
        frame = f'frame {chunk} {chunk} {0 if chunk else seq} false'
        if not sending:
            events.append(frame)
            if chunk:
                events.append('eof')
        events.append(f'digest {chunk} {chunk} ' + dom + 'chunk.msg')
        if sending:
            key = 'delegate' if delegated else 'direct'
            events.extend([f'sign {key} ' + dom + 'chunk.sig', frame])
        else:
            events.append('verify chunk ' + str(delegated).lower() + ' ' + dom + 'chunk.sig')
        events.append('chain chunk ' + dom + 'chain')
        if not sending:
            events.append(f'emit {chunk}')
    return events


def sealbox_stream_role(sending: bool) -> list[str]:
    events = [
        'ck0_psk gosuda.org/pqc/cascade/ck0-psk/v3',
        'psk_final gosuda.org/pqc/cascade/psk-final/v3',
        'stream_root gosuda.org/pqc/cascade/stream/v3',
        'init gosuda.pqc.stream.init.v3',
        'frame 0 0 0 false',
        'frame 2 0 1 true',
        'rotate 0 1 gosuda.pqc.stream.rekey.v3',
        'frame 1 1 0 false',
    ]
    if not sending:
        events.append('eof')
    return events


def read_traces(lines: list[str]) -> dict[str, list[list[str]]]:
    traces = {}
    active = None
    for line in lines:
        if line.startswith('PQC32:begin '):
            if active is not None:
                raise ValueError('nested trace')
            name = line.removeprefix('PQC32:begin ')
            active = []
        elif line == 'PQC32:end':
            if active is None:
                raise ValueError('unexpected trace end')
            traces.setdefault(name, []).append(active)
            active = None
        elif active is not None and line.startswith('PQC32:op '):
            active.append(line.removeprefix('PQC32:op '))
    if active is not None:
        raise ValueError('unfinished protocol trace')
    return traces


def compare(name: str, actual: list[str], expected: list[str]) -> None:
    if actual != expected:
        n = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                 min(len(actual), len(expected)))
        raise ValueError(f'{name}: operation {n + 1} mismatch, expected {expected[n:n + 1]} '
                         f'({len(actual)} operations, expected {len(expected)})')


def check_go(traces: dict[str, list[list[str]]]) -> None:
    def take(name, expected, count=1):
        runs = traces.pop(name, [])
        if len(runs) != count:
            raise ValueError(f'{name}: expected {count} runs, got {len(runs)}')
        for run in runs:
            compare(name, run, expected)

    for suite in (0x24, 0x25):
        for step in (0, 1):
            for direction in ('send', 'receive'):
                take(f'{suite} ik {step} {direction}', ik_flight(step, direction == 'send'))
            # Neither an incomplete outer envelope nor its payload may commit.
            read = ik_flight(step, False)
            take(f'{suite} reject {step}', read[:read.index('open') + 1])
    for suite in (0x44, 0x45):
        for mode in ('direct', 'delegate'):
            prefix = f'{suite} {mode} '
            take(prefix + 'send', stream_role(mode == 'delegate', True))
            read = stream_role(mode == 'delegate', False)
            take(prefix + 'receive', read, 2)  # current writer and archived writer
            take(prefix + 'reject', read[:read.index('frame 1 1 0 false')])
    for suite in (0x31, 0x32):
        prefix = f'{suite} sealbox_psk '
        take(prefix + 'send', sealbox_stream_role(True))
        read = sealbox_stream_role(False)
        take(prefix + 'receive', read)
        take(prefix + 'reject', read[:read.index('frame 1 1 0 false')])
    if traces:
        raise ValueError('unexpected protocol trace')


def main() -> None:
    from protocol_roles import check_roles

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out', type=Path)
    args = cli.parse_args()
    traces = read_traces(replay())
    check_go(traces.copy())
    roles = {
        IK: {'Initiator': ik_flight(0, True) + ik_flight(1, False),
             'Responder': ik_flight(0, False) + ik_flight(1, True)},
        DIRECT: {'Sender': stream_role(False, True), 'Recipient': stream_role(False, False)},
        DELEGATE: {'Sender': stream_role(True, True), 'Recipient': stream_role(True, False)},
        SEALBOX_STREAM: {'SenderPSK': sealbox_stream_role(True), 'RecipientPSK': sealbox_stream_role(False)},
    }
    for model, expected in roles.items():
        path = MODELS / (model + '.pv')
        actual = check_roles(path.read_text(encoding='utf-8'), model)
        for role, schedule in expected.items():
            compare(f'{model}/{role}', actual[role], schedule)
    if args.out:
        report = {'models': roles, 'executions': traces}
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'PASS: {sum(len(r) for r in roles.values())} model roles and {sum(map(len, traces.values()))} execution traces')


if __name__ == '__main__':
    main()
