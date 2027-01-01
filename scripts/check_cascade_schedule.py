#!/usr/bin/env python3
"""Compare archived Cascade executions with the expected KEM and transcript schedules."""

import argparse
import json
from pathlib import Path

from check_protocol_traces import compare, read_traces
from cv_replay import observed_handshake_sources, schedule
from protocol_overlay import ROOT, mark_sites, run_overlay

# Independent of the Go suite table and of the symbolic and computational models.
STAGES = {
    0x21: ('ML-KEM-1024',),
    0x22: ('ML-KEM-1024',),
    0x23: ('sntrup1277',),
    0x24: ('ML-KEM-1024', 'HQC-5'),
    0x25: ('sntrup1277', 'HQC-5'),
    0x26: ('ML-KEM-1024',),
}
HOOKS = {
    'cascade/handshake.go': {
        'dk, err := st.GenerateKey()': '"kem ephemeral-key", i, st.Name()',
        's, c, e := st.Encapsulate(pks[i])': '"kem seal", i, st.Name()',
        's, err := h.ephPQ[i].Decapsulate(ctBytes[off:end])': '"kem open-ephemeral", i, st.Name()',
    },
    'cascade/handshake_ik.go': {
        'ssSR1, ctSR1, err := h.suite.stages[0].Encapsulate(h.remoteStatic.stagePKs[0])':
            '"kem seal", 0, h.suite.stages[0].Name()',
        'ssSR2, ctSR2, err := h.suite.stages[1].Encapsulate(h.remoteStatic.stagePKs[1])':
            '"kem seal", 1, h.suite.stages[1].Name()',
    },
    'cascade/identity.go': {
        'return id.stageSKs[stageIdx].Decapsulate(ct)': '"kem open-static", stageIdx, id.suite.stages[stageIdx].Name()',
    },
}


def validate(traces):
    expected = {f'{suite} {pattern}' for suite in STAGES for pattern in ('xx', 'ik')}
    if traces.keys() != expected:
        raise ValueError('incomplete or unexpected Cascade profile set')
    rows = []
    for label in sorted(expected):
        sid, pattern = label.split()
        suite = int(sid)
        if len(traces[label]) != 1:
            raise ValueError(f'{label}: expected one exchange')
        events = traces[label][0]
        compare(label, events, schedule(pattern, suite != 0x22, kem_stages=STAGES[suite]))
        rows.append({'id': hex(suite), 'pattern': pattern, 'stages': STAGES[suite], 'operations': events})
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    sources = observed_handshake_sources()
    for path, hooks in HOOKS.items():
        src = sources[path] if path in sources else (ROOT / path).read_text()
        sources[path] = mark_sites(path, src, hooks, 'PQC32:op')
    lines = run_overlay(sources, 'scripts/testdata/protocol/cv_handshake_test.go', 'TestWireV3ArchivedCascade')
    rows = validate(read_traces(lines))
    args.out.write_text(json.dumps({'build': 'instrumented-archive', 'cases': rows}, indent=2) + '\n')
    print('Cascade schedules: 6 IDs, XX and resumed IK matched')


if __name__ == '__main__':
    main()
