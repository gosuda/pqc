#!/usr/bin/env python3
"""Schedule key destruction at both sides of the SecretBox snapshot boundary."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

from protocol_overlay import ROOT, replace_once


def main():
    key = ROOT / 'secretbox/secretbox.go'
    source = key.read_text()
    load = 'binary.BigEndian.PutUint64(dst[i*8:], words[i].Load())'
    source = replace_once(source, load, load + '\nif i == 0 { snapshotEvent(s, "partial") }')
    start = source.index('func (s *keyLifetime) snapshot(')
    end = source.index('\n}', start)
    method = replace_once(source[start:end], 'return nil', 'snapshotEvent(s, "ready"); return nil')
    source = source[:start] + method + source[end:]
    clear = 'subtleext.ClearAtomicU64(words[:])'
    source = replace_once(source, clear, 'snapshotEvent(s, "revoked"); ' + clear)
    source += '\nvar snapshotEvent = func(*keyLifetime, string) {}\n'
    with tempfile.TemporaryDirectory() as tmp:
        observed = Path(tmp) / key.name
        observed.write_text(source)
        overlay = {str(key): str(observed),
                   str(key.parent / 'scheduled_test.go'): str(ROOT / 'scripts/testdata/lifetime/scheduled_test.go')}
        config = Path(tmp) / 'overlay.json'
        config.write_text(json.dumps({'Replace': overlay}))
        run = subprocess.run(['go', 'test', '-json', '-race', '-count=1', '-timeout=45s',
                              '-overlay=' + str(config), '-run=^TestScheduledSnapshots$', './secretbox'],
                             cwd=ROOT, env=dict(os.environ, GODEBUG='fips140=off'),
                             stdout=subprocess.PIPE, text=True)
        if run.returncode:
            raise SystemExit(run.stdout)
        events = [json.loads(line) for line in run.stdout.splitlines()]
        passed = {e['Test'] for e in events if e.get('Test') and e['Action'] == 'pass'}
        if passed != {'TestScheduledSnapshots', 'TestScheduledSnapshots/partial', 'TestScheduledSnapshots/ready'}:
            raise SystemExit('incomplete snapshot interleaving checks')
        print('SecretBox: both sides of snapshot completion passed with concurrent Destroy')


if __name__ == '__main__':
    main()
