#!/usr/bin/env python3
"""Compare candidate evidence with the pinned review repository, without running candidate code."""

import argparse
import hashlib
import json
import re
from pathlib import Path

BASE = '97ee93484d1d1e69ff9b340ef43137b4370e84e3'
BASELINE_SHA = '16f1e74c1a96841e00d5290dda71cf95887e4c0622f4645a43e14bf4b80ebd3b'
ADDITIONS_SHA = 'bd19073e45324382e1a5eaeffd093150ecd99a0b6bd22a26c6b4137dead2792a'
GATES = ('.github/workflows/ci.yml', 'scripts/check_lean_baseline.py',
         'scripts/check_lean_nonvacuity.py', 'scripts/lean4_ci.sh', 'scripts/check_lean_closure.py',
         'spec/lean4/TrustInventory.lean', 'spec/lean4/lakefile.lean', 'spec/lean4/lean-toolchain',
         'scripts/proof_receipt.py', 'scripts/check_wire_translation.sh', 'verify/go2lean.yml',
         'verify/production.yml', 'verify/symbol-migration.json', 'verify/memory-contracts.json',
         'scripts/check_memory_sites.py', 'scripts/check_cascade_schedule.py', 'scripts/cv_replay.py',
         'scripts/box_histories.py', 'scripts/cascade_histories.py', 'scripts/check_release.py',
         'scripts/check_byteexchange.sh', 'scripts/test_interop40.sh')


def unique(pairs):
    result = {}
    for k, v in pairs:
        if k in result:
            raise ValueError(f'duplicate key {k}')
        result[k] = v
    return result


def load(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'expected regular file {path.name}')
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'expected regular file {path.name}')
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def bindings(root, closure):
    baseline = root / 'scripts/lean_baseline.json'
    if digest(baseline) != BASELINE_SHA:
        raise ValueError('original Lean inventory changed')
    original = load(baseline)['sha256']
    additions = load(root / 'scripts/lean_additions.json')['sha256']
    if len(original) != 225 or not additions or original.keys() & additions.keys():
        raise ValueError('incomplete or overlapping source inventories')
    statements = original | additions
    if any(not re.fullmatch('[0-9a-f]{64}', value) for value in statements.values()):
        raise ValueError('invalid statement digest')
    theorems = load(closure)['theorems']
    expected = {key.split(':', 1)[1] for key in statements if key.startswith('Refinement/')}
    if expected != theorems.keys():
        raise ValueError('closure inventory does not exactly cover the public theorems')
    result = {'statement:' + k: v for k, v in statements.items()}
    for k, v in theorems.items():
        if not re.fullmatch('[0-9a-f]{64}', v['sha256']) or not isinstance(v['axioms'], list):
            raise ValueError(f'incomplete definition evidence for {k}')
        result['closure:' + k] = fingerprint([v['sha256'], sorted(v['axioms'])])
    result.update({'gate:' + name: digest(root / name) for name in GATES})
    for directory in ('tools/go2lean', 'tools/ctaudit', 'spec/lean4/Spec/GoModel', 'scripts/testdata'):
        for path in sorted((root / directory).rglob('*')):
            if path.suffix in ('.go', '.lean', '.mod', '.sum'):
                result['input:' + path.relative_to(root).as_posix()] = digest(path)
    return result


def compare(before, after, record):
    if record.get('base') != BASE or record.get('decision') != 'APPROVED':
        raise ValueError('review is not an approval for the required base')
    if not record.get('authority') or not record.get('evidence') or not record.get('reason'):
        raise ValueError('missing reviewing authority, reason or evidence')
    if any(key not in after for key in before if key.startswith(('statement:', 'closure:'))):
        raise ValueError('existing theorem or specification removed')
    changes = {key: {'before': before.get(key), 'after': after.get(key)}
               for key in sorted(before.keys() | after.keys()) if before.get(key) != after.get(key)}
    if (record.get('before_sha256') != fingerprint(before) or record.get('after_sha256') != fingerprint(after)
            or record.get('changes') != changes):
        raise ValueError('approval does not cover these exact statements, definitions, axioms and gates')
    return len(changes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate', type=Path, required=True)
    parser.add_argument('--closure', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--inventory-only', action='store_true')
    args = parser.parse_args()
    after = bindings(args.candidate, args.closure)
    if args.inventory_only:
        result = {'base': BASE, 'bindings': after, 'sha256': fingerprint(after)}
    else:
        trusted = Path(__file__).resolve().parent
        before = load(trusted / 'baseline.json')['bindings']
        additions = trusted / 'lean_additions.json'
        if digest(additions) != ADDITIONS_SHA:
            raise ValueError('wrong base additions file')
        for k, v in load(additions)['sha256'].items():
            if before.get('statement:' + k) != v:
                raise ValueError(f'missing original addition: {k}')
        for k, v in load(args.candidate / 'scripts/lean_baseline.json')['sha256'].items():
            if before.get('statement:' + k) != v:
                raise ValueError(f'wrong original source binding: {k}')
        expected = {key.split(':', 2)[2] for key in before if key.startswith('statement:Refinement/')}
        if not expected or expected != {k.removeprefix('closure:') for k in before if k.startswith('closure:')}:
            raise ValueError('missing original transitive fingerprints')
        approved = load(trusted / 'approval.json')
        count = compare(before, after, approved)
        result = {'base': BASE, 'decision': 'APPROVED', 'changed': count, 'sha256': fingerprint(after),
                  'approval_sha256': digest(trusted / 'approval.json')}
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
