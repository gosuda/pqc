#!/usr/bin/env python3
"""Compare candidate evidence with the pinned review repository, without running candidate code."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path

BASE = '97ee93484d1d1e69ff9b340ef43137b4370e84e3'
BASELINE_SHA = '16f1e74c1a96841e00d5290dda71cf95887e4c0622f4645a43e14bf4b80ebd3b'
ADDITIONS_SHA = 'bd19073e45324382e1a5eaeffd093150ecd99a0b6bd22a26c6b4137dead2792a'
# The v0.3.3 reference includes 26 specification or runtime files, 199
# original statements, one addition and their 200 kernel closures.
REFERENCE_SHA = '712a06375561d02e0206cfb0311604c37d88bd791bc0c0e5f0055e9410584773'
GATES = ('Makefile', 'go.mod', 'go.sum', 'go.work', 'spec/lean4/Spec/GoModel.lean',
         'scripts/check_revision.py', 'scripts/check_protocol_traces.py', 'scripts/check_cryptoverif_traces.py',
         'scripts/cv_inventory.py', 'scripts/cv_syntax.py', 'scripts/cv_datagrams.py',
         'scripts/cv_header.py', 'scripts/cv_handshake.py', 'scripts/protocol_roles.py',
         '.github/workflows/ci.yml', 'scripts/check_lean_baseline.py',
         'scripts/check_lean_nonvacuity.py', 'scripts/lean4_ci.sh', 'scripts/check_lean_closure.py',
         'spec/lean4/TrustInventory.lean', 'spec/lean4/lakefile.lean', 'spec/lean4/lean-toolchain',
         'scripts/proof_receipt.py', 'scripts/check_wire_translation.sh', 'verify/go2lean.yml',
         'verify/production.yml', 'verify/symbol-migration.json', 'verify/memory-contracts.json',
         'scripts/check_memory_sites.py', 'scripts/check_cascade_schedule.py', 'scripts/cv_replay.py',
         'scripts/box_histories.py', 'scripts/cascade_histories.py', 'scripts/check_release.py',
         'scripts/check_byteexchange.sh', 'scripts/test_interop40.sh', 'scripts/production_matrix.sh',
         'scripts/check_api_surface.py', 'scripts/check_strict.py', 'scripts/check_snapshot.py',
         'scripts/collect_matrix.py', 'scripts/protocol_overlay.py', 'scripts/reproduce_audit.sh',
         'scripts/test_official_vectors.sh', 'scripts/bench_public.py', 'scripts/bench_destroy.py',
         'verify/buffer-contracts.json', 'verify/consumer-histories.json', 'verify/target-inputs.json',
         'verify/deviations.json', 'scripts/check_deviations.py')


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


def bindings(root, closure, *, reference=False):
    baseline = root / 'scripts/lean_baseline.json'
    if digest(baseline) != BASELINE_SHA:
        raise ValueError('original Lean inventory changed')
    original = load(baseline)['sha256']
    if reference and digest(root / 'scripts/lean_additions.json') != ADDITIONS_SHA:
        raise ValueError('not the reference additions inventory')
    additions = load(root / 'scripts/lean_additions.json')['sha256']
    if len(original) != 225 or not additions or original.keys() & additions.keys():
        raise ValueError('incomplete or overlapping source inventories')
    statements = original | additions
    if any(not re.fullmatch('[0-9a-f]{64}', value) for value in statements.values()):
        raise ValueError('invalid statement digest')
    evidence = load(closure)
    theorems = evidence['theorems']
    expected = {key.split(':', 1)[1] for key in statements if key.startswith('Refinement/')}
    if expected != theorems.keys():
        raise ValueError('closure inventory does not exactly cover the public theorems')
    result = {'statement:' + k: v for k, v in statements.items()}
    for k, v in theorems.items():
        if not re.fullmatch('[0-9a-f]{64}', v['sha256']) or not isinstance(v['axioms'], list):
            raise ValueError(f'incomplete definition evidence for {k}')
        result['closure:' + k] = fingerprint([v['sha256'], sorted(v['axioms'])])
    if not evidence.get('toolchain'):
        raise ValueError('missing Lean toolchain')
    result['toolchain'] = fingerprint(evidence['toolchain'])
    result.update({'gate:' + name: digest(root / name) for name in GATES if not reference or (root / name).is_file()})
    # Include imported checker modules, standalone proof runners and their
    # generated inputs. Refinement proof bodies are outside the statement pin.
    for directory in ('tools', 'scripts', 'verify', 'spec/protocol', 'spec/generated',
                      'spec/lean4/Spec/GoModel', 'test/interop40'):
        for path in (root / directory).rglob('*'):
            if path.suffix not in ('.go', '.lean', '.mod', '.sum', '.java', '.c', '.py', '.sh', '.json',
                                    '.sha256', '.gobra', '.ini', '.txt', '.yml', '.pv', '.ocv', '.cl', '.smt2'):
                continue
            name = path.relative_to(root).as_posix()
            if name not in GATES:
                result['input:' + name] = digest(path)
    return result


def reference_bindings(record: dict) -> dict:
    before = record['bindings']
    if (record['base'] != BASE or record['sha256'] != REFERENCE_SHA or fingerprint(before) != REFERENCE_SHA
            or sum(key.startswith('closure:') for key in before) != 200):
        raise ValueError('unrecognized v0.3.3 proof inventory')
    return before


def load_approval(path: Path, expected: str) -> dict:
    if not re.fullmatch('[0-9a-f]{64}', expected) or digest(path) != expected:
        raise ValueError('approval differs from the pinned review revision')
    return load(path)


def delta(before, after):
    return {key: {'before': before.get(key), 'after': after.get(key)}
            for key in sorted(before.keys() | after.keys()) if before.get(key) != after.get(key)}


def require_pin(env: dict) -> str:
    repo, sha = env.get('REVIEW_REPO', ''), env.get('REVIEW_SHA', '')
    candidate = env.get('GITHUB_REPOSITORY', '')
    if (not candidate or not re.fullmatch('[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', repo)
            or candidate.lower() == repo.lower() or not re.fullmatch('[a-f0-9]{40}', sha)):
        raise ValueError('independent review requires a separate repository and a full commit ID')
    return f'{repo}@{sha}'


def compare(before, after, record):
    if record.get('base') != BASE or record.get('decision') != 'APPROVED':
        raise ValueError('review is not an approval for the required base')
    if not all(isinstance(record.get(k), str) and record[k].strip() for k in ('authority', 'evidence', 'reason')):
        raise ValueError('missing reviewing authority, reason or evidence')
    if any(key not in after for key in before if key.startswith(('statement:', 'closure:'))):
        raise ValueError('existing theorem or specification removed')
    changes = delta(before, after)
    if (record.get('before_sha256') != fingerprint(before) or record.get('after_sha256') != fingerprint(after)
            or record.get('changes') != changes):
        raise ValueError('approval does not cover these exact statements, definitions, axioms and gates')
    return len(changes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate', type=Path, required=True)
    parser.add_argument('--closure', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--inventory-only', action='store_true')
    mode.add_argument('--reference', action='store_true')
    mode.add_argument('--request', type=Path, help='prepare a pending delta against this reviewed inventory')
    args = parser.parse_args()
    after = bindings(args.candidate, args.closure, reference=args.reference)
    if args.inventory_only or args.reference:
        result = {'base': BASE, 'bindings': after, 'sha256': fingerprint(after)}
        if args.reference:
            reference_bindings(result)
    elif args.request:
        before = reference_bindings(load(args.request))
        result = {'base': BASE, 'decision': 'PENDING', 'before_sha256': fingerprint(before),
                  'after_sha256': fingerprint(after), 'changes': delta(before, after)}
    else:
        source = require_pin(os.environ)
        trusted = Path(__file__).resolve().parent
        if trusted.is_relative_to(args.candidate.resolve()) or args.candidate.resolve().is_relative_to(trusted):
            raise ValueError('review checkout and candidate must be separate')
        before = reference_bindings(load(trusted / 'baseline.json'))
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
        approval_sha = os.environ.get('REVIEW_APPROVAL_SHA256', '')
        approved = load_approval(trusted / 'approval.json', approval_sha)
        count = compare(before, after, approved)
        result = {'base': BASE, 'decision': 'APPROVED', 'changed': count, 'sha256': fingerprint(after),
                  'approval_sha256': approval_sha, 'review_source': source}
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')

if __name__ == '__main__':
    main()
