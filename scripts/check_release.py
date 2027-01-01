#!/usr/bin/env python3
"""Bind the release decision to one CI run and its immutable input tree."""

import argparse
import json
import os
from pathlib import Path
import re

from bench_public import validate_budget
from check_cascade_schedule import STAGES, validate
from check_cryptoverif_traces import DIFFERENCES, match, model_roles
from check_memory_sites import ROOT, verify as verify_sites
from check_protocol_traces import DELEGATE, DIRECT, IK, MODELS, check_go
from cv_inventory import inventory
from protocol_roles import check_roles
from check_revision import BASE, digest, fingerprint as inventory_digest, load, require_pin
from collect_matrix import aggregate, byte_exchange
from proof_receipt import LAYERS, fingerprint, tree_digest, verify

JOBS = set('''lint-and-hygiene test-linux-amd64 official-vectors production-check test-wycheproof
    test-linux-amd64-race fuzz-parsers test-linux-arm64 test-windows-amd64 cross-compile-and-docs
    formal-pqctv-and-audit formal-lean4-specs formal-lean4-refinement formal-proverif formal-cryptoverif
    formal-gobra-core formal-gobra-stateful formal-gobra-cascade-exp formal-cryptoline formal-binsec-core
    formal-binsec-conservative formal-binsec-exp formal-ctaudit audit-gate independent-review
    production-matrix byte-exchange external-interop consumer-evidence api-compatibility'''.split())


def check_jobs(jobs):
    bad = {k for k, v in jobs.items() if v.get('result') != 'success'}
    if jobs.keys() != JOBS or bad:
        raise ValueError(f'failed, skipped, missing or unexpected jobs: {sorted((jobs.keys() ^ JOBS) | bad)}')


def reproducible(directory, sha):
    data = load(directory / 'audit-receipt.json')
    if data['commit_sha'] != sha or any(r['result'] != 'PASS' for r in data['layers']):
        raise ValueError('audit bundle has the wrong SHA or a failing layer')
    if not any(r['layer'] == 'reproducible_builds' and r['status'] == 'LIVE_PROVED' for r in data['layers']):
        raise ValueError('reproducibility was not checked')
    lines = (directory / 'reproducible.sha256').read_text().splitlines()
    hashes = {}
    for line in lines:
        checksum, name = line.split('  ', 1)
        if not re.fullmatch('[a-f0-9]{64}', checksum) or name in hashes:
            raise ValueError('invalid or duplicate reproducibility digest')
        hashes[name] = checksum
    if set(hashes) != {'tools/ctaudit', 'tools/go2lean', 'tools/pqctv', 'pqc-library'}:
        raise ValueError('incomplete two-path build evidence')
    return hashes


def verify_protocols(root):
    pv = load(root / 'protocol-correspondence/protocol-traces.json')
    cv = load(root / 'cryptoverif-correspondence/cryptoverif-traces.json')
    check_go(pv['executions'].copy())
    expected = {name: check_roles((MODELS / (name + '.pv')).read_text(), name) for name in (IK, DIRECT, DELEGATE)}
    if pv['models'] != expected:
        raise ValueError('ProVerif roles differ from committed models')
    if cv['models'] != model_roles(inventory()) or cv['differences'] != DIFFERENCES:
        raise ValueError('CryptoVerif roles or comparison scope differ from the release')
    flights, datagrams = {}, {}
    for suite, run in cv['executions'].items():
        sid = int(suite, 16)
        for pattern in ('xx', 'ik'):
            flights[f'{sid} {pattern}'] = [run[pattern]['operations']]
        datagrams[sid] = run['header']
    if match(cv['models'], flights, datagrams) != cv['executions']:
        raise ValueError('CryptoVerif traces differ from their projections')
    observed = load(root / 'protocol-correspondence/cascade-schedules.json')
    if observed['build'] != 'instrumented-archive':
        raise ValueError('wrong schedule build')
    traces = {}
    for row in observed['cases']:
        sid = int(row['id'], 16)
        if tuple(row['stages']) != STAGES[sid]:
            raise ValueError('wrong Cascade KEM sequence')
        key = f"{sid} {row['pattern']}"
        traces.setdefault(key, []).append(row['operations'])
    validate(traces)


def verify_external(data):
    cases = data['cases']
    if not cases:
        raise ValueError('no interoperability operations')
    for row in cases:
        if row['passed'] is not True or not all(row[field] for field in (
                'algorithm', 'implementation', 'version', 'format', 'direction', 'operation')):
            raise ValueError('incomplete interoperability evidence')
    if len({r['implementation'] for r in cases}) < 3:
        raise ValueError('missing independent interoperability implementation')


def verify_costs(before, after):
    if len(before) != 88 or before.keys() != after.keys():
        raise ValueError('incomplete public buffer measurements')
    for name, old in before.items():
        for result in (old, after[name]):
            if not all(result[k] >= 0 for k in ('ns/op', 'B/op', 'allocs/op')):
                raise ValueError('invalid consumer cost')
        if old['allocs/op'] == 0 and after[name]['allocs/op'] != 0:
            raise ValueError(f'lost zero allocation: {name}')


def verify_api(root, api):
    ledger = load(Path(__file__).resolve().parents[1] / 'verify/symbol-migration.json')
    if api.keys() != {'1.26', '1.27'}:
        raise ValueError('missing public API toolchain')
    for version, checksum in api.items():
        directory = root / f'api-{version}'
        if digest(directory / 'after.json') != checksum:
            raise ValueError('consumer API differs from reviewed API')
        for phase in ('before', 'after'):
            if inventory_digest(load(directory / f'{phase}.json')) != ledger['versions'][version][phase + '_sha256']:
                raise ValueError(f'wrong {phase} API surface')
        costs = load(directory / 'costs.json')
        validate_budget(costs, legacy=False)
        verify_costs(load(directory / 'baseline-costs.json'), costs)
        for group, benchmarks in {
                'caller': ('KeyOwnership', 'KeySharing', 'Provider', 'Options', 'BoxWorkers', 'BoxStream',
                           'BoxConcurrentDestroy', 'BoxBoundaries/Seal214', 'BoxBoundaries/Open214',
                           'BoxBoundaries/Seal215', 'BoxBoundaries/Open215'),
                'delegated': ('KeyOwnership', 'KeySharing'),
                'generator': ('DRBG', 'MLDSASignOptions'),
                'encoding': ('MLKEMCodec', 'ExpandedPair'),
                'destroy': ('DestroyPhases',),
        }.items():
            report = (directory / f'{group}-costs.txt').read_text()
            for name in benchmarks:
                count = 2 if group == 'destroy' else 1
                if len(re.findall(r'^Benchmark' + re.escape(name) + r'[/\s-].*\ballocs/op', report, re.M)) < count:
                    raise ValueError(f'missing {version} benchmark: {name}')
            if group == 'destroy' and any(report.count(metric) != 2 for metric in ('lock-ns/op', 'cleanup-ns/op')):
                raise ValueError('missing destruction phase')


def check_review(root, env):
    source = require_pin(env)
    reviewed = load(root / 'specification-approval/reviewed.json')
    candidate = load(root / 'review-inputs/candidate-review.json')
    if (reviewed['base'] != BASE or candidate['base'] != BASE or reviewed['review_source'] != source
            or (root / 'specification-approval/review-source.txt').read_text().strip() != source
            or not re.fullmatch('[0-9a-f]{64}', reviewed['approval_sha256'])
            or reviewed['decision'] != 'APPROVED' or reviewed['sha256'] != candidate['sha256']
            or candidate['sha256'] != inventory_digest(candidate['bindings'])):
        raise ValueError('missing approval for current definitions')
    return reviewed


def verify_memory(evidence: dict, root: Path = ROOT) -> None:
    policy = load(root / 'verify/memory-contracts.json')
    fields = ('package', 'function', 'location', 'kind', 'reason')
    report = {
        'stats': evidence['stats'],
        'sites': ['\t'.join(row[k] for k in fields) for row in evidence['sites']],
        'sources': {p: item['fingerprint']['source'] for p, item in policy['files'].items()},
    }
    if evidence['contracts'] != policy['contracts'] or verify_sites(report, policy, root) != evidence['sites']:
        raise ValueError('memory evidence differs from the source contracts')


def verify_official(text: str) -> None:
    names = re.findall(r'^PASS gosuda\.org/pqc/\S+ (Test\w+)$', text, re.M)
    if (len(names) != 44 or len(set(names)) != 44 or 'TestOfficialDRBG' not in names
            or text.splitlines()[-1] != 'PASS: 44 test groups, no skips'):
        raise ValueError('missing required vector run')


def verify_reports(root, sha, tree, env):
    coverage, histories = aggregate(root, sha)
    coverage['corpus'] = byte_exchange(root)
    if (coverage != load(root / 'consumer-evidence/production-coverage.json')
            or histories != load(root / 'consumer-evidence/cascade-histories.json')):
        raise ValueError('aggregate evidence differs from native results')
    verify_api(root, coverage['api'])
    verify_protocols(root)
    verify_external(load(root / 'external-interop/interop.json'))
    verify_memory(load(root / 'memory-evidence/memory-evidence.json'))
    verify_official((root / 'official-vector-results/official-vectors.txt').read_text())
    if 'ML-KEM-768/1024 passed' not in (root / 'production-evidence/production-probe.txt').read_text():
        raise ValueError('missing certified module probe')
    for layer in LAYERS:
        data = load(root / f'audit-receipt-{layer}/audit-receipt-{layer}.json')
        verify(data, layer, fingerprint(layer, tree + ':' + data['toolchain']), env)
        if data['tree_sha256'] != tree:
            raise ValueError('wrong proof tree')
    return reproducible(root / 'audit-bundle', sha)


def decision(root, env):
    sha, tree = env['GITHUB_SHA'], tree_digest()
    builds = verify_reports(root, sha, tree, env)
    print('Consumer, protocol, interoperability, proof and build evidence verified', flush=True)
    check_jobs(json.loads(env['REQUIRED_JOBS']))
    return {'commit': sha, 'tree_sha256': tree, 'run_id': env['GITHUB_RUN_ID'],
            'attempt': env['GITHUB_RUN_ATTEMPT'], 'approval': check_review(root, env),
            'reproducible': builds, 'jobs': sorted(JOBS),
            'artifacts': {p.relative_to(root).as_posix(): digest(p) for p in sorted(root.rglob('*')) if p.is_file()}}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    result = decision(args.directory, os.environ)
    args.out.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    print(f"CI evidence accepted for {result['commit']}")


if __name__ == '__main__':
    main()
