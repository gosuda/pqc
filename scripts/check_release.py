#!/usr/bin/env python3
"""Bind the release decision to one CI run and its immutable input tree."""

import argparse
import json
import os
from pathlib import Path
import re

from bench_public import validate_budget
from check_cascade_schedule import STAGES, validate
from check_cryptoverif_traces import (
    DIFFERENCES,
    check_domains,
    check_model_domain_comments,
    check_oracle_distinctness,
    check_ssa_projection,
    match,
    model_roles,
)
from check_deviations import check_deviations
from check_memory_sites import ROOT, verify as verify_sites
from check_protocol_traces import DELEGATE, DIRECT, IK, MODELS, SEALBOX_STREAM, check_go
from cv_inventory import inventory
from protocol_roles import check_roles
from check_revision import BASE, bindings, digest, fingerprint as inventory_digest, load, require_pin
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
    expected = {
        name: check_roles((MODELS / (name + '.pv')).read_text(encoding='utf-8'), name)
        for name in (IK, DIRECT, DELEGATE, SEALBOX_STREAM)
    }
    if pv['models'] != expected:
        raise ValueError('ProVerif roles differ from committed models')

    uploaded_sched = load(root / 'protocol-correspondence/verify/proverif/generated/ssa-schedule.json')
    committed_sched = load(MODELS / 'ssa-schedule.json')
    if uploaded_sched != committed_sched:
        raise ValueError('uploaded ssa-schedule.json differs from committed verify/proverif/generated/ssa-schedule.json')
    go_files = committed_sched.get('go_files', [])
    if not go_files:
        raise ValueError('ssa-schedule.json lists 0 Go source files')
    for entry in go_files:
        rel, want_sha = entry['path'], entry['sha256']
        if digest(ROOT / rel) != want_sha:
            raise ValueError(f'ssa-schedule.json Go source digest drift: {rel}')

    cv_files = inventory()
    go_domains = check_domains(
        (ROOT / 'spec/protocol/cascade_pqs.yml').read_text(encoding='utf-8'),
        (ROOT / 'cascade/protocol_gen.go').read_text(encoding='utf-8'),
    )
    model_domains = check_model_domain_comments(cv_files, go_domains)
    oracles = check_oracle_distinctness(cv_files)
    deviations_data = load(ROOT / 'verify/deviations.json')
    ssa_proj = check_ssa_projection(committed_sched, oracles, deviations_data, go_domains=go_domains)
    if (cv['models'] != model_roles(cv_files) or cv['differences'] != DIFFERENCES
            or cv.get('go_domains') != go_domains or cv.get('model_domains') != model_domains
            or cv.get('body_oracles') != oracles or cv.get('ssa_projection') != ssa_proj):
        raise ValueError('CryptoVerif roles, domains, oracles, SSA projection or comparison scope differ from the release')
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


EXCHANGE_FIELDS = ('implementation', 'version', 'algorithm', 'format', 'direction', 'operation')


def external_contract() -> set[tuple[str, ...]]:
    versions = load(ROOT / 'test/interop40/sources.json')
    expected = set()
    kems = ('ML-KEM-512', 'ML-KEM-768', 'ML-KEM-1024')
    signatures = ('ML-DSA-44', 'ML-DSA-65', 'ML-DSA-87')
    slh = tuple(f'SLH-DSA-{family}-{bits}{size}' for family in ('SHA2', 'SHAKE')
                for bits in (128, 192, 256) for size in ('s', 'f'))
    for direction in ('pqc-to-external', 'external-to-pqc'):
        for kem in kems:
            commit = versions['pqclean']['version']
            expected.add(('pqclean', commit, kem, 'raw-public', direction, 'encapsulate'))
            expected.add(('pqclean', commit, kem, 'raw-expanded-private', direction, 'decapsulate'))
        for implementation in ('openssl', 'bouncy-castle'):
            version = versions[implementation]['version']
            for alg in (*kems, *signatures, *slh, 'Ed448', 'X448'):
                prefix = (implementation, version, alg)
                kinds = ('seed-only', 'expanded-only', 'both') if alg in kems + signatures else ('fixed',)
                public, private = ('encapsulate', 'decapsulate') if alg in kems else ('verify', 'sign')
                if alg == 'X448':
                    public = private = 'agree'
                for form in ('DER', 'PEM'):
                    expected.add((*prefix, f'SPKI-{form}', direction, public))
                    for kind in kinds:
                        expected.add((*prefix, f'PKCS8-{form}:{kind}', direction, private))
    return expected


def verify_external(data: dict) -> None:
    required = external_contract()
    if data.get('complete') is not True or len(data['cases']) != len(required):
        raise ValueError('incomplete external interoperability run')
    for row in data['cases']:
        key = tuple(row.get(field) for field in EXCHANGE_FIELDS)
        if row.get('passed') is not True or key not in required:
            raise ValueError('missing, repeated or unexpected interoperability operation')
        required.remove(key)


def check_interop_scope(data: dict) -> None:
    sources = data['sources']
    unsupported, = data['unsupported']
    if (unsupported['implementation'] != 'pqclean' or unsupported['version'] != sources['pqclean']['version']
            or set(unsupported['algorithms']) != {'ML-KEM-512', 'ML-KEM-768', 'ML-KEM-1024'}
            or set(unsupported['directions']) != {'pqc-to-external', 'external-to-pqc'}
            or set(unsupported['formats']) != {'SPKI-DER', 'SPKI-PEM', 'PKCS8-DER:*', 'PKCS8-PEM:*', 'raw-seed-private'}
            or not unsupported['reason'] or len(unsupported['evidence']) != 3):
        raise ValueError('wrong PQClean format boundary')
    profiles = {'HashSLH-DSA': ('HashSLH-DSA-SHA2-128s', 'SLH-DSA-SHA2-128s'),
                'MLDSA65-Ed25519-SHA512': ('MLDSA65-Ed25519-SHA512', 'ML-DSA-65'),
                'MLDSA87-Ed448-SHAKE256': ('MLDSA87-Ed448-SHAKE256', 'ML-DSA-87')}
    exclusions = data['not_evaluated']
    expected = {('openssl',), ('bouncy-castle',), ('openssl', 'bouncy-castle')}
    for item in exclusions:
        ids = tuple(item['implementations'])
        if ids not in expected or not item['reason']:
            raise ValueError('unexpected provider scope')
        expected.remove(ids)
        formats = {'raw public', 'raw private'} if len(ids) == 2 else {
            'SPKI-DER', 'SPKI-PEM', 'PKCS8-DER:fixed', 'PKCS8-PEM:fixed'}
        if set(item['formats']) != formats or (len(ids) == 1 and set(item['algorithms']) != profiles.keys()):
            raise ValueError('wrong provider exclusions')
    if expected:
        raise ValueError('missing provider exclusions')
    for row in data['availability_probes']:
        positive = row['positive_control']
        if (row['implementation'] != 'openssl' or row['version'] != sources['openssl']['version']
                or row['result'] != 'genpkey-unavailable-by-name' or row['exit_code'] != 1
                or positive['exit_code'] != 0 or profiles.pop(row['profile'], None) != (row['alias'], positive['algorithm'])
                or row['alias'] not in row['argv'] or positive['algorithm'] not in positive['argv']):
            raise ValueError('unexpected key-generation probe')
    if profiles:
        raise ValueError('missing named key-generation probes')
    controls = {(lib, direction) for lib in ('openssl', 'bouncy-castle')
                for direction in ('pqc-to-external', 'external-to-pqc')}
    for row in data['negative_controls']:
        lib, direction = row['implementation'], row['direction']
        if ((lib, direction) not in controls or row['version'] != sources[lib]['version'] or row['passed'] is not True
                or row['verifier'] != ('pqc' if direction == 'external-to-pqc' else lib)
                or (row['algorithm'], row['format'], row['operation']) != ('ML-DSA-44', 'SPKI-DER', 'verify')
                or row['control'] != 'flip-last-signature-bit' or row['positive'] != 'verified'
                or row['negative'] != 'invalid-signature'):
            raise ValueError('unexpected signature control')
        controls.remove((lib, direction))
    if controls:
        raise ValueError('missing signature controls')


def verify_counterparts(data: dict) -> None:
    driver = ROOT / 'test/interop40'
    files = ('main.go', 'Counterpart.java', 'c/pqclean.c', 'run.py', 'go.mod', 'go.sum', 'sources.json')
    if (data['sources'] != load(driver / 'sources.json')
            or data['driver_sha256'] != {name: digest(driver / name) for name in files}):
        raise ValueError('interoperability sources differ from the release')
    if (data['schema'] != 2 or 'failed_profile' in data or 'failure_stage' in data
            or not all(data['tools'][name] for name in ('go', 'target', 'java', 'javac', 'cc', 'make', 'perl', 'python'))
            or set(data['signing_modes']) != {'openssl', 'bouncy-castle', 'pqc'}
            or data['generation_options']['openssl']['provider'] != 'default'):
        raise ValueError('unsupported or incomplete provider evidence')
    verify_external(data)
    check_interop_scope(data)


def verify_costs(before, after):
    if len(before) != 88 or before.keys() != after.keys():
        raise ValueError('incomplete public buffer measurements')
    for name, old in before.items():
        for result in (old, after[name]):
            if not all(result[k] >= 0 for k in ('ns/op', 'B/op', 'allocs/op')):
                raise ValueError('invalid consumer cost')
        if old['allocs/op'] == 0 and after[name]['allocs/op'] != 0:
            raise ValueError(f'lost zero allocation: {name}')


PLATFORMS = {
    'linux/amd64', 'linux/arm64', 'linux/386', 'linux/ppc64', 'linux/s390x', 'linux/riscv64',
    'darwin/amd64', 'darwin/arm64', 'windows/amd64', 'wasip1/wasm',
}


def check_targets(data: dict, version: str, tags: list[str]) -> None:
    rows = data['targets']
    if (not data['go'].startswith('go' + version + '.') or len(rows) != len(PLATFORMS)
            or {row['goos'] + '/' + row['goarch'] for row in rows} != PLATFORMS):
        raise ValueError('wrong toolchain, duplicated or omitted platform')
    for row in rows:
        arch = row['goarch']
        endian = 'big' if arch in ('ppc64', 's390x') else 'little'
        width = 32 if arch == '386' else 64
        if (row['endian'] != endian or row['word_bits'] != width or row['tags'] != tags
                or not row['packages'] or not isinstance(row['dispatch'], list)):
            raise ValueError(f'inconsistent target metadata for {arch}')
        for branch in row['dispatch']:
            if (not all(branch[field] for field in ('name', 'file', 'function', 'predicate', 'on_true'))
                    or not isinstance(branch['on_false'], list)):
                raise ValueError(f'incomplete dispatch record for {arch}')


def check_target_inputs(report: dict, rules: list[dict], reviewed: dict) -> None:
    for row in report['targets']:
        arch = row['goarch']
        mode = 'purego' if row['tags'] else ''
        key = '/'.join((report['go'], row['goos'], arch, mode or 'default'))
        minor = report['go'].rsplit('.', 1)[0]
        expected = {r['name']: r for r in rules if r.get('arch', arch) == arch and r.get('tag', '') == mode
                    and r.get('go_minor', minor) == minor}
        sites = row['dispatch']
        if (not expected or len(sites) != len(expected) or {s['name'] for s in sites} != expected.keys()):
            raise ValueError(f'{key}: incomplete or unknown dispatch set')
        for site in sites:
            rule = expected[site['name']]
            if (site['file'] != rule['package'] + '/' + rule['file']
                    or site['function'] != rule['package'] + '.' + rule['function']
                    or site['predicate'] != rule['predicate']):
                raise ValueError(f'{key}: changed backend selection')
            for branch in ('on_true', 'on_false'):
                calls = set(site[branch])
                required = set(rule[branch])
                if site[branch] != sorted(calls) or not required <= calls <= required.union(rule.get('additional', [])):
                    raise ValueError(f'{key}: unexpected branch target')
        if reviewed.get(key) != inventory_digest(row['packages']):
            raise ValueError(f'{key}: package, source or build selection changed')


def verify_api(root, api):
    ledger = load(Path(__file__).resolve().parents[1] / 'verify/symbol-migration.json')
    if api.keys() != {'1.27'}:
        raise ValueError('missing public API toolchain')
    rules = load(ROOT / 'verify/production.yml')['dispatch']
    reviewed = load(ROOT / 'verify/target-inputs.json')
    if len(reviewed) != 2 * len(PLATFORMS):
        raise ValueError('incomplete source inventory')
    for version, checksum in api.items():
        directory = root / f'api-{version}'
        for filename, tags in [('targets.json', []), ('targets-purego.json', ['purego'])]:
            target_data = load(directory / filename)
            check_targets(target_data, version, tags)
            check_target_inputs(target_data, rules, reviewed)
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


def verify_routes(coverage: dict, theorems: dict) -> None:
    policy = load(ROOT / 'verify/production.yml')
    if policy['route_scope'] != 'linux-native-default-fips-off':
        raise ValueError('unreviewed route scope')
    suites = {row['id']: row for row in policy['suites']}
    for entry in coverage['profiles']:
        row = entry['profile']
        suite = suites[row['id']]
        family = 'cascade' if suite['family'] == 'cascade' else 'box'
        report = family + '-native-native.json'
        if entry['route_scope'] != policy['route_scope'] or set(entry['evidence']) != {report}:
            raise ValueError('only native executions can support linked route claims')
        required = {op['operation']: op for op in policy['families'][suite['family']]}
        if (row['family'] != suite['family'] or len(required) != len(row['operations'])
                or {op['operation'] for op in row['operations']} != required.keys()):
            raise ValueError(f"{row['id']}: missing or duplicated operations")
        for observed in row['operations']:
            spec = required[observed['operation']]
            group = spec['group']
            if not entry['witnesses'].get(group):
                raise ValueError(f"{row['id']}: missing execution witnesses for {group}")
            if (observed['backend'] != suite['backends'][group] or observed['routes'] != suite['routes'][group]
                    or observed['execution'] != {'scope': spec['operation'], 'report': spec['execution']}
                    or spec['execution'] not in entry['evidence']):
                raise ValueError(f"{row['id']}: route does not match the executed profile")
            anchors = set(spec['anchors'])
            claims = set(spec['theorems'])
            for component in observed['routes']:
                contract = policy['components'][component]
                anchors.update(contract['anchors'])
                claims.update(contract['functional'])
                for field in ('memory', 'constant_time', 'assumptions'):
                    if not set(contract[field]) <= set(observed[field]):
                        raise ValueError(f"{row['id']}: missing component {field}")
            if (set(observed['linked_symbols']) != anchors or not all(observed['linked_symbols'].values())
                    or claims != set(observed['functional'])
                    or any(claim.startswith('Spec.Refinement.') and claim not in theorems for claim in claims)):
                raise ValueError(f"{row['id']}: missing linked symbols or kernel evidence")


def verify_reports(root, sha, tree, env):
    closure = root / 'review-inputs/lean-closure.json'
    candidate = load(root / 'review-inputs/candidate-review.json')
    if bindings(ROOT, closure) != candidate['bindings']:
        raise ValueError('candidate inventory does not match the release tree')
    coverage, histories = aggregate(root, sha)
    coverage['corpus'] = byte_exchange(root)
    if (coverage != load(root / 'consumer-evidence/production-coverage.json')
            or histories != load(root / 'consumer-evidence/cascade-histories.json')):
        raise ValueError('aggregate evidence differs from native results')
    verify_api(root, coverage['api'])
    verify_routes(coverage, load(closure)['theorems'])
    verify_protocols(root)
    verify_counterparts(load(root / 'external-interop/interop.json'))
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
    deviations_summary = check_deviations(ROOT)
    print('Consumer, protocol, interoperability, proof, deviations and build evidence verified', flush=True)
    check_jobs(json.loads(env['REQUIRED_JOBS']))
    return {'commit': sha, 'tree_sha256': tree, 'run_id': env['GITHUB_RUN_ID'],
            'attempt': env['GITHUB_RUN_ATTEMPT'], 'approval': check_review(root, env),
            'deviations': {
                'count': deviations_summary['count'],
                'by_layer': deviations_summary['by_layer'],
                'sha256': deviations_summary['sha256'],
            },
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
