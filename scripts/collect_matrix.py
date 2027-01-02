#!/usr/bin/env python3
"""Join independently built consumer reports. Reject missing cells, skips and duplicate evidence."""

import argparse
import itertools
import json
import re
from pathlib import Path

from box_histories import STRICT_LABELS, same_result, validate_coverage
from check_revision import digest, fingerprint, load

BOX = {'0x11', '0x12', '0x13', '0x31', '0x32', '0x41', '0x42'}
CASCADE = {hex(i) for i in range(0x21, 0x27)}
CONFIGS = tuple(itertools.product(('amd64', 'arm64'), ('1.26', '1.27')))
BASIC = set(itertools.product(CASCADE, ('xx', 'ik'), ('stream', 'datagram')))
PAIRS = ('native-native', 'native-purego', 'purego-native')


def checked_events(data, family):
    rows = data['cases']
    ids = CASCADE if family == 'cascade' else BOX
    if {r['id'] for r in rows} != ids:
        raise ValueError(f'{family}: wrong suite set')
    for row in rows:
        if (row['passed'] is not True or not row['scenario'] or row.get('skipped')
                or not row.get('expected') or not same_result(row['expected'], row.get('observed'))):
            raise ValueError(f"{row['id']}: failed or incomplete {family} scenario")
    if family == 'cascade':
        basic = [(r['id'], r['pattern'].lower(), r['transport'].lower()) for r in rows if r['scenario'] == 'basic']
        if set(basic) != BASIC or len(basic) != len(BASIC):
            raise ValueError('expected exactly 24 basic Cascade sessions per native configuration')
        if {r['id'] for r in rows if r['scenario'] != 'basic'} != CASCADE:
            raise ValueError('Cascade variants missing')
    return rows


def check_catalog(rows: list[dict], fields: tuple[str, ...], catalog: dict) -> None:
    grouped = {}
    for row in rows:
        identity = tuple(row[key] for key in fields)
        cases = grouped.setdefault(row['id'], {})
        if identity in cases or not row['expected']:
            raise ValueError(f"duplicate or empty history for {row['id']}: {identity}")
        cases[identity] = row['expected']
    for suite, cases in grouped.items():
        ordered = [(*key, events) for key, events in sorted(cases.items())]
        # A Box observation is one result. A Cascade case contains a sequence.
        count = sum(len(value) if isinstance(value, list) else 1 for value in cases.values())
        record = {'cases': len(cases), 'events': count, 'sha256': fingerprint(ordered)}
        if record != catalog.get(suite):
            raise ValueError(f'{suite}: expected history changed')
    if grouped.keys() != catalog.keys():
        raise ValueError('incomplete history catalog')


def check_boxes(cases: list[dict], pair: str, catalog: dict) -> None:
    purego = {label for label, mode in zip(STRICT_LABELS, pair.split('-'), strict=True) if mode == 'purego'}
    validate_coverage(cases, purego)
    check_catalog(cases, ('scenario',), catalog[pair])


def checked_paths(data):
    rows = data['rows']
    if len(rows) != len(BOX | CASCADE) or {r['id'] for r in rows} != BOX | CASCADE:
        raise ValueError('missing or duplicated backend profile')
    for row in rows:
        operations = row['operations']
        if not operations or row.get('unknown') or row.get('unclassified'):
            raise ValueError('unclassified backend profile')
        for op in operations:
            if op['backend'].lower() not in ('local', 'standard', 'mixed', 'external'):
                raise ValueError(f"{row['id']}: unknown backend")
            for field in ('operation', 'functional', 'memory', 'constant_time', 'execution', 'assumptions'):
                if not op[field] or str(op[field]).lower() in ('unknown', 'unclassified', 'skipped'):
                    raise ValueError(f"{row['id']}: missing {field} evidence")
    return rows


def native_config(directory, arch, version, sha):
    native = load(directory / 'native.json')
    other = '1.26' if version == '1.27' else '1.27'
    if ((native['sha'], native['os'], native['arch']) != (sha, 'linux', arch)
            or not native['go'].startswith('go' + version + '.')
            or not native['alternate'].startswith('go' + other + '.')):
        raise ValueError('wrong commit, architecture or toolchain')
    names = [line.split('  ', 1) for line in (directory / 'binaries.sha256').read_text().splitlines()]
    if (len(names) != 4 or {name for _, name in names} != {n + '-' + m for n in ('boxmatrix', 'peermatrix')
                                                           for m in ('native', 'purego')}
            or any(not re.fullmatch('[a-f0-9]{64}', value) for value, _ in names)):
        raise ValueError('consumer binary inventory incomplete')
    native['binaries'] = {name: value for value, name in names}
    return native


def check_peers(data: dict, pair: str, native: dict) -> None:
    expected = [{'go': native['go'] if mode == 'native' else native['alternate'],
                 'os': native['os'], 'arch': native['arch'], 'purego': mode == 'purego', 'fips': False}
                for mode in pair.split('-')]
    if not same_result(expected, data['peers']):
        raise ValueError(f'{pair}: actual peer configuration differs from build metadata')


def execution_witnesses(cases: list[dict], family: str, groups: dict) -> dict:
    observed = {}
    for row in cases:
        if row['passed'] is not True:
            raise ValueError('failed operation cannot serve as a witness')
        seen = observed.setdefault(row['id'], set())
        if family == 'cascade':
            prefix = f"{row['pattern']}/{row['transport']}/{row['scenario']}/"
            seen.update(prefix + event['event'] for event in row['observed'])
        else:
            seen.add(row['scenario'])
    result = {}
    for sid, seen in observed.items():
        kind = 'cascade' if family == 'cascade' else {'1': 'secretbox', '3': 'sealbox', '4': 'authbox'}[sid[2]]
        for group, names in groups[kind].items():
            if not names or not set(names) <= seen:
                raise ValueError(f'{sid}: incomplete native execution evidence for {group}')
        result[sid] = groups[kind]
    return result


def aggregate(root, sha):
    profiles, histories, api = [], [], {}
    catalog = load(Path(__file__).resolve().parents[1] / 'verify/consumer-histories.json')
    for arch, version in CONFIGS:
        directory = root / f'native-{arch}-{version}'
        native = native_config(directory, arch, version, sha)
        public = digest(directory / 'api.json')
        if api.setdefault(version, public) != public:
            raise ValueError('public declarations disagree between architectures')
        evidence, witnesses = {}, {}
        for pair in PAIRS:
            for family in ('box', 'cascade'):
                path = directory / f'{family}-{pair}.json'
                data = load(path)
                check_peers(data, pair, native)
                cases = checked_events(data, family)
                if pair == 'native-native':
                    evidence[path.name] = digest(path)
                    witnesses.update(execution_witnesses(cases, family, catalog['witnesses']))
                if family == 'cascade':
                    check_catalog(cases, ('pattern', 'transport', 'scenario'), catalog[family])
                    histories.append({'native': native, 'pair': pair, 'cases': cases})
                else:
                    check_boxes(cases, pair, catalog[family])
        paths = load(directory / 'paths.json')
        if ((paths['goos'], paths['goarch'], paths['go']) != ('linux', arch, native['go'])
                or paths['tags'] or paths['word_bits'] != 64 or paths['endian'] != 'little'):
            raise ValueError('backend evidence is not for the native consumer build')
        for kind, binary in [('box', 'boxmatrix-native'), ('cascade', 'peermatrix-native')]:
            if paths['binaries'][kind]['sha256'] != native['binaries'][binary]:
                raise ValueError('backend evidence and executed binaries differ')
        for row in checked_paths(paths):
            family = 'cascade' if row['id'] in CASCADE else 'box'
            report = family + '-native-native.json'
            profiles.append({'native': native, 'profile': row, 'witnesses': witnesses[row['id']],
                             'route_scope': 'linux-native-default-fips-off', 'evidence': {report: evidence[report]}})
    return ({'sha': sha, 'profiles': profiles, 'api': api},
            {'sha': sha, 'basic_native_sessions': len(CONFIGS) * len(BASIC), 'histories': histories})


def byte_exchange(directory):
    paths = ['amd64', 'arm64', '386', 's390x']
    hashes = {arch: (directory / f'bytes-{arch}' / 'corpus.sha256').read_text().strip() for arch in paths}
    if len(set(hashes.values())) != 1 or not re.fullmatch('[0-9a-f]{64}', hashes['amd64']):
        raise ValueError('corpus bytes differ across native, compatibility and emulated builds')
    for arch, checksum in hashes.items():
        report = (directory / f'bytes-{arch}' / 'exchange.txt').read_text().splitlines()
        mode = {'s390x': r'emulated \([^)]+.*\)', '386': 'native-compatibility'}.get(arch, 'native')
        if len(report) != 3 or report[-1] != checksum:
            raise ValueError(f'{arch}: incomplete byte-exchange record')
        for flavor, line in zip(('default', 'purego'), report[:2], strict=True):
            pattern = rf'target=linux/{arch} build={flavor} execution={mode} compiler=go1\.27\.\d+ corpus_sha256={checksum}'
            if not re.fullmatch(pattern, line):
                raise ValueError(f'{arch}: wrong byte-exchange configuration')
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--evidence', type=Path, required=True)
    parser.add_argument('--sha', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    coverage, histories = aggregate(args.evidence, args.sha)
    coverage['corpus'] = byte_exchange(args.evidence)
    args.out.mkdir(parents=True, exist_ok=True)
    for name, data in [('production-coverage', coverage), ('cascade-histories', histories)]:
        with (args.out / f'{name}.json').open('w', encoding='utf-8') as out:
            json.dump(data, out, sort_keys=True, separators=(',', ':'))
            out.write('\n')
    print('52 native profiles, 96 native Cascade sessions and both cross-build directions passed')


if __name__ == '__main__':
    main()
