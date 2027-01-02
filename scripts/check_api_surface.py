#!/usr/bin/env python3
"""Compare typed API surfaces by Go version and verify every migration target."""

import argparse
from pathlib import Path

from bench_public import budgets
from check_revision import BASE, fingerprint, load

PREFIX = 'gosuda.org/pqc'
SECRET_KINDS = {'Key', 'DeterministicKey', 'Identity', 'SigningKey', 'RecipientPrivateKey', 'PrivateKey', 'PSK', 'Password'}


def migration_pairs(groups):
    result = {}
    for package, names in groups.items():
        prefix = PREFIX + ('' if package == '.' else '/' + package) + '.'
        for name, targets in names.items():
            if not isinstance(targets, list) or not targets:
                raise ValueError(f'missing migration destination: {prefix}{name}')
            result[prefix + name] = [prefix + target for target in targets]
    return result


def verify(before, after, record, approved):
    if len([name for name in before if name.endswith('To')]) != 44:
        raise ValueError('wrong reference API')
    changed = {key for key, value in before.items() if after.get(key) != value}
    direct = {key for key in after if key.endswith(('.SeedTo', '.BytesTo'))}
    if direct != {f'{PREFIX}/sign/exp/{name}.PrivateKey.SeedTo' for name in budgets()[2]}:
        raise ValueError('direct output API differs from the measured consumer contract')
    if len(changed) != 324:
        raise ValueError('wrong number of migrated declarations')
    if approved.keys() != changed:
        raise ValueError(f'unmapped API changes: {sorted(approved.keys() ^ changed)}')
    for key, targets in approved.items():
        if set(targets) - after.keys():
            raise ValueError(f'missing migration destination: {key}')
    for name in after:
        fields = name.removeprefix(PREFIX).split('.')
        if fields[0] in ('/authbox', '/secretbox', '/sealbox', '/cascade', '/hpke'):
            if '/rng.Provider' in after[name] or fields[-1].endswith('WithRNG') or fields[-1] == 'RNG':
                raise ValueError(f'protocol exposed an entropy provider: {name}')
        if fields[0] == '/authbox' and 'Deterministic' in name:
            raise ValueError(f'AuthBox exposed a deterministic signing option: {name}')
        owner = name.rpartition('.')[0]
        if (len(fields) == 3 and (fields[-2] in SECRET_KINDS or owner + '.Destroy' in after)
                and fields[-1] in ('MarshalBinary', 'AppendBinary')):
            raise ValueError(f'implicit secret serialization: {name}')
    if fingerprint(before) != record['before_sha256'] or fingerprint(after) != record['after_sha256']:
        raise ValueError('declaration fingerprints changed')
    return len(changed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('version', choices=('1.26', '1.27'))
    parser.add_argument('before', type=Path)
    parser.add_argument('after', type=Path)
    args = parser.parse_args()
    plan = load(Path(__file__).resolve().parents[1] / 'verify/symbol-migration.json')
    if plan['base'] != BASE:
        raise ValueError('wrong API baseline')
    mappings = migration_pairs(plan['shared'])
    version = plan['versions'][args.version]
    specific = migration_pairs(version['specific'])
    if mappings.keys() & specific.keys():
        raise ValueError('duplicate migration record')
    count = verify(load(args.before), load(args.after), version, mappings | specific)
    print(f'Go {args.version}: {count} API changes with migration targets')


if __name__ == '__main__':
    main()
