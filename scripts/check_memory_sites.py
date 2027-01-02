#!/usr/bin/env python3
"""Verify source-bound SSA obligations independently of the per-package count caps."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re

from check_revision import digest, fingerprint, load

ROOT = Path(__file__).resolve().parents[1]
KINDS = {'nil-array-index', 'nil-array-slice', 'nil-field', 'nil-func-call',
         'nil-iface-call', 'oob-index', 'oob-slice', 'make-slice'}


def inventory(report, root=ROOT):
    if not report['sites'] or report['stats']['modules'] != 1:
        raise ValueError('empty memory audit')
    sources = report['sources']
    for path, checksum in sources.items():
        if not re.fullmatch(r'[a-zA-Z0-9_./-]+\.go', path) or not (root / path).resolve().is_relative_to(root.resolve()):
            raise ValueError('invalid source path')
        if digest(root / path) != checksum:
            raise ValueError(f'source differs from audit: {path}')
    grouped = defaultdict(list)
    for site in report['sites']:
        package, function, location, kind, reason = site.split('\t')
        path, line = location.rsplit(':', 1)
        if (not package or package != Path(path).parent.as_posix() or not function or path not in sources or not line.isdecimal()
                or not int(line) or kind not in KINDS or not reason):
            raise ValueError(f'unclassified SSA finding at {location}')
        grouped[path].append(site)
    if grouped.keys() != sources.keys():
        raise ValueError('unused source fingerprint')
    return {path: {'source': sources[path], 'obligations': fingerprint(sorted(sites)), 'count': len(sites)}
            for path, sites in sorted(grouped.items())}


def verify(report, policy, root=ROOT):
    current = inventory(report, root)
    reviewed = policy['files']
    contracts = policy['contracts']
    if current.keys() != reviewed.keys():
        raise ValueError(f'memory scope changed: {sorted(current.keys() ^ reviewed.keys())}')
    used = Counter()
    for path, facts in current.items():
        entry = reviewed[path]
        if facts != entry['fingerprint']:
            raise ValueError(f'memory obligations changed in {path}')
        name = entry['contract']
        contract = contracts[name]
        if not contract['assumption'] or not contract['evidence']:
            raise ValueError(f'missing rationale: {name}')
        for evidence in contract['evidence']:
            if not (root / evidence).is_file() or not (root / evidence).resolve().is_relative_to(root.resolve()):
                raise ValueError(f'missing memory evidence for {name}')
        used[name] += facts['count']
    if used.keys() != contracts.keys():
        raise ValueError('stale contract')
    return [{'package': pkg, 'function': fn, 'location': pos, 'kind': kind, 'reason': reason,
             'contract': reviewed[pos.rsplit(':', 1)[0]]['contract']}
            for pkg, fn, pos, kind, reason in (site.split('\t') for site in report['sites'])]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', type=Path)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    report = load(args.report)
    policy = load(ROOT / 'verify/memory-contracts.json')
    sites = verify(report, policy)
    args.out.write_text(json.dumps({'stats': report['stats'], 'sites': sites,
                                    'contracts': policy['contracts']}, indent=2, sort_keys=True) + '\n')
    print(f'Memory audit: {len(sites)} heuristic sites match reviewed contracts; no fatal findings')


if __name__ == '__main__':
    main()
