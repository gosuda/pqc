#!/usr/bin/env python3
"""Run named strict contracts, treating a skipped or missing test as a failure."""

from collections import Counter
import json
import os
import subprocess

TESTS = {
    '.': ('TestCipherSupport',),
    'kem': ('TestKEMContracts',),
    'kem/hybrid': ('TestFIPS140OnlyContractHybridAPI',),
    'kem/mlkem': ('TestMLKEMProviderAndSupport', 'TestRFC9935ExpandedPairwiseImport'),
    'internal/entropy': ('TestPartialFailure', 'TestReaderPolicy'),
    'rng/drbg': ('TestNewCTRStrictPolicy', 'TestGeneratorLimits'),
    'curve/x448': ('TestGenerateKeyWithRNG',),
    'curve/ed448': ('TestGenerateKeyWithRNG', 'TestBorrowedSignerReaderAndLifetime', 'TestEd448SignZeroAllocs',
                    'TestEd448ContextModes'),
    'curve/decaf448': ('TestGenerateScalarWithRNGRejectsZero',),
    **{p: ('TestFIPS140OnlyContract',) for p in (
        'sign/slhdsa', 'aead/xaes256gcm', 'secretbox', 'sealbox', 'authbox', 'suites', 'cascade',
        'hpke', 'kem/hybrid/xwing', 'kem/hybrid/openssh', 'sign/stateful/internal/statecore',
        'sign/stateful/lms', 'sign/stateful/xmss')},
}

TESTS['hpke'] += ('TestImportOnlyDropIn', 'TestDropInCrossCommunication')

# Keep these independent of test discovery: removal of a required policy
# case must fail even if the surrounding Go test still passes.
SUBTESTS = {
    'aead/xaes256gcm': ('New', 'NewCTX'),
    'authbox': ('NIST', 'HybridAES'),
    'suites': ('SLH-DSA-SHA2-256s_with_AEGIS', 'SLH-DSA-SHAKE-256s_with_XAES'),
}


def check(events, required):
    passed = Counter()
    for event in events:
        name = event.get('Test')
        if event['Action'] in ('fail', 'skip'):
            raise ValueError(f"strict contract {event['Action']}: {event['Package']} {name}")
        if event['Action'] == 'pass' and name and ('/' not in name or (event['Package'], name) in required):
            passed[event['Package'], name] += 1
    if passed != required:
        raise ValueError(f'missing or duplicate strict tests: {required - passed}, {passed - required}')


def run(tests):
    required = Counter(('gosuda.org/pqc' + ('' if pkg == '.' else '/' + pkg), name)
                       for pkg, names in tests.items() for name in names)
    pattern = '^(' + '|'.join(sorted({key[1] for key in required})) + ')$'
    for pkg, names in SUBTESTS.items():
        if pkg in tests:
            required.update(('gosuda.org/pqc/' + pkg, 'TestFIPS140OnlyContract/' + name) for name in names)
    cmd = ['go', 'test', '-count=1', '-json', '-run', pattern, *['./' + pkg for pkg in tests]]
    result = subprocess.run(cmd, env=dict(os.environ, GODEBUG='fips140=only', CGO_ENABLED='0'),
                            stdout=subprocess.PIPE, text=True)
    events = [json.loads(line) for line in result.stdout.splitlines()]
    if result.returncode:
        for event in events:
            if event['Action'] in ('output', 'build-output'):
                print(event['Output'], end='')
        result.check_returncode()
    check(events, required)
    print(f'Strict mode: {len(required)} required tests passed, no skips')


if __name__ == '__main__':
    run(TESTS)
