#!/usr/bin/env python3
"""Bind formal CI receipts to the selected inputs and the run that verified them."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import io
import zipfile
from pathlib import Path

LAYERS = ('lean4-specs', 'lean4-refinement', 'pqctv', 'cryptoline', 'proverif', 'cryptoverif',
          'gobra-core', 'gobra-stateful', 'gobra-cascade-exp', 'binsec-core',
          'binsec-conservative', 'binsec-exp', 'ctaudit')
STAMP = 'proof-origin.json'
TARGET = 'linux/amd64'


def fingerprint(layer, key):
    if layer not in LAYERS or not key:
        raise ValueError('missing proof input key')
    return hashlib.sha256(f'{layer}\0{TARGET}\0{key}'.encode()).hexdigest()


def content_hash(directory):
    h = hashlib.sha256()
    files = 0
    for path in sorted(directory.rglob('*')):
        if path.is_symlink():
            raise ValueError('unexpected link in proof cache')
        if not path.is_file() or path == directory / STAMP:
            continue
        h.update(path.relative_to(directory).as_posix().encode() + b'\0')
        with path.open('rb') as f:
            h.update(hashlib.file_digest(f, 'sha256').digest())
        files += 1
    if not files:
        raise ValueError('empty proof cache')
    return h.hexdigest()


def valid_origin(origin, inputs):
    return (origin.get('inputs') == inputs and origin.get('target') == TARGET
            and isinstance(origin.get('run_id'), str) and origin['run_id'].isdecimal()
            and isinstance(origin.get('attempt'), str) and origin['attempt'].isdecimal()
            and bool(re.fullmatch('[0-9a-f]{40}', origin.get('sha', '')))
            and bool(re.fullmatch('[0-9a-f]{64}', origin.get('output_sha256', '')))
            and bool(origin.get('tool')))


def restore(directory, inputs, exact, *, layer=None, env=None):
    if not directory.exists():
        return False
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError('invalid proof cache directory')
    if exact:
        try:
            origin = json.loads((directory / STAMP).read_bytes())
            if not valid_origin(origin, inputs) or origin['output_sha256'] != content_hash(directory):
                raise ValueError('proof stamp or output mismatch')
            if layer is not None:
                if not layer.startswith('lean4-') and not (directory / 'report.txt').stat().st_size:
                    raise ValueError('empty proof report')
                if origin['run_id'] == env['GITHUB_RUN_ID']:
                    raise ValueError('rerunning the producer requires a fresh proof')
                origin_receipt(layer, origin, env['GITHUB_REPOSITORY'])
            return True
        except (OSError, ValueError, TypeError, AttributeError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as err:
            print(f'Proof cache declined: {type(err).__name__}; running fresh')
    # Never offer unverified per-target files to a verifier, even on a miss.
    shutil.rmtree(directory)
    return False


def seal(receipt, directory, inputs, env):
    current = {'sha': env['GITHUB_SHA'], 'run_id': env['GITHUB_RUN_ID'], 'attempt': env['GITHUB_RUN_ATTEMPT']}
    if receipt['execution'] == 'fresh':
        output = content_hash(directory) if directory else hashlib.sha256(json.dumps(receipt, sort_keys=True).encode()).hexdigest()
        origin = dict(current, target=TARGET, inputs=inputs, output_sha256=output, tool=receipt['tool'])
        if directory:
            (directory / STAMP).write_text(json.dumps(origin, sort_keys=True) + '\n')
    else:
        origin = json.loads((directory / STAMP).read_bytes())
    receipt.update(run_id=current['run_id'], attempt=current['attempt'], target=TARGET,
                   inputs=inputs, origin=origin)
    verify(receipt, receipt['layer'], inputs, env)


def verify(receipt, layer, inputs, env):
    if (receipt.get('layer') != layer or receipt.get('status') != 'LIVE_PROVED'
            or receipt.get('commit_sha') != env['GITHUB_SHA'] or receipt.get('target') != TARGET
            or receipt.get('run_id') != env['GITHUB_RUN_ID'] or receipt.get('attempt') != env['GITHUB_RUN_ATTEMPT']
            or receipt.get('inputs') != inputs):
        raise ValueError(f'{layer}: receipt does not match the current run and inputs')
    origin = receipt.get('origin', {})
    if not valid_origin(origin, inputs) or origin['tool'] != receipt.get('tool'):
        raise ValueError(f'{layer}: invalid origin')
    mode = receipt.get('execution')
    if mode == 'fresh':
        if receipt.get('cache_hit') != 'false':
            raise ValueError(f'{layer}: fresh proof cannot claim cache reuse')
        if (origin['sha'], origin['run_id'], origin['attempt']) != (receipt['commit_sha'], receipt['run_id'], receipt['attempt']):
            raise ValueError(f'{layer}: stale fresh proof')
    elif (layer == 'ctaudit' or receipt.get('cache_hit') != 'true'
          or mode != ('incremental' if layer.startswith('lean4-') else 'reused')):
        raise ValueError(f'{layer}: unexpected execution mode')


def tree_digest():
    # Git hashes names, modes, symlink targets and contents, not just file bytes.
    manifest = subprocess.check_output(['git', 'ls-tree', '-rz', 'HEAD'])
    if not manifest:
        raise ValueError('empty source tree')
    return hashlib.sha256(manifest).hexdigest()


def origin_receipt(layer, origin, repo):
    # A restored file alone cannot authenticate its claimed run. Check the
    # original uploaded receipt and job result through the Actions service.
    run = origin['run_id']
    name = f'audit-receipt-{layer}'
    endpoint = f'repos/{repo}/actions/runs/{run}'
    artifacts = json.loads(subprocess.check_output(['gh', 'api', f'{endpoint}/artifacts?name={name}']))
    items = [a for a in artifacts['artifacts'] if a['name'] == name and not a['expired']]
    matched = 0
    for item in items:
        blob = subprocess.check_output(['gh', 'api', f"repos/{repo}/actions/artifacts/{item['id']}/zip"])
        with zipfile.ZipFile(io.BytesIO(blob)) as archive:
            previous = json.loads(archive.read(f'{name}.json'))
        if previous.get('attempt') != origin['attempt']:
            continue
        verify(previous, layer, origin['inputs'], {'GITHUB_RUN_ID': run, 'GITHUB_RUN_ATTEMPT': origin['attempt'],
                                                   'GITHUB_SHA': origin['sha']})
        if previous['origin'] != origin or previous['execution'] != 'fresh':
            raise ValueError(f'{layer}: source receipt mismatch')
        matched += 1
    if matched != 1:
        raise ValueError(f'{layer}: missing or ambiguous original receipt')
    jobs = json.loads(subprocess.check_output([
        'gh', 'api', f"{endpoint}/attempts/{origin['attempt']}/jobs?per_page=100"]))
    if not any(j['conclusion'] == 'success' and any(
            step['name'] == f'Upload {layer} proof receipt' and step['conclusion'] == 'success'
            for step in j.get('steps', [])) for j in jobs['jobs']):
        raise ValueError(f'{layer}: producer job did not succeed')


def cache_path(layer):
    if layer.startswith('lean4-'):
        return Path('spec/lean4/.lake/build').absolute()
    if layer not in LAYERS or layer == 'ctaudit':
        raise ValueError('layer does not use a proof cache')
    suffix = '' if layer.startswith('gobra-') or layer == 'cryptoverif' else '-verified'
    return Path.home() / '.cache' / f'pqc-{layer}{suffix}'


def _prover_binary_digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'missing prover binary for toolchain fingerprint: {path}')
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def toolchain(layer):
    if layer.startswith('lean4-'):
        return Path('spec/lean4/lean-toolchain').read_text().strip()
    if layer.startswith('gobra-'):
        return os.environ['GOBRA_IMAGE']
    go = subprocess.check_output(['go', 'env', 'GOVERSION'], text=True).strip()
    if layer.startswith('binsec-'):
        return go + ':' + os.environ['BINSEC_IMAGE']
    if layer == 'pqctv':
        return go + ':' + subprocess.check_output(['clang', '--version'], text=True).splitlines()[0]
    if layer == 'proverif':
        return go + ':proverif:' + _prover_binary_digest(Path.home() / '.local/pqc-proverif/proverif')
    if layer == 'cryptoverif':
        cv_dir = Path.home() / '.local/pqc-cryptoverif'
        return ':'.join([
            go, 'cryptoverif',
            _prover_binary_digest(cv_dir / 'cryptoverif'),
            _prover_binary_digest(cv_dir / 'default.ocvl'),
            _prover_binary_digest(cv_dir / 'pq.ocvl'),
        ])
    return go


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('key', 'restore', 'seal', 'verify'))
    parser.add_argument('layer', choices=LAYERS, nargs='?')
    args = parser.parse_args()
    env = os.environ
    layer = args.layer
    if args.action == 'verify':
        tree = tree_digest()
        for name in LAYERS:
            data = json.loads(Path(f'receipts/audit-receipt-{name}.json').read_bytes())
            if data['tree_sha256'] != tree:
                raise ValueError(f'{name}: wrong source tree')
            verify(data, name, fingerprint(name, tree + ':' + data['toolchain']), env)
            if data['execution'] != 'fresh':
                origin_receipt(name, data['origin'], env['GITHUB_REPOSITORY'])
        return
    if not layer:
        parser.error('layer is required')
    if args.action == 'key':
        tree = tree_digest()
        version = toolchain(layer)
        key = fingerprint(layer, tree + ':' + version)
        with open(env['GITHUB_ENV'], 'a', encoding='utf-8') as out:
            print(f'PROOF_KEY={key}\nPROOF_TREE={tree}\nPROOF_TOOLCHAIN={version}', file=out)
        return
    if args.action == 'restore':
        path = cache_path(layer)
        if path.resolve() != path:
            raise ValueError('unexpected restore directory')
        ok = restore(path, env['PROOF_KEY'], env['CACHE_HIT'] == 'true', layer=layer, env=env)
        with open(env['GITHUB_ENV'], 'a', encoding='utf-8') as out:
            print(f'PROOF_RESTORED={str(ok).lower()}', file=out)
        return
    path = Path(f'receipts/audit-receipt-{layer}.json')
    receipt = json.loads(path.read_bytes())
    receipt.update(tree_sha256=env['PROOF_TREE'], toolchain=env['PROOF_TOOLCHAIN'])
    seal(receipt, None if layer == 'ctaudit' else cache_path(layer), env['PROOF_KEY'], env)
    path.write_text(json.dumps(receipt, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
