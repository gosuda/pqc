#!/usr/bin/env python3
"""Inventory elaborated refinement statements and compare them to a reviewed reference."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from check_lean_baseline import unique_object
from check_lean_nonvacuity import parse_lean_file

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / 'spec' / 'lean4' / 'TrustInventory.lean'
FORMAT = 1
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound', 'Lean.ofReduceBool'}


def requests(lean_root: Path) -> list[tuple[str, list[str]]]:
    modules = []
    seen = set()
    for path in sorted((lean_root / 'Spec' / 'Refinement').rglob('*.lean')):
        mod = '.'.join(path.relative_to(lean_root).with_suffix('').parts)
        names = []
        for decl in parse_lean_file(path).theorems:
            if not decl.is_private:
                name = decl.qualified_name
                if name in seen:
                    raise ValueError(f'duplicate public theorem: {name}')
                seen.add(name)
                names.append(name)
        modules.append((mod, sorted(names)))
    if not seen:
        raise ValueError('no public refinement theorems found')
    return modules


def run_lean(command: list[str], cwd: Path, **kwargs) -> None:
    result = subprocess.run(command, cwd=cwd, text=True, stderr=subprocess.PIPE, **kwargs)
    if result.returncode:
        raise ValueError(f'{" ".join(command[:3])} failed ({result.returncode}):\n'
                         f'{result.stdout or ""}{result.stderr}')


def canonical_json(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=True, separators=(',', ':'), sort_keys=True).encode('ascii')


def read_kernel_inventory(lines, modules, pin: str) -> dict:
    nodes = {}
    roots = {}
    toolchain = None
    for line in lines:
        match json.loads(line):
            case ['toolchain', version, commit] if toolchain is None:
                toolchain = {'pin': pin, 'version': version, 'commit': commit}
            case ['theorem', name, root, axioms] if name not in roots:
                roots[name] = (root, axioms)
            case ['node', key, deps, data, axiom] if key not in nodes:
                nodes[key] = (deps, hashlib.sha256(canonical_json(data)).digest(), axiom)
            case _:
                raise ValueError('unexpected Lean inventory record')
    expected = {name for _, names in modules for name in names}
    if not expected or roots.keys() != expected or toolchain is None:
        raise ValueError('incomplete Lean inventory')

    theorems = {}
    for name, (key, axioms) in roots.items():
        seen = set()
        pending = [key]
        assumptions = set(axioms)
        while pending:
            dep = pending.pop()
            if dep in seen:
                continue
            seen.add(dep)
            if dep not in nodes:
                raise ValueError(f'{name}: missing kernel dependency {dep}')
            children, _, axiom = nodes[dep]
            pending.extend(children)
            if axiom is not None:
                assumptions.add(axiom)

        # A canonical set of identity/content pairs handles arbitrary mutual cycles.
        digest = hashlib.sha256(b'pqc-lean-closure-v1\0')
        digest.update(canonical_json(key))
        for dep in sorted(seen):
            digest.update(canonical_json(dep))
            digest.update(nodes[dep][1])
        theorems[name] = {'sha256': digest.hexdigest(), 'axioms': sorted(assumptions)}
    return {'format': FORMAT, 'toolchain': toolchain, 'theorems': theorems}


def generate(root: Path) -> dict:
    lean_root = root / 'spec' / 'lean4'
    modules = requests(lean_root)
    # Rebuild through Lake even when the output is only used for review. Reading
    # stale oleans would miss the very definition-only changes this gate checks.
    run_lean(['lake', 'build', *(f'+{module}' for module, _ in modules)], lean_root,
             stdout=subprocess.PIPE)
    pin = (lean_root / 'lean-toolchain').read_text(encoding='utf-8').strip()
    with tempfile.TemporaryDirectory() as directory:
        raw = Path(directory) / 'kernel.jsonl'
        run_lean(['lake', 'env', 'lean', '--run', str(CHECKER), str(raw)], lean_root,
                 input=json.dumps(modules) + '\n', stdout=subprocess.PIPE)
        with raw.open(encoding='utf-8') as lines:
            inventory = read_kernel_inventory(lines, modules, pin)
    validate(inventory)
    return inventory


def validate(inventory: object) -> None:
    if not isinstance(inventory, dict) or inventory.get('format') != FORMAT:
        raise ValueError(f'expected Lean closure inventory format {FORMAT}')
    toolchain = inventory.get('toolchain')
    if not isinstance(toolchain, dict) or set(toolchain) != {'pin', 'version', 'commit'} or any(
        not isinstance(value, str) or not value for value in toolchain.values()
    ):
        raise ValueError('missing Lean toolchain identity')
    theorems = inventory.get('theorems')
    if not isinstance(theorems, dict) or not theorems:
        raise ValueError('expected nonempty theorem inventory')
    for theorem, entry in sorted(theorems.items()):
        if not theorem or not isinstance(entry, dict):
            raise ValueError(f'invalid theorem entry: {theorem}')
        digest, axioms = entry.get('sha256'), entry.get('axioms')
        if not isinstance(digest, str) or re.fullmatch(r'[0-9a-f]{64}', digest) is None:
            raise ValueError(f'invalid SHA-256 fingerprint: {theorem}')
        if not isinstance(axioms, list) or any(not isinstance(a, str) for a in axioms) or axioms != sorted(set(axioms)):
            raise ValueError(f'invalid axiom set: {theorem}')
        denied = sorted(set(axioms) - ALLOWED_AXIOMS)
        if denied:
            raise ValueError(f'{theorem}: disallowed axioms: {", ".join(denied)}')


def load(path: Path) -> dict:
    try:
        inventory = json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=unique_object)
        validate(inventory)
    except (OSError, ValueError) as exc:
        raise ValueError(f'{path}: {exc}') from exc
    return inventory


def differences(reference: dict, current: dict) -> list[str]:
    changes = []
    if reference['toolchain'] != current['toolchain']:
        changes.append(f'changed toolchain: {reference["toolchain"]} -> {current["toolchain"]}')
    old, new = reference['theorems'], current['theorems']
    changes.extend(f'missing theorem: {name}' for name in sorted(old.keys() - new.keys()))
    changes.extend(f'added theorem: {name}' for name in sorted(new.keys() - old.keys()))
    for name in sorted(old.keys() & new.keys()):
        if old[name]['sha256'] != new[name]['sha256']:
            changes.append(f'{name}: changed closure {old[name]["sha256"]} -> {new[name]["sha256"]}')
        if old[name]['axioms'] != new[name]['axioms']:
            changes.append(f'{name}: changed axioms {old[name]["axioms"]} -> {new[name]["axioms"]}')
    return changes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT, help='project tree to inspect (default: this checkout)')
    parser.add_argument('--out', type=Path, help='write the candidate JSON inventory here')
    parser.add_argument('--reference', type=Path, help='compare against an independently reviewed inventory')
    parser.add_argument('--current', type=Path, help='compare an existing candidate rather than invoking Lean')
    args = parser.parse_args(argv)
    if not (args.out or args.reference) or (args.current and not args.reference):
        parser.error('provide --out or --reference; --current requires --reference')
    if args.out and args.reference and (
        args.out.resolve() == args.reference.resolve() or args.out.exists() and args.reference.exists()
        and args.out.samefile(args.reference)
    ):
        parser.error('--out must not overwrite --reference')
    try:
        reference = load(args.reference) if args.reference else None
        current = load(args.current) if args.current else generate(args.root.resolve())
        if args.out:
            args.out.write_text(json.dumps(current, indent=2, sort_keys=True) + '\n', encoding='utf-8')
        if reference:
            changes = differences(reference, current)
            if changes:
                print('Lean closure mismatch; review specification changes:\n' + '\n'.join(changes), file=sys.stderr)
                return 1
    except (OSError, ValueError) as exc:
        print(f'Lean closure: {exc}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
