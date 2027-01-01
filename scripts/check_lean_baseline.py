#!/usr/bin/env python3
"""Check Lean sources and public refinement statements against the reviewed inventories."""

import hashlib
import json
from pathlib import Path

from check_lean_nonvacuity import is_rule1_independent_spec_file, parse_lean_file

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / 'scripts' / 'lean_baseline.json'
ADDITIONS = ROOT / 'scripts' / 'lean_additions.json'
MISMATCH = 'Lean baseline mismatch; review specification changes:\n'


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fingerprints(spec: Path) -> dict[str, str]:
    result = {}
    for path in sorted(spec.rglob('*.lean')):
        rel = path.relative_to(spec).as_posix()
        if is_rule1_independent_spec_file(path, spec) or rel in ('GoModel/Runtime.lean', 'GoModel/StdCrypto.lean'):
            result[rel] = digest(path.read_bytes())
        elif rel.startswith('Refinement/'):
            parsed = parse_lean_file(path)
            lines = parsed.code_no_comments.splitlines()
            for decl in parsed.theorems:
                if decl.is_private:
                    continue
                key = f'{rel}:{decl.qualified_name}'
                if key in result:
                    raise ValueError(f'duplicate theorem: {key}')
                # The parser masks literals to find the proof delimiter. Hash
                # the same span in the original text so literal changes count.
                i = decl.line - 1
                count = decl.signature.count('\n') + 1
                statement = '\n'.join(lines[i:i + count])[:len(decl.signature)]
                result[key] = digest(statement.rstrip().encode())
    return result


def unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'duplicate JSON key: {key}')
        result[key] = value
    return result


def load_inventory(path: Path) -> tuple[str, dict[str, str]]:
    try:
        inventory = json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=unique_object)
        revision = inventory['revision']
        entries = inventory['sha256']
        if not isinstance(revision, str) or not revision or not isinstance(entries, dict) or not entries:
            raise ValueError('expected a nonempty revision and sha256 map')
        for key, value in entries.items():
            if not isinstance(value, str) or len(value) != 64 or any(c not in '0123456789abcdef' for c in value):
                raise ValueError(f'invalid SHA-256 fingerprint: {key}')
    except (OSError, KeyError, TypeError, ValueError) as exc:
        raise SystemExit(f'{MISMATCH}{path.name}: {exc}') from exc
    return revision, entries


def main(root: Path = ROOT, manifest: Path = BASELINE, additions_manifest: Path = ADDITIONS) -> None:
    baseline_revision, baseline = load_inventory(manifest)
    additions_revision, additions = load_inventory(additions_manifest)
    overlap = sorted(baseline.keys() & additions.keys())
    if overlap:
        raise SystemExit(f'{MISMATCH}duplicate fingerprints across inventories:\n' + '\n'.join(overlap))
    expected = baseline | additions
    current = fingerprints(root / 'spec' / 'lean4' / 'Spec')
    changed = sorted(k for k in expected.keys() | current.keys() if expected.get(k) != current.get(k))
    if changed:
        raise SystemExit(MISMATCH + '\n'.join(changed))
    print(f'Lean source baseline {baseline_revision}: {len(baseline)} original + '
          f'{len(additions)} additions ({additions_revision}) = {len(current)} fingerprints match')


if __name__ == '__main__':
    main()
