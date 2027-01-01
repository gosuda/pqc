#!/usr/bin/env python3
"""Compare the reviewed Lean sources and public refinement statements with v0.3.0."""

import hashlib
import json
from pathlib import Path

from check_lean_nonvacuity import is_rule1_independent_spec_file, parse_lean_file

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / 'scripts' / 'lean_baseline.json'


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


def main(root: Path = ROOT, manifest: Path = BASELINE) -> None:
    baseline = json.loads(manifest.read_text(encoding='utf-8'))
    expected = baseline['sha256']
    current = fingerprints(root / 'spec' / 'lean4' / 'Spec')
    changed = sorted(k for k in expected.keys() | current.keys() if expected.get(k) != current.get(k))
    if changed or not expected:
        raise SystemExit('Lean baseline mismatch; review specification changes:\n' + '\n'.join(changed))
    print(f"Lean source baseline {baseline['revision']}: {len(current)} fingerprints match")


if __name__ == '__main__':
    main()
