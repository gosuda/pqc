#!/usr/bin/env python3
"""Validate verify/deviations.json schema and cross-layer bijection invariants."""

import argparse
import hashlib
import json
from pathlib import Path
import re

ID_RE = re.compile(r'^[a-z0-9][a-z0-9_.-]*$')
PROSPECTIVE_RE = re.compile(r'^verify/proverif/prospective/[A-Za-z0-9_.-]+\.pv$')

REQUIRED_ENTRY_KEYS = frozenset({
    'id', 'layer', 'component', 'model_or_gate', 'production_code',
    'repo_paths', 'kind', 'security_impact', 'mitigation', 'status',
})
ALLOWED_ENTRY_KEYS = REQUIRED_ENTRY_KEYS | frozenset({'cv_diff_ref'})
STRING_FIELDS = ('component', 'model_or_gate', 'production_code', 'security_impact', 'mitigation')

LAYERS = frozenset({'L0', 'L0b', 'L0c', 'L1', 'L2', 'L3', 'L4', 'L5', 'L6', 'ctaudit', 'governance'})
KINDS = frozenset({'abstracted', 'reordered', 'out_of_scope', 'trust_contract', 'prospective'})
STATUSES = frozenset({'open_accepted', 'mitigated', 'prospective'})


def _unique_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f'duplicate JSON key: {k}')
        out[k] = v
    return out


def _validate_repo_paths(root: Path, entry: dict[str, object], eid: str) -> list[str]:
    paths = entry['repo_paths']
    if not isinstance(paths, list):
        raise ValueError(f'{eid}: repo_paths must be a list')
    if not paths:
        if entry['layer'] != 'governance' and entry['kind'] != 'trust_contract':
            raise ValueError(f'{eid}: empty repo_paths allowed only for governance or trust_contract entries')
        return []
    seen: set[str] = set()
    cleaned: list[str] = []
    for raw in paths:
        if not isinstance(raw, str) or not raw.strip() or raw != raw.strip():
            raise ValueError(f'{eid}: invalid repo_path {raw!r}')
        if raw.startswith('/') or '\\' in raw or '..' in raw.split('/'):
            raise ValueError(f'{eid}: non-normalized repo_path {raw!r}')
        if raw in seen:
            raise ValueError(f'{eid}: duplicate repo_path {raw!r}')
        target = root / raw
        if target.is_symlink() or not target.is_file():
            raise ValueError(f'{eid}: repo_path does not exist as regular file: {raw}')
        seen.add(raw)
        cleaned.append(raw)
    return cleaned


def _validate_entry(root: Path, entry: object, seen_ids: set[str]) -> dict[str, object]:
    if not isinstance(entry, dict):
        raise ValueError('deviation entry must be a JSON object')
    keys = set(entry.keys())
    missing = REQUIRED_ENTRY_KEYS - keys
    extra = keys - ALLOWED_ENTRY_KEYS
    if missing or extra:
        raise ValueError(f'entry schema keys mismatch: missing={sorted(missing)} extra={sorted(extra)}')
    eid = entry['id']
    if not isinstance(eid, str) or not ID_RE.fullmatch(eid):
        raise ValueError(f'invalid deviation id: {eid!r}')
    if eid in seen_ids:
        raise ValueError(f'duplicate deviation id: {eid}')
    seen_ids.add(eid)
    for field in STRING_FIELDS:
        val = entry[field]
        if not isinstance(val, str) or not val.strip():
            raise ValueError(f'{eid}: {field} must be a non-empty string')
    layer, kind, status = entry['layer'], entry['kind'], entry['status']
    if layer not in LAYERS:
        raise ValueError(f'{eid}: invalid layer {layer!r}')
    if kind not in KINDS:
        raise ValueError(f'{eid}: invalid kind {kind!r}')
    if status not in STATUSES:
        raise ValueError(f'{eid}: invalid status {status!r}')
    if (kind == 'prospective') != (status == 'prospective'):
        raise ValueError(f'{eid}: kind=="prospective" iff status=="prospective"')
    _validate_repo_paths(root, entry, eid)
    if 'cv_diff_ref' in entry:
        ref = entry['cv_diff_ref']
        if layer != 'L6' or kind not in {'abstracted', 'reordered'}:
            raise ValueError(f'{eid}: cv_diff_ref only allowed on L6 abstracted/reordered entries')
        if not isinstance(ref, str) or ':' not in ref:
            raise ValueError(f'{eid}: invalid cv_diff_ref {ref!r}')
        cat, text = ref.split(':', 1)
        if not cat.strip() or not text.strip():
            raise ValueError(f'{eid}: cv_diff_ref must be "<category>:<text>"')
    return entry


def check_deviations(
    root: Path,
    *,
    differences: dict[str, list[str]] | None = None,
    cv_diff_ids: dict[tuple[str, str], str] | None = None,
) -> dict[str, object]:
    ledger_path = root / 'verify/deviations.json'
    if ledger_path.is_symlink() or not ledger_path.is_file():
        raise ValueError('verify/deviations.json missing or not a regular file')
    raw = ledger_path.read_bytes()
    data = json.loads(raw, object_pairs_hook=_unique_pairs)
    if not isinstance(data, dict) or set(data.keys()) != {'schema_version', 'entries'}:
        raise ValueError('verify/deviations.json must contain exactly schema_version and entries')
    if type(data['schema_version']) is not int or data['schema_version'] != 1:
        raise ValueError('verify/deviations.json schema_version must be integer 1')
    entries = data['entries']
    if not isinstance(entries, list) or not entries:
        raise ValueError('verify/deviations.json entries must be a non-empty list')

    seen_ids: set[str] = set()
    by_id: dict[str, dict[str, object]] = {}
    prospective_paths: set[str] = set()
    cv_refs: dict[str, str] = {}
    by_layer: dict[str, int] = {}
    by_kind: dict[str, int] = {}
    by_status: dict[str, int] = {}

    for item in entries:
        entry = _validate_entry(root, item, seen_ids)
        eid = str(entry['id'])
        by_id[eid] = entry
        layer = str(entry['layer'])
        kind = str(entry['kind'])
        status = str(entry['status'])
        by_layer[layer] = by_layer.get(layer, 0) + 1
        by_kind[kind] = by_kind.get(kind, 0) + 1
        by_status[status] = by_status.get(status, 0) + 1
        if kind == 'prospective':
            rpaths = entry['repo_paths']
            assert isinstance(rpaths, list)
            if len(rpaths) != 1 or not PROSPECTIVE_RE.fullmatch(rpaths[0]):
                raise ValueError(f'{eid}: prospective entry must list exactly one verify/proverif/prospective/*.pv path')
            if rpaths[0] in prospective_paths:
                raise ValueError(f'{eid}: duplicate prospective path {rpaths[0]}')
            prospective_paths.add(rpaths[0])
        if 'cv_diff_ref' in entry:
            ref = str(entry['cv_diff_ref'])
            if ref in cv_refs:
                raise ValueError(f'{eid}: duplicate cv_diff_ref {ref!r}')
            cv_refs[ref] = eid

    prospective_dir = root / 'verify/proverif/prospective'
    if not prospective_dir.is_dir():
        raise ValueError('verify/proverif/prospective directory missing')
    disk_prospective: set[str] = set()
    for p in sorted(prospective_dir.iterdir()):
        if p.is_symlink() or not p.is_file() or p.suffix != '.pv':
            raise ValueError(f'unexpected non-.pv entry in verify/proverif/prospective: {p.name}')
        disk_prospective.add(p.relative_to(root).as_posix())
    if prospective_paths != disk_prospective:
        raise ValueError(
            f'prospective deviations mismatch disk: ledger={sorted(prospective_paths)} disk={sorted(disk_prospective)}'
        )

    if differences is None or cv_diff_ids is None:
        from check_cryptoverif_traces import CV_DIFF_DEVIATION_IDS, DIFFERENCES
        differences = DIFFERENCES if differences is None else differences
        cv_diff_ids = CV_DIFF_DEVIATION_IDS if cv_diff_ids is None else cv_diff_ids

    expected_refs: dict[str, str] = {}
    for cat, texts in differences.items():
        for text in texts:
            ref = f'{cat}:{text}'
            key = (cat, text)
            if key not in cv_diff_ids:
                raise ValueError(f'CV_DIFF_DEVIATION_IDS missing entry for {ref!r}')
            mapped_id = cv_diff_ids[key]
            if ref in expected_refs:
                raise ValueError(f'duplicate DIFFERENCES entry {ref!r}')
            expected_refs[ref] = mapped_id
    if len(cv_diff_ids) != len(expected_refs):
        extra_keys = set(cv_diff_ids.keys()) - {(c, t) for c, ts in differences.items() for t in ts}
        raise ValueError(f'CV_DIFF_DEVIATION_IDS has unreferenced entries: {sorted(extra_keys)}')
    if cv_refs != expected_refs:
        missing_refs = sorted(set(expected_refs) - set(cv_refs))
        extra_refs = sorted(set(cv_refs) - set(expected_refs))
        mismatched = sorted(r for r in set(expected_refs) & set(cv_refs) if cv_refs[r] != expected_refs[r])
        raise ValueError(
            f'cv_diff_ref bijection failed: missing={missing_refs} extra={extra_refs} id_mismatch={mismatched}'
        )
    for ref, eid in cv_refs.items():
        cat = ref.split(':', 1)[0]
        kind = str(by_id[eid]['kind'])
        want_kind = 'reordered' if cat == 'reordered' else 'abstracted'
        if kind != want_kind:
            raise ValueError(f'{eid}: cv_diff_ref category {cat!r} requires kind={want_kind!r}, got {kind!r}')

    _check_dh_pair_bijection(root, entries)
    _check_cmt4_transcript_bijection(root, entries)

    return {
        'schema_version': 1,
        'count': len(entries),
        'by_layer': dict(sorted(by_layer.items())),
        'by_kind': dict(sorted(by_kind.items())),
        'by_status': dict(sorted(by_status.items())),
        'sha256': hashlib.sha256(raw).hexdigest(),
    }


def _check_dh_pair_bijection(root: Path, entries: list[object]) -> None:
    sched_path = root / 'verify/proverif/generated/ssa-schedule.json'
    if not sched_path.is_file():
        raise ValueError(f'missing {sched_path.relative_to(root)} for dh_pair deviation cross-check')
    sched = json.loads(sched_path.read_text(encoding='utf-8'))
    sched_dh_pair: set[str] = set()
    models = sched.get('models', {})
    if not isinstance(models, dict):
        raise ValueError('ssa-schedule.json models must be a JSON object')
    for name, m in models.items():
        if isinstance(m, dict) and m.get('dh_encoding') == 'dh_pair':
            fname = name if name.endswith('.pv') else f'{name}.pv'
            sched_dh_pair.add(f'verify/proverif/generated/{fname}')
    ledger_dh_pair: set[str] = set()
    for item in entries:
        if not isinstance(item, dict):
            continue
        if item.get('layer') != 'L5' or 'dh_pair' not in str(item.get('id', '')):
            continue
        for p in item.get('repo_paths', []):
            if str(p).startswith('verify/proverif/generated/') and str(p).endswith('.pv'):
                ledger_dh_pair.add(str(p))
    if sched_dh_pair != ledger_dh_pair:
        raise ValueError(
            f'dh_pair deviations mismatch ssa-schedule.json: '
            f'unregistered={sorted(sched_dh_pair - ledger_dh_pair)} '
            f'stale={sorted(ledger_dh_pair - sched_dh_pair)}'
        )


def _check_cmt4_transcript_bijection(root: Path, entries: list[object]) -> None:
    sched_path = root / 'verify/proverif/generated/ssa-schedule.json'
    if not sched_path.is_file():
        raise ValueError(f'missing {sched_path.relative_to(root)} for cmt4_plaintext deviation cross-check')
    sched = json.loads(sched_path.read_text(encoding='utf-8'))
    models = sched.get('models', {})
    if not isinstance(models, dict):
        raise ValueError('ssa-schedule.json models must be a JSON object')
    sched_cmt4: set[str] = set()
    for name, m in models.items():
        if isinstance(m, dict) and m.get('transcript_digest') == 'cmt4_plaintext':
            fname = name if name.endswith('.pv') else f'{name}.pv'
            sched_cmt4.add(f'verify/proverif/generated/{fname}')
    ledger_cmt4: set[str] = set()
    for item in entries:
        if not isinstance(item, dict):
            continue
        if item.get('id') != 'pv.cascade.cmt4_plaintext_transcript_digest':
            continue
        for p in item.get('repo_paths', []):
            if str(p).startswith('verify/proverif/generated/') and str(p).endswith('.pv'):
                ledger_cmt4.add(str(p))
    if sched_cmt4 != ledger_cmt4:
        raise ValueError(
            f'cmt4_plaintext transcript deviations mismatch ssa-schedule.json: '
            f'unregistered={sorted(sched_cmt4 - ledger_cmt4)} '
            f'stale={sorted(ledger_cmt4 - sched_cmt4)}'
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path('.'))
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    summary = check_deviations(args.root.resolve())
    if args.out:
        args.out.write_text(json.dumps(summary, sort_keys=True, indent=2) + '\n', encoding='utf-8')
    print(f"PASS: verify/deviations.json ({summary['count']} entries across {len(summary['by_layer'])} layers)")


if __name__ == '__main__':
    main()
