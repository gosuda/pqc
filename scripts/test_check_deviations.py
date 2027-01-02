"""Regression tests for verify/deviations.json schema and bijection invariants."""

import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from check_cryptoverif_traces import CV_DIFF_DEVIATION_IDS, DIFFERENCES
from check_deviations import check_deviations

REPO_ROOT = Path(__file__).resolve().parents[1]


class DeviationsLedgerTests(unittest.TestCase):
    def _clone_root(self) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        dst = Path(tmp.name)
        ledger = json.loads((REPO_ROOT / 'verify/deviations.json').read_text(encoding='utf-8'))
        (dst / 'verify/proverif/generated').mkdir(parents=True)
        shutil.copy2(REPO_ROOT / 'verify/deviations.json', dst / 'verify/deviations.json')
        shutil.copy2(
            REPO_ROOT / 'verify/proverif/generated/ssa-schedule.json',
            dst / 'verify/proverif/generated/ssa-schedule.json',
        )
        shutil.copytree(REPO_ROOT / 'verify/proverif/prospective', dst / 'verify/proverif/prospective')
        for entry in ledger['entries']:
            for rel in entry['repo_paths']:
                target = dst / rel
                if not target.exists():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_text('stub\n', encoding='utf-8')
        return dst

    def _mutate(self, root: Path, fn) -> dict:
        path = root / 'verify/deviations.json'
        data = json.loads(path.read_text(encoding='utf-8'))
        fn(data)
        path.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
        return data

    def test_real_repo_passes(self) -> None:
        summary = check_deviations(REPO_ROOT)
        self.assertEqual(summary['schema_version'], 1)
        self.assertGreaterEqual(summary['count'], 30)
        self.assertEqual(summary['by_kind']['prospective'], 3)
        self.assertEqual(summary['by_status']['prospective'], 3)

    def test_rejects_unknown_and_missing_keys(self) -> None:
        root = self._clone_root()
        self._mutate(root, lambda d: d['entries'][0].__setitem__('extra_field', 'bad'))
        with self.assertRaisesRegex(ValueError, 'extra'):
            check_deviations(root)

        root2 = self._clone_root()
        self._mutate(root2, lambda d: d['entries'][0].pop('mitigation'))
        with self.assertRaisesRegex(ValueError, 'missing'):
            check_deviations(root2)

    def test_rejects_duplicate_and_invalid_ids(self) -> None:
        root = self._clone_root()
        self._mutate(root, lambda d: d['entries'].append(copy.deepcopy(d['entries'][-1])))
        with self.assertRaisesRegex(ValueError, 'duplicate deviation id'):
            check_deviations(root)

        root2 = self._clone_root()
        self._mutate(root2, lambda d: d['entries'][-1].__setitem__('id', 'Bad_ID'))
        with self.assertRaisesRegex(ValueError, 'invalid deviation id'):
            check_deviations(root2)

    def test_rejects_missing_repo_path_and_non_governance_empty_paths(self) -> None:
        root = self._clone_root()
        self._mutate(root, lambda d: d['entries'][3]['repo_paths'].append('does/not/exist.go'))
        with self.assertRaisesRegex(ValueError, 'does not exist'):
            check_deviations(root)

        root2 = self._clone_root()
        self._mutate(root2, lambda d: d['entries'][3].__setitem__('repo_paths', []))
        with self.assertRaisesRegex(ValueError, 'empty repo_paths'):
            check_deviations(root2)

    def test_prospective_iff_and_disk_bijection(self) -> None:
        root = self._clone_root()
        self._mutate(root, lambda d: d['entries'][0].__setitem__('status', 'open_accepted'))
        with self.assertRaisesRegex(ValueError, 'prospective'):
            check_deviations(root)

        root2 = self._clone_root()
        (root2 / 'verify/proverif/prospective/untracked.pv').write_text('(* stray *)\n', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'prospective deviations mismatch'):
            check_deviations(root2)

    def test_cv_diff_ref_scope_and_bijection(self) -> None:
        root = self._clone_root()
        self._mutate(root, lambda d: d['entries'][-1].__setitem__('cv_diff_ref', 'abstracted:wrong'))
        with self.assertRaisesRegex(ValueError, 'cv_diff_ref only allowed'):
            check_deviations(root)

        root2 = self._clone_root()
        def drop_one_cv_ref(d):
            for e in d['entries']:
                if 'cv_diff_ref' in e:
                    del e['cv_diff_ref']
                    return
        self._mutate(root2, drop_one_cv_ref)
        with self.assertRaisesRegex(ValueError, 'bijection failed'):
            check_deviations(root2)

        bad_diffs = copy.deepcopy(DIFFERENCES)
        bad_diffs['abstracted'].append('unmapped difference')
        with self.assertRaisesRegex(ValueError, 'CV_DIFF_DEVIATION_IDS missing'):
            check_deviations(REPO_ROOT, differences=bad_diffs, cv_diff_ids=CV_DIFF_DEVIATION_IDS)

    def test_rejects_bad_schema_version_and_duplicate_json_key(self) -> None:
        root = self._clone_root()
        self._mutate(root, lambda d: d.__setitem__('schema_version', True))
        with self.assertRaisesRegex(ValueError, 'schema_version'):
            check_deviations(root)

        root2 = self._clone_root()
        (root2 / 'verify/deviations.json').write_text('{"schema_version": 1, "schema_version": 1, "entries": []}', encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            check_deviations(root2)

    def test_dh_pair_bijection_against_ssa_schedule(self) -> None:
        root = self._clone_root()
        sched_path = root / 'verify/proverif/generated/ssa-schedule.json'
        sched = json.loads(sched_path.read_text(encoding='utf-8'))
        sched['models']['unregistered_dh_pair_model'] = {'dh_encoding': 'dh_pair'}
        sched_path.write_text(json.dumps(sched), encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'dh_pair deviations mismatch'):
            check_deviations(root)

        root2 = self._clone_root()
        self._mutate(
            root2,
            lambda d: d.__setitem__(
                'entries',
                [e for e in d['entries'] if e['id'] != 'pv.cascade.dh_pair_ik_3stage'],
            ),
        )
        with self.assertRaisesRegex(ValueError, 'dh_pair deviations mismatch'):
            check_deviations(root2)

    def test_cmt4_transcript_bijection_against_ssa_schedule(self) -> None:
        root = self._clone_root()
        sched_path = root / 'verify/proverif/generated/ssa-schedule.json'
        sched = json.loads(sched_path.read_text(encoding='utf-8'))
        sched['models']['unregistered_cmt4_model'] = {'transcript_digest': 'cmt4_plaintext'}
        sched_path.write_text(json.dumps(sched), encoding='utf-8')
        with self.assertRaisesRegex(ValueError, 'cmt4_plaintext transcript deviations mismatch'):
            check_deviations(root)

        root2 = self._clone_root()
        self._mutate(
            root2,
            lambda d: d.__setitem__(
                'entries',
                [e for e in d['entries'] if e['id'] != 'pv.cascade.cmt4_plaintext_transcript_digest'],
            ),
        )
        with self.assertRaisesRegex(ValueError, 'cmt4_plaintext transcript deviations mismatch'):
            check_deviations(root2)


if __name__ == '__main__':
    unittest.main()
