import json
import tempfile
import unittest
from pathlib import Path

from bench_public import budgets, validate_budget
from check_revision import BASE, fingerprint
from check_release import JOBS, check_jobs, check_review, verify_costs, verify_external


class ReleaseTests(unittest.TestCase):
    def test_required_jobs(self):
        jobs = {name: {'result': 'success'} for name in JOBS}
        check_jobs(jobs)
        for name in ('test-linux-amd64-race', 'audit-gate', 'independent-review', 'byte-exchange', 'consumer-evidence'):
            with self.subTest(job=name):
                missing = jobs.copy()
                del missing[name]
                with self.assertRaises(ValueError):
                    check_jobs(missing)
                for result in ('skipped', 'cancelled', 'failure'):
                    with self.assertRaises(ValueError):
                        check_jobs({**jobs, name: {'result': result}})

    def test_buffer_coverage_and_zero_allocation_are_mandatory(self):
        samples = {str(i): {'B/op': 0, 'ns/op': 10, 'allocs/op': 0} for i in range(88)}
        after = dict(samples, **{'0': {'B/op': 32, 'ns/op': 20, 'allocs/op': 1}})
        with self.assertRaisesRegex(ValueError, 'lost zero allocation'):
            verify_costs(samples, after)
        del after['0']
        with self.assertRaisesRegex(ValueError, 'incomplete'):
            verify_costs(samples, after)

    def test_missing_or_replaced_zero_path(self):
        zero, measured, _ = budgets()
        samples = {k: {'B/op': 0, 'allocs/op': 0} for k in zero | measured}
        validate_budget(samples, False)
        name = 'ed448/SeedTo/immediate'
        samples[name] = {'B/op': 64, 'allocs/op': 1}
        with self.assertRaisesRegex(ValueError, 'nonzero cost'):
            validate_budget(samples, False)
        samples['replacement'] = samples.pop(name)
        with self.assertRaisesRegex(ValueError, 'wrong API benchmark names'):
            validate_budget(samples, False)

    def test_interop_requires_operations_and_directions(self):
        records = [dict(algorithm='ML-KEM-768', operation='decapsulate', implementation=lib,
                        version='1', format='raw', direction='receive', passed=True) for lib in ('a', 'b', 'c')]
        verify_external({'cases': records})
        for field in ('algorithm', 'operation', 'implementation', 'version', 'format', 'direction', 'passed'):
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify_external({'cases': [*records[:2], dict(records[2], **{field: ''})]})

    def test_review_must_match_pin_and_current_inventory(self):
        env = dict(GITHUB_REPOSITORY='example/project', REVIEW_REPO='example/checks', REVIEW_SHA='2' * 40)
        source = 'example/checks@' + '2' * 40
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaises(ValueError):
                check_review(root, env)
            approval = root / 'specification-approval'
            approval.mkdir()
            inputs = root / 'review-inputs'
            inputs.mkdir()
            (approval / 'review-source.txt').write_text(source + '\n')
            data = {'base': BASE, 'bindings': {'gate': 'checksum'}}
            data['sha256'] = fingerprint(data['bindings'])
            (inputs / 'candidate-review.json').write_text(json.dumps(data))
            decision = dict(base=BASE, decision='APPROVED', sha256=data['sha256'], review_source=source,
                            approval_sha256='a' * 64)
            file = approval / 'reviewed.json'
            file.write_text(json.dumps(decision))
            self.assertEqual(check_review(root, env), decision)
            for key, value in [('review_source', 'wrong'), ('sha256', 'b' * 64),
                               ('approval_sha256', 'bad'), ('decision', 'PENDING'), ('base', 'f' * 40)]:
                file.write_text(json.dumps(dict(decision, **{key: value})))
                with self.subTest(key=key), self.assertRaises(ValueError):
                    check_review(root, env)
            file.write_text(json.dumps(decision))
            for candidate in (dict(data, bindings={'gate': 'changed'}), dict(data, base='f' * 40),
                              dict(data, sha256='c' * 64)):
                (inputs / 'candidate-review.json').write_text(json.dumps(candidate))
                with self.subTest(candidate=candidate), self.assertRaises(ValueError):
                    check_review(root, env)
                (inputs / 'candidate-review.json').write_text(json.dumps(data))
            for bad in (dict(env, REVIEW_REPO='Example/Project'), dict(env, REVIEW_SHA='f' * 39),
                        dict(env, REVIEW_SHA='f' * 40), dict(env, REVIEW_REPO='example/another'),
                        {k: v for k, v in env.items() if k != 'REVIEW_SHA'},
                        {k: v for k, v in env.items() if k != 'REVIEW_REPO'}):
                with self.subTest(env=bad), self.assertRaises(ValueError):
                    check_review(root, bad)
            for path in (inputs / 'candidate-review.json', approval / 'review-source.txt', file):
                original = path.read_bytes()
                path.unlink()
                with self.subTest(missing=path.name), self.assertRaises((ValueError, FileNotFoundError)):
                    check_review(root, env)
                path.write_bytes(original)
            for repo, sha in [('example/checks', 'f' * 40), ('example/project', '2' * 40)]:
                (approval / 'review-source.txt').write_text(f'{repo}@{sha}\n')
                with self.subTest(source=repo), self.assertRaises(ValueError):
                    check_review(root, env)
