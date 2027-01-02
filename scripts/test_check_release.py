import json
import tempfile
import unittest
from pathlib import Path

from bench_public import budgets, validate_budget
from check_revision import BASE, fingerprint
from check_release import EXCHANGE_FIELDS, external_contract, JOBS, PLATFORMS, check_jobs, check_review, check_target_inputs, check_targets, verify_costs, verify_external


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

    def test_platform_characteristics_and_coverage(self):
        rows = []
        for target in sorted(PLATFORMS):
            system, arch = target.split('/')
            rows.append(dict(goos=system, goarch=arch, packages=['consumer'], tags=[], dispatch=[],
                             word_bits=32 if arch == '386' else 64,
                             endian='big' if arch in ('ppc64', 's390x') else 'little'))
        report = {'go': 'go1.27.5', 'targets': rows}
        check_targets(report, '1.27', [])
        for bad in (rows[:-1], rows[:-1] + rows[:1],
                    [dict(row, word_bits=64) for row in rows],
                    [dict(row, endian='little') for row in rows]):
            with self.assertRaises(ValueError):
                check_targets(dict(report, targets=bad), '1.27', [])
        with self.assertRaises(ValueError):
            check_targets(report, '1.27', ['purego'])

    def test_dispatch_and_source_changes_require_review(self):
        rule = dict(name='accelerated', package='local', file='compute.go', function='compute',
                    predicate='hasCPU', on_true=['accelerated'], on_false=['generic'])
        site = dict(rule, file='local/compute.go', function='local.compute')
        packages = [{'path': 'local', 'files': [{'name': 'compute.go', 'sha256': 'a' * 64}]}]
        target = dict(goarch='amd64', goos='linux', tags=[], dispatch=[site], packages=packages)
        report = dict(go='go1.27.5', targets=[target])
        pinned = {'go1.27.5/linux/amd64/default': fingerprint(packages)}
        check_target_inputs(report, [rule], pinned)
        for changes in ({'packages': []}, {'dispatch': []}, {'dispatch': [site, site]},
                        {'dispatch': [dict(site, predicate='always')]},
                        {'dispatch': [dict(site, on_false=['accelerated'])]}):
            with self.subTest(change=changes), self.assertRaises(ValueError):
                check_target_inputs(dict(report, targets=[dict(target, **changes)]), [rule], pinned)
        packages[0]['files'][0]['sha256'] = 'f' * 64
        with self.assertRaisesRegex(ValueError, 'source'):
            check_target_inputs(report, [rule], pinned)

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
        records = [dict(zip(EXCHANGE_FIELDS, row, strict=True), passed=True) for row in sorted(external_contract())]
        self.assertEqual(len(records), 428)
        report = {'cases': records, 'complete': True}
        verify_external(report)
        for key in (*EXCHANGE_FIELDS, 'passed'):
            with self.subTest(field=key), self.assertRaises(ValueError):
                verify_external(dict(report, cases=[*records[:-1], dict(records[-1], **{key: ''})]))
        with self.assertRaises(ValueError):
            verify_external(dict(report, cases=[*records[:-1], records[0]]))
        for missing in (dict(report, complete=False), dict(report, cases=records[:-1])):
            with self.assertRaises(ValueError):
                verify_external(missing)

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
