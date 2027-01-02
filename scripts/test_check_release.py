import json
import tempfile
import unittest
from pathlib import Path

from bench_public import budgets, source as bench_source, validate_budget
from check_api_surface import API_BASE, verify as verify_api_surface
from check_cascade_schedule import STAGES
from check_cryptoverif_traces import (
    COMMON,
    DIFFERENCES,
    check_domains,
    check_model_domain_comments,
    check_oracle_distinctness,
    check_ssa_projection,
    match,
    model_roles,
)
from check_protocol_traces import DELEGATE, DIRECT, IK, MODELS, SEALBOX_STREAM, ik_flight, sealbox_stream_role, stream_role
from check_revision import BASE, fingerprint
from check_release import (
    EXCHANGE_FIELDS,
    JOBS,
    PLATFORMS,
    ROOT,
    check_jobs,
    check_review,
    check_target_inputs,
    check_targets,
    external_contract,
    verify_api,
    verify_costs,
    verify_external,
    verify_protocols,
)
from cv_inventory import inventory
from cv_replay import SUITES, schedule
from protocol_roles import check_roles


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

    def test_api_surface_v040_baseline_and_single_go127_toolchain(self):
        self.assertEqual(API_BASE, 'bab0946310123654cb3a02791d4d686a4b97c5b0')
        self.assertNotEqual(API_BASE, BASE)
        with tempfile.TemporaryDirectory() as tmp:
            for bad_api in ({}, {'1.26': 'a' * 64}, {'1.26': 'a' * 64, '1.27': 'a' * 64}):
                with self.assertRaisesRegex(ValueError, 'missing public API toolchain'):
                    verify_api(Path(tmp), bad_api)
        before = {
            'gosuda.org/pqc/curve/x448.PrivateKey.ECDH': 'func(*PublicKey) ([]byte, error)',
            'gosuda.org/pqc/curve/x448.PrivateKey.ECDHTo': 'func([]byte, *PublicKey) error',
            'gosuda.org/pqc/curve/ed448.PrivateKey.Sign': 'func([]byte) ([]byte, error)',
            'gosuda.org/pqc/curve/ed448.PrivateKey.SignWithOptions': 'func([]byte, Options) ([]byte, error)',
            'gosuda.org/pqc/curve/ed448.PrivateKey.SignWithContextTo': 'func([]byte, []byte, []byte) error',
            'gosuda.org/pqc/curve/ed448.PrivateKey.SignPreHash': 'func([]byte, []byte) ([]byte, error)',
            'gosuda.org/pqc/curve/ed448.PrivateKey.SignPreHashTo': 'func([]byte, []byte, []byte) error',
            'gosuda.org/pqc/sign/exp/faest.PrivateKey.SeedTo': 'func([]byte) error',
        }
        after = {k: v for k, v in before.items() if not k.endswith(('ECDHTo', 'SignWithContextTo', 'SignPreHashTo'))}
        approved = {
            'gosuda.org/pqc/curve/x448.PrivateKey.ECDHTo': ['gosuda.org/pqc/curve/x448.PrivateKey.ECDH'],
            'gosuda.org/pqc/curve/ed448.PrivateKey.SignWithContextTo': [
                'gosuda.org/pqc/curve/ed448.PrivateKey.Sign',
                'gosuda.org/pqc/curve/ed448.PrivateKey.SignWithOptions',
            ],
            'gosuda.org/pqc/curve/ed448.PrivateKey.SignPreHashTo': ['gosuda.org/pqc/curve/ed448.PrivateKey.SignPreHash'],
        }
        record = {'before_sha256': fingerprint(before), 'after_sha256': fingerprint(after)}
        self.assertEqual(verify_api_surface(before, after, record, approved), 3)
        after_extra_removal = {k: v for k, v in after.items() if not k.endswith('.Sign')}
        with self.assertRaisesRegex(ValueError, 'unmapped API changes'):
            verify_api_surface(before, after_extra_removal,
                               {'before_sha256': fingerprint(before), 'after_sha256': fingerprint(after_extra_removal)},
                               approved)
        _, _, direct = budgets()
        v040_src = bench_source(False, direct, baseline_v040=True)
        v100_src = bench_source(False, direct, baseline_v040=False)
        self.assertIn('sk.ECDHTo(out,pk)', v040_src)
        self.assertIn('sk.SignWithContextTo(out,msg,ctx)', v040_src)
        self.assertIn('sk.SignPreHashTo(out,msg,ctx)', v040_src)
        self.assertIn('ctx:=[]byte("pqc-bench-ctx")', v040_src)
        self.assertIn('sk.ECDH(pk)', v100_src)
        self.assertIn('sk.SignWithOptions(msg,ed448.Options{Context:"pqc-bench-ctx"})', v100_src)
        self.assertIn('sk.SignPreHash(msg,ctx)', v100_src)

    def test_verify_protocols_checks_four_models_ssa_schedule_and_cv_domains(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pv_dir = root / 'protocol-correspondence'
            cv_dir = root / 'cryptoverif-correspondence'
            pv_dir.mkdir()
            cv_dir.mkdir()

            pv_models = {
                name: check_roles((MODELS / (name + '.pv')).read_text(encoding='utf-8'), name)
                for name in (IK, DIRECT, DELEGATE, SEALBOX_STREAM)
            }
            pv_exec = {}
            for suite in (0x24, 0x25):
                for step in (0, 1):
                    for direction in ('send', 'receive'):
                        pv_exec[f'{suite} ik {step} {direction}'] = [ik_flight(step, direction == 'send')]
                    read = ik_flight(step, False)
                    pv_exec[f'{suite} reject {step}'] = [read[:read.index('open') + 1]]
            for suite in (0x44, 0x45):
                for mode in ('direct', 'delegate'):
                    prefix = f'{suite} {mode} '
                    pv_exec[prefix + 'send'] = [stream_role(mode == 'delegate', True)]
                    read = stream_role(mode == 'delegate', False)
                    pv_exec[prefix + 'receive'] = [read, read]
                    pv_exec[prefix + 'reject'] = [read[:read.index('frame 1 1 0 false')]]
            for suite in (0x31, 0x32):
                prefix = f'{suite} sealbox_psk '
                pv_exec[prefix + 'send'] = [sealbox_stream_role(True)]
                read = sealbox_stream_role(False)
                pv_exec[prefix + 'receive'] = [read]
                pv_exec[prefix + 'reject'] = [read[:read.index('frame 1 1 0 false')]]
            (pv_dir / 'protocol-traces.json').write_text(json.dumps({'models': pv_models, 'executions': pv_exec}))

            sched_bytes = (MODELS / 'ssa-schedule.json').read_bytes()
            sched_dst = pv_dir / 'verify/proverif/generated/ssa-schedule.json'
            sched_dst.parent.mkdir(parents=True, exist_ok=True)
            sched_dst.write_bytes(sched_bytes)

            cases = [
                {'id': hex(sid), 'pattern': pat, 'stages': list(STAGES[sid]),
                 'operations': schedule(pat, sid != 0x22, kem_stages=STAGES[sid])}
                for sid in sorted(STAGES) for pat in ('xx', 'ik')
            ]
            (pv_dir / 'cascade-schedules.json').write_text(json.dumps({'build': 'instrumented-archive', 'cases': cases}))

            cv_files = inventory()
            go_domains = check_domains(
                (ROOT / 'spec/protocol/cascade_pqs.yml').read_text(encoding='utf-8'),
                (ROOT / 'cascade/protocol_gen.go').read_text(encoding='utf-8'),
            )
            model_domains = check_model_domain_comments(cv_files, go_domains)
            oracles = check_oracle_distinctness(cv_files)
            devs = json.loads((ROOT / 'verify/deviations.json').read_text(encoding='utf-8'))
            ssa_proj = check_ssa_projection(json.loads(sched_bytes), oracles, devs, go_domains=go_domains)
            cv_models = model_roles(cv_files)
            flights = {f'{suite} {pat}': [schedule(pat, suite != 0x22)] for suite in SUITES for pat in ('xx', 'ik')}
            header = {
                suite: {d: {k: v.split() for k, v in COMMON['header'].items()} for d in ('i2r', 'r2i')}
                for suite in SUITES
            }
            cv_exec = match(cv_models, flights, header)
            cv_doc = {
                'models': cv_models,
                'executions': cv_exec,
                'differences': DIFFERENCES,
                'go_domains': go_domains,
                'model_domains': model_domains,
                'body_oracles': oracles,
                'ssa_projection': ssa_proj,
            }
            (cv_dir / 'cryptoverif-traces.json').write_text(json.dumps(cv_doc))

            verify_protocols(root)

            # Mutated ssa-schedule.json must fail
            bad_sched = json.loads(sched_bytes)
            bad_sched['go_files'][0]['sha256'] = '0' * 64
            sched_dst.write_text(json.dumps(bad_sched))
            with self.assertRaisesRegex(ValueError, 'ssa-schedule.json'):
                verify_protocols(root)
            sched_dst.write_bytes(sched_bytes)

            # Mutated model_domains must fail
            bad_cv = dict(cv_doc, model_domains={})
            (cv_dir / 'cryptoverif-traces.json').write_text(json.dumps(bad_cv))
            with self.assertRaisesRegex(ValueError, 'CryptoVerif'):
                verify_protocols(root)
