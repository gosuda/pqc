"""Drift cases that a proof of the unchanged model would not detect."""

import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from check_cryptoverif_traces import (
    COMMON,
    CV_DIFF_DEVIATION_IDS,
    DIFFERENCES,
    check_domains,
    check_model_domain_comments,
    check_oracle_distinctness,
    check_ssa_projection,
    match,
    model_roles,
)
from cv_inventory import HEADER, MODELS, inventory
from cv_replay import SUITES, XX, project, schedule
from cv_syntax import active
from protocol_overlay import ROOT, mark_sites


class InventoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.models = Path(tmp.name) / 'models'
        shutil.copytree(MODELS, self.models)
        inventory(self.models)

    def test_wrong_inventory_even_if_totals_match(self):
        path = self.models / 'manifest.txt'
        original = path.read_text()
        for changed in (
            original.replace('xx_pq_sound.ocv pq', 'xx_pq_sound.ocv default'),
            original.replace('xx_pq_sound.ocv pq', 'xx_classical_sound.ocv default'),
            original.replace('pq 7', 'pq 6').replace('pq 5', 'pq 6'),
            original.replace(HEADER + ' default 6', ''),
            original + HEADER + ' default 6\n',
        ):
            path.write_text(changed)
            with self.assertRaises(ValueError):
                inventory(self.models)

    def test_missing_and_unregistered_file(self):
        extra = self.models / 'extra.ocv'
        extra.write_text('process')
        with self.assertRaises(ValueError):
            inventory(self.models)
        extra.unlink()
        (self.models / HEADER).unlink()
        with self.assertRaises(FileNotFoundError):
            inventory(self.models)

    def test_active_queries_are_not_just_counts(self):
        path = self.models / 'cascade_v3_ik_pq_sound.ocv'
        original = path.read_text()
        for before, after in [
            ('query secret k_kci_r2i.', '(* query secret k_kci_r2i. *)'),
            ('query secret k_fs_i2r.', 'query secret k_r2i_init.'),
            ('inj-event(InitKCISend(', 'inj-event(InitAccept('),
        ]:
            path.write_text(original.replace(before, after))
            with self.assertRaisesRegex(ValueError, 'queries'):
                inventory(self.models)
        for comment in ('(* unfinished', 'stray *)'):
            with self.assertRaises(ValueError):
                active(comment)


class CorrespondenceTests(unittest.TestCase):
    def test_go_operation_drift(self):
        for suite in SUITES:
            for pattern in ('xx', 'ik'):
                actual = schedule(pattern, suite != 0x22)
                for lib in (('default', 'pq') if pattern == 'ik' else ('pq',)):
                    project(actual, pattern, suite, lib)
                end = next(i for i, op in enumerate(actual) if op.startswith('split '))
                for changed in (actual[:end] + actual[end+1:], actual[:end] + actual[end-1:],
                                actual[:end-1] + [actual[end], actual[end-1]] + actual[end+1:],
                                actual[:-1] + ['traffic false'], actual[:-4] + ['finish true true'] + actual[-3:],
                                actual[:-3] + ['before true'] + actual[-2:],
                                actual[:-2] + ['peer confirmation true'] + actual[-1:],
                                schedule(pattern, suite == 0x22)):
                    with self.assertRaises(ValueError):
                        project(changed, pattern, suite)

    def test_observer_fails_on_changed_or_duplicated_operand(self):
        path = 'cascade/handshake_xx.go'
        source = (ROOT / path).read_text()
        mark_sites(path, source, XX[path], 'PQC32:op')
        anchor = 'err = h.st.mixDH(s0.dhEE)'
        for replacement in ('err = h.st.mixDH(s0.dhES)', anchor + '\n' + anchor):
            with self.assertRaisesRegex(ValueError, 'trace sites'):
                mark_sites(path, source.replace(anchor, replacement), XX[path], 'PQC32:op')

    def test_domain_drift_and_model_domain_comments(self):
        spec = (ROOT / 'spec/protocol/cascade_pqs.yml').read_text()
        source = (ROOT / 'cascade/protocol_gen.go').read_text()
        domains = check_domains(spec, source)
        with self.assertRaisesRegex(ValueError, 'tr_i2r'):
            check_domains(spec.replace('cascade.v3.tr.i2r', 'cascade.v3.tr.r2i'), source)
        with self.assertRaisesRegex(ValueError, 'hp_r2i'):
            check_domains(spec, source.replace('cascade.v3.hp.r2i', 'cascade.v3.hp.i2r'))

        files = inventory()
        bound = check_model_domain_comments(files, domains)
        self.assertEqual(len(bound[HEADER]), 5)
        for name in files:
            if name != HEADER:
                self.assertEqual(len(bound[name]), 6)

        mutated_val = dict(files)
        mutated_val['cascade_v3_xx_pq_sound.ocv'] = files['cascade_v3_xx_pq_sound.ocv'].replace(
            'tr_i2r=cascade.v3.tr.i2r', 'tr_i2r=cascade.v3.tr.r2i', 1
        )
        with self.assertRaisesRegex(ValueError, 'does not match Go domain'):
            check_model_domain_comments(mutated_val, domains)

        mutated_key = dict(files)
        mutated_key[HEADER] = files[HEADER].replace(
            'ratchet_root=cascade.v3.r.root', 'ratchet_root=cascade.v3.r.root extra=foo', 1
        )
        with self.assertRaisesRegex(ValueError, 'Bound domains keys'):
            check_model_domain_comments(mutated_key, domains)

    def test_oracle_distinctness_and_ssa_projection(self):
        files = inventory()
        oracles = check_oracle_distinctness(files)
        self.assertEqual(len(oracles), 5)

        mutated = dict(files)
        mutated['cascade_v3_ik_classical_sound.ocv'] = files['cascade_v3_ik_classical_sound.ocv'].replace(
            'rom_se(', 'rom_ee(', 1
        )
        with self.assertRaises(ValueError):
            check_oracle_distinctness(mutated)

        sched = json.loads((ROOT / 'verify/proverif/generated/ssa-schedule.json').read_text(encoding='utf-8'))
        devs = json.loads((ROOT / 'verify/deviations.json').read_text(encoding='utf-8'))
        summary = check_ssa_projection(sched, oracles, devs)
        self.assertIn('cascade_pqs', summary)
        self.assertIn('cascade_stream', summary)

        bad_sched = copy.deepcopy(sched)
        bad_sched['families']['cascade_pqs']['roles'].append({'name': 'unmapped_new_role', 'steps': []})
        with self.assertRaisesRegex(ValueError, 'unmapped_new_role'):
            check_ssa_projection(bad_sched, oracles, devs)

        bad_sched_dom = copy.deepcopy(sched)
        bad_sched_dom['families']['cascade_pqs']['domains']['new_unmapped_dom'] = 'cascade.v3.new'
        with self.assertRaisesRegex(ValueError, 'new_unmapped_dom'):
            check_ssa_projection(bad_sched_dom, oracles, devs)

        bad_devs = copy.deepcopy(devs)
        bad_devs['entries'] = [e for e in bad_devs['entries'] if e['id'] != 'cv.diff.go_only.confirm_tags']
        with self.assertRaisesRegex(ValueError, 'cv.diff.go_only.confirm_tags'):
            check_ssa_projection(sched, oracles, bad_devs)

        bad_step_drop = copy.deepcopy(sched)
        for r in bad_step_drop['families']['cascade_pqs']['roles']:
            if r['name'] == 'ik_mix_f2_pre':
                r['steps'] = r['steps'][:-1]
        with self.assertRaisesRegex(ValueError, 'ik_mix_f2_pre'):
            check_ssa_projection(bad_step_drop, oracles, devs)

        bad_cv_sched = copy.deepcopy(sched)
        bad_cv_sched['cascade_cv_schedule']['header_steps'] = []
        with self.assertRaisesRegex(ValueError, 'header_steps'):
            check_ssa_projection(bad_cv_sched, oracles, devs)

        bad_null_steps = copy.deepcopy(sched)
        bad_null_steps['families']['cascade_pqs']['roles'][0]['steps'] = []
        with self.assertRaisesRegex(ValueError, 'missing or empty extracted SSA steps'):
            check_ssa_projection(bad_null_steps, oracles, devs)

        all_diff_keys = {(cat, text) for cat, texts in DIFFERENCES.items() for text in texts}
        self.assertEqual(set(CV_DIFF_DEVIATION_IDS.keys()), all_diff_keys)

    def test_missing_run_or_changed_common_steps(self):
        models = model_roles(inventory())
        flights = {f'{suite} {pattern}': [schedule(pattern, suite != 0x22)]
                   for suite in SUITES for pattern in ('ik', 'xx')}
        header = {suite: {direction: {name: steps.split() for name, steps in COMMON['header'].items()}
                          for direction in ('i2r', 'r2i')} for suite in SUITES}
        match(models, flights, header)
        for count in (0, 2):
            with self.assertRaises(ValueError):
                match(models, flights | {'33 xx': flights['33 xx'] * count}, header)
        wrong = copy.deepcopy(models)
        wrong['cascade_v3_ik_classical_sound.ocv']['roles']['Responder'][3] = 'open:f2pre'
        with self.assertRaises(ValueError):
            match(wrong, flights, header)
        header[0x26]['r2i']['O_open1'][-2:] = ['commit', 'open']
        with self.assertRaises(ValueError):
            match(models, flights, header)
