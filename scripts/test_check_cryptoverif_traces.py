"""Drift cases that a proof of the unchanged model would not detect."""

import copy
from pathlib import Path
import shutil
import tempfile
import unittest

from check_cryptoverif_traces import COMMON, check_domains, match, model_roles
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
                project(actual, pattern, suite)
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

    def test_domain_drift(self):
        spec = (ROOT / 'spec/protocol/cascade_pqs.yml').read_text()
        source = (ROOT / 'cascade/protocol_gen.go').read_text()
        check_domains(spec, source)
        with self.assertRaisesRegex(ValueError, 'tr_i2r'):
            check_domains(spec.replace('cascade.v3.tr.i2r', 'cascade.v3.tr.r2i'), source)
        with self.assertRaisesRegex(ValueError, 'hp_r2i'):
            check_domains(spec, source.replace('cascade.v3.hp.r2i', 'cascade.v3.hp.i2r'))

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
        wrong['cascade_v3_ik_classical_sound.ocv']['roles']['Responder'][3] = 'seal:f2pre'
        with self.assertRaises(ValueError):
            match(wrong, flights, header)
        header[0x26]['r2i']['O_open1'][-2:] = ['commit', 'open']
        with self.assertRaises(ValueError):
            match(models, flights, header)
