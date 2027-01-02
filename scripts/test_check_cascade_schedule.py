import unittest

from check_cascade_schedule import STAGES, schedule, validate


def complete():
    result = {}
    for suite, stages in STAGES.items():
        for pattern in ('xx', 'ik'):
            result[f'{suite} {pattern}'] = [schedule(pattern, suite != 0x22, kem_stages=stages)]
    return result

class ScheduleTests(unittest.TestCase):
    def test_schedules(self):
        rows = validate(complete())
        self.assertEqual([r['stages'] for r in rows if r['id'] == '0x23'], [('sntrup1277',)] * 2)

    def test_missing_session(self):
        traces = complete()
        del traces['36 ik']
        with self.assertRaises(ValueError):
            validate(traces)

    def test_wrong_kem_and_key_release(self):
        for label, old, new in (
                ('35 ik', 'kem seal 0 sntrup1277', 'kem seal 0 ML-KEM-1024'),
                ('36 xx', 'kem open-static 1 HQC-5', 'kem open-static 0 ML-KEM-1024'),
                ('37 ik', 'mix PQ 1', 'mix PQ 0'),
                ('34 xx', 'finish true false', 'finish true true'),
                ('38 ik', 'split cascade.v3.tr.i2r cascade.v3.tr.r2i', 'split cascade.v3.tr.r2i cascade.v3.tr.i2r')):
            with self.subTest(label=label, old=old):
                traces = complete()
                events = traces[label][0]
                events[events.index(old)] = new
                with self.assertRaisesRegex(ValueError, 'mismatch'):
                    validate(traces)
