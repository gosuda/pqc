import json
import tempfile
import unittest
from pathlib import Path

from cascade_histories import History, Mismatch, cut_points, cut_read_trace, flight_fields, stream_frames, write_cases


class PublicFramingTests(unittest.TestCase):
    def test_ik_three_stage_flight_counts_middle_envelope(self):
        # 0x24: two 56-byte classical values, both ephemeral PQ keys,
        # two PQ ciphertexts, static key, hint prefix, three CTX tags.
        fields = flight_fields(0x24, 'IK', 1, hint=1024)
        self.assertEqual(sum(fields), 34939)
        self.assertIn(34891, cut_points(fields))  # middle envelope tag end
        self.assertIn(34890, cut_points(fields))
        self.assertEqual(cut_points(fields)[-1], 34938)

    def test_stream_parser_counts_only_complete_length_delimited_frames(self):
        first = b'\0\0\0\3abc'
        second = b'\0\0\0\2de'
        self.assertEqual(stream_frames(first[:3]), ([], 0))
        self.assertEqual(stream_frames(first[:-1]), ([], 0))
        self.assertEqual(stream_frames(first + second[:-1]), ([7], 7))
        self.assertEqual(stream_frames(first + second), ([7, 6], 13))

    def test_cut_read_oracle_distinguishes_data_and_close_truncation(self):
        self.assertEqual(cut_read_trace(24, 25, 7, 21, 4),
                         [{'n': 0, 'consumed': 24, 'status': 'truncated'}])
        self.assertEqual(cut_read_trace(29, 25, 7, 21, 4),
                         [{'n': 4, 'consumed': 25, 'status': 'ok'},
                          {'n': 3, 'consumed': 0, 'status': 'ok'},
                          {'n': 0, 'consumed': 4, 'status': 'truncated'}])

    def test_failed_observation_retains_the_public_disagreement(self):
        history = History([], [], 0x21, 'IK', 'datagram', 'example')
        with self.assertRaises(Mismatch):
            history.check('authentication', {'confirmed': False}, {'confirmed': True})
        self.assertFalse(history.row['passed'])
        self.assertEqual(history.row['expected'][-1], {'event': 'authentication', 'confirmed': False})
        self.assertEqual(history.row['observed'][-1], {'event': 'authentication', 'confirmed': True})

    def test_public_report_is_a_single_json_document(self):
        history = History([], [], 0x21, 'XX', 'stream', 'example')
        history.check('authentication', {'confirmed': True}, {'confirmed': True})
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / 'histories.json'
            write_cases(report, [history.row], [])
            parsed = json.loads(report.read_text(encoding='utf-8'))
        self.assertEqual(parsed['cases'][0]['observed'], [{'event': 'authentication', 'confirmed': True}])

if __name__ == '__main__':
    unittest.main()
