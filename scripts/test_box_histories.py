import unittest

from box_histories import (
    SUITES,
    Report,
    check_wire,
    cut_effect,
    field_cuts,
    frame_layout,
    load_archive,
    required_coverage,
    trace_expected,
    validate_coverage,
)


class WireOracleTests(unittest.TestCase):
    def test_auth_archive_accounts_for_signatures_and_frame_tags(self):
        suite = SUITES[0x42]
        wire = load_archive()[0x42][1]
        frames = frame_layout(suite, ((0, 26), (2, 0), (1, 26)))
        self.assertTrue(check_wire(suite, 0x42, 1, 65536, frames, wire))
        self.assertEqual([(f.at, f.body_end, f.end) for f in frames],
                         [(1755, 6417, 6465), (6465, 6470, 6518), (6518, 11180, 11228)])
        cuts = field_cuts(suite, frames)
        self.assertEqual(cuts["envelope_body_at"], 1703)
        self.assertEqual(cuts["frame2_tag_before"], 11227)
        self.assertNotIn("frame2_tag_at", cuts)
        self.assertFalse(check_wire(suite, 0x42, 1, 65536, frames, wire[:-1]))

    def test_cut_before_data_tag_never_releases_plaintext(self):
        a, b, final = frame_layout(SUITES[0x11], ((0, 11), (0, 3), (1, 7)))
        self.assertEqual(cut_effect([a, b, final], a.end - 1), [])
        self.assertEqual(cut_effect([a, b, final], a.end), [(11, a.end)])
        self.assertEqual(cut_effect([a, b, final], final.end - 1), [(11, a.end), (3, b.end)])

    def test_pending_data_does_not_consume_the_next_frame(self):
        trace = trace_expected(38, [(6, 81), (2, 120)], 4, "eof", 120)
        self.assertEqual(trace["steps"], [
            {"bytes": 4, "status": "ok", "consumed": 81},
            {"bytes": 2, "status": "ok", "consumed": 81},
            {"bytes": 2, "status": "eof", "consumed": 120},
        ])
        failed = trace_expected(38, [(6, 81)], 4, "truncated_stream", 119)
        terminal = {"bytes": 0, "status": "truncated_stream", "consumed": 119}
        self.assertEqual(failed["steps"][-1], terminal)
        self.assertEqual(failed["after"], terminal)
        self.assertFalse(failed["complete"])


class EvidenceTests(unittest.TestCase):
    def test_missing_reverse_delegated_final_boundary_blocks_evidence(self):
        missing = ("0x41", "receiver_to_sender/delegate/stream/history/cut/frame5_tag_before/-31")
        cases = [{"id": sid, "scenario": name} for sid, name in required_coverage() if (sid, name) != missing]
        with self.assertRaisesRegex(ValueError, "missing 1 required box cases"):
            validate_coverage(cases)
        cases.append({"id": missing[0], "scenario": missing[1]})
        validate_coverage(cases)
        with self.assertRaisesRegex(ValueError, "duplicate box case"):
            validate_coverage([*cases, cases[0]])

    def test_purego_evidence_requires_startup_rejection_and_native_strict(self):
        purego = {"strict_receiver"}
        required = required_coverage(purego)
        omitted = ("0x32", "strict_receiver/startup")
        cases = [{"id": sid, "scenario": name} for sid, name in required if (sid, name) != omitted]
        with self.assertRaisesRegex(ValueError, "strict_receiver/startup"):
            validate_coverage(cases, purego)
        cases.append({"id": omitted[0], "scenario": omitted[1]})
        validate_coverage(cases, purego)
        with self.assertRaisesRegex(ValueError, "native binary required"):
            validate_coverage(cases, {"strict_sender", "strict_receiver"})

    def test_coverage_rejects_omitted_contract_scenarios(self):
        required = required_coverage()
        for missing in (
            ("0x13", "sender_to_receiver/archive/single/cut/salt_or_nonce_at"),
            ("0x32", "receiver_to_sender/psk/single/cut/envelope_tag_before"),
            ("0x42", "sender_to_receiver/standard/single/cut/body_at"),
            ("0x42", "sender_to_receiver/standard/stream/history/sender"),
            ("0x41", "strict_sender/delegate/reader"),
            ("0x42", "strict_receiver/delegate/reader"),
            ("0x11", "receiver_to_sender/standard/stream/history/close_after_data"),
            ("0x31", "sender_to_receiver/psk/stream/pre_rekey/verify_buffered"),
            ("0x41", "receiver_to_sender/delegate/stream/history/verify_trailing"),
            ("0x13", "sender_to_receiver/standard/stream/helpers/commit_final_tag"),
            ("0x31", "receiver_to_sender/psk/stream/helpers/commit_short_sink"),
            ("0x31", "sender_to_receiver/psk/stream/history/reader_cap_equal"),
            ("0x42", "receiver_to_sender/delegate/stream/history/reader_cap_smaller"),
            ("0x42", "receiver_to_sender/delegate/stream/max_chunk/invalid_reader_cap_65535"),
            ("0x12", "sender_to_receiver/standard/stream/max_chunk/invalid_reader_cap_1023"),
            ("0x31", "sender_to_receiver/psk/stream/max_chunk/invalid_reader_cap_1048577"),
            ("0x11", "receiver_to_sender/standard/stream/post_rekey/reader_cap_equal"),
            ("0x41", "receiver_to_sender/standard/stream/max_chunk/reader_cap_equal"),
            ("0x42", "sender_to_receiver/archive/single/sender"),
            ("0x32", "receiver_to_sender/psk/single/append/input_overlap/seal"),
            ("0x32", "sender_to_receiver/standard/single/append/bad_tag"),
        ):
            with self.subTest(missing=missing):
                cases = [{"id": sid, "scenario": name} for sid, name in required if (sid, name) != missing]
                with self.assertRaisesRegex(ValueError, "missing 1 required box cases"):
                    validate_coverage(cases)

    def test_eof_may_follow_final_bytes_but_must_not_consume_more_input(self):
        expected = trace_expected(38, [(6, 81), (2, 120)], 4, "eof", 120)
        steps = [*expected["steps"][:-1], {"bytes": 2, "status": "ok", "consumed": 120},
                 {"bytes": 0, "status": "eof", "consumed": 120}]
        report = Report()
        self.assertTrue(report.record(0x11, "split_eof", expected, expected | {"steps": steps}))
        steps[-1] = steps[-1] | {"consumed": 121}
        self.assertFalse(report.record(0x11, "extra_consumption", expected, expected | {"steps": steps}))

    def test_evidence_rejects_integer_substituted_for_boolean(self):
        report = Report()
        self.assertFalse(report.record(0x12, "mismatch", {"packet": True}, {"packet": 1}))

    def test_evidence_does_not_publish_peer_supplied_text(self):
        report = Report()
        self.assertFalse(report.record(0x12, "mismatch", {"status": "ok"}, {"status": "private bytes"}))
        self.assertEqual(report.cases[0]["observed"], {"status": "unexpected_error"})


if __name__ == "__main__":
    unittest.main()
