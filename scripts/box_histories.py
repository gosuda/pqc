#!/usr/bin/env python3
"""Run the public Box consumers against the v0.3.0 archive and each other."""

import argparse
import base64
import gzip
import json
import os
import subprocess
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path


ARCHIVE = Path(__file__).resolve().parent.parent / "suites/testdata/wire-v3-boxes.json.gz"
MAX_CHUNK = 1 << 20
MAX_AUTH_MESSAGE = 64 << 20
ARCHIVE_SIZE = 26
HISTORY = ((0, 53), (2, 0), (0, 71), (2, 0), (1, 29))
HISTORY_SIZE = 153
SEGMENTS = ((0, 512), (1, 17), (-31, 61))


@dataclass(frozen=True)
class Suite:
    enc: int
    tag: int
    classical: int = 0
    sig: int = 0
    vk: int = 0

    @property
    def minimum(self):
        return 64 << 10 if self.sig else 1 << 10

    @property
    def sig_field(self):
        return 4 + self.sig if self.sig else 0

    @property
    def header(self):
        return 2 + self.enc + 4

    @property
    def envelope_fields(self):
        if not self.classical:
            return {"salt_or_nonce": 2 + self.enc}
        return {"classical": 2 + self.classical, "envelope_body": 2 + self.enc - self.tag,
                "envelope_tag": 2 + self.enc}


# Wire v3, not derived from linked suite metadata.
SUITES = {
    0x11: Suite(32, 32), 0x12: Suite(24, 48), 0x13: Suite(24, 48),
    0x31: Suite(1656, 32, 56), 0x32: Suite(1749, 48, 133),
    0x41: Suite(1656, 32, 56, 4741, 2649), 0x42: Suite(1749, 48, 133, 4627, 2592),
}
DIRECTIONS = ("sender_to_receiver", "receiver_to_sender")


@dataclass(frozen=True)
class Frame:
    at: int
    body_end: int
    end: int
    kind: int
    plain: int


def frame_layout(suite, plan):
    """Predict wire coordinates from the sender's write plan, not received bytes."""
    at = suite.header
    frames = []
    for kind, plain in plan:
        extra = suite.sig_field if kind in (0, 1) else 0
        if kind == 3:
            extra = 10 + suite.vk + suite.sig
        body_end = at + 5 + plain + extra
        frames.append(Frame(at, body_end, body_end + suite.tag, kind, plain))
        at = frames[-1].end
    return frames


def check_wire(suite, sid, mode, chunk, frames, packet):
    return (len(packet) == (frames[-1].end if frames else suite.header)
            and packet[:2] == bytes([0x30 + mode, sid])
            and packet[suite.header - 4:suite.header] == chunk.to_bytes(4, "big")
            and all(packet[f.at:f.at + 5] == bytes_from_frame(f) for f in frames))


def bytes_from_frame(frame):
    return (frame.body_end - frame.at - 5).to_bytes(4, "big") + bytes([frame.kind])


def field_cuts(suite, frames):
    ends = {"version_mode": 1, "suite": 2, **suite.envelope_fields, "chunk_limit": suite.header}
    for i, f in enumerate(frames):
        ends.update({f"frame{i}_length": f.at + 4, f"frame{i}_type": f.at + 5,
                     f"frame{i}_payload": f.body_end, f"frame{i}_tag": f.end})
    full = frames[-1].end
    return {f"{field}_{where}": cut for field, end in ends.items()
            for where, cut in (("before", end - 1), ("at", end)) if cut < full}


def trace_expected(header, released, read_size, status, consumed):
    """Compute public Read results from authenticated (plaintext length, end offset) pairs."""
    steps = []
    for length, end in released:
        while length:
            n = min(length, read_size)
            steps.append({"bytes": n, "status": "ok", "consumed": end})
            length -= n
    complete = status == "eof"
    terminal = {"bytes": 0, "status": status, "consumed": consumed}
    if complete and released and released[-1][0]:
        steps[-1]["status"] = "eof"
    else:
        steps.append(terminal)
    result = "ok" if complete else status
    return {"init": "ok", "reader": True, "header": header, "zero_quiet": True,
            "steps": steps, "match": True, "after": terminal, "complete": complete,
            "verify": result, "close": result, "consumed": consumed, "terminal_quiet": True, "owned": True}


def lifecycle_expected(header, status, consumed, verify=False):
    """Close and Abort must not touch the underlying source, even when repeated."""
    after = status if status in ("truncated_stream", "trailing_data") else "closed"
    result = {"init": "ok", "reader": True, "header": header,
              "close": status, "close_again": status, "abort": "ok", "abort_again": "ok",
              "complete": status == "ok", "consumed": consumed, "owned": True, "terminal_quiet": True,
              "after": {"bytes": 0, "status": after, "consumed": consumed}}
    if verify:
        result["verify"] = status
    return result


def cut_effect(frames, cut):
    # An incomplete Final never releases plaintext, including when another
    # frame was fully authenticated immediately before it.
    return [(f.plain, f.end) for f in frames if f.kind == 0 and f.end <= cut]


def opening(status):
    return {"status": status, "bytes": 0, "match": True}


def initializing(status, consumed):
    return {"init": status, "reader": False, "header": consumed}


def debug_env(strict):
    env = os.environ.copy()
    settings = [s for s in env.get("GODEBUG", "").split(",") if s and not s.startswith("fips140=")]
    env["GODEBUG"] = ",".join([*settings, "fips140=" + ("only" if strict else "off")])
    return env


class Peer:
    def __init__(self, path, strict=False):
        self.process = subprocess.Popen([str(path.resolve()), str(ARCHIVE)], env=debug_env(strict),
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, *_):
        if exc_type is not None:
            self.process.kill()
        self.process.stdin.close()
        self.process.stdout.close()
        if self.process.wait(timeout=10) and exc_type is None:
            raise RuntimeError("consumer exited unsuccessfully")

    def call(self, sid, action, **kwargs):
        packet = kwargs.get("packet")
        if packet is not None:
            kwargs["packet"] = base64.b64encode(packet).decode("ascii")
        wire = json.dumps({"id": sid, "action": action, **kwargs}).encode("ascii") + b"\n"
        self.process.stdin.write(wire)
        self.process.stdin.flush()
        line = self.process.stdout.readline()
        if not line:
            raise RuntimeError(f"consumer returned no result for {sid:#x} {action}")
        try:
            reply = json.loads(line)
            return reply["result"], base64.b64decode(reply.get("packet", ""), validate=True)
        except (ValueError, KeyError, TypeError):
            raise RuntimeError(f"invalid reply for {sid:#x} {action}") from None


class Report:
    def __init__(self):
        self.cases = []
        self.peers = []

    def record(self, sid, scenario, expected, observed):
        # This is a whitelist of public result types, never the transport reply.
        observed = public_result(observed)
        case = {"id": f"0x{sid:02x}", "scenario": scenario, "expected": expected,
                "observed": observed, "passed": same_result(expected, observed)}
        self.cases.append(case)
        return case["passed"]


def same_result(expected, observed):
    return _exact_result(expected, observed) or _same_eof_trace(expected, observed)


def _exact_result(expected, observed):
    if type(expected) is not type(observed):
        return False
    if isinstance(expected, dict):
        return (expected.keys() == observed.keys()
                and all(_exact_result(v, observed[k]) for k, v in expected.items()))
    if isinstance(expected, list):
        return len(expected) == len(observed) and all(_exact_result(a, b) for a, b in zip(expected, observed))
    return expected == observed


def _same_eof_trace(expected, observed):
    # io.Reader permits both (n, EOF) and (n, nil) followed by (0, EOF)
    # for the last nonempty output. All other fields must still match.
    if not isinstance(expected, dict) or not isinstance(observed, dict) or expected.get("complete") is not True:
        return False
    steps = expected.get("steps")
    if not isinstance(steps, list) or not steps:
        return False
    final = steps[-1]
    if not isinstance(final, dict) or final.get("status") != "eof" or not final.get("bytes"):
        return False
    alternate = [*steps[:-1], final | {"status": "ok"}, final | {"bytes": 0}]
    return _exact_result(expected | {"steps": alternate}, observed)


def public_result(value):
    statuses = {"ok", "eof", "short_write", "test_io", "invalid_input", "invalid_key", "unsupported_suite",
                "policy_violation", "suite_mismatch", "open_failed", "truncated_stream", "trailing_data",
                "incomplete", "closed", "too_large", "unexpected_error"}
    fields = {"status", "bytes", "match", "packet", "strict", "seal", "open", "writer", "reader",
              "seal_consistent", "open_consistent", "writer_consistent", "reader_consistent",
              "round_trip", "preserved", "guard_unchanged", "init", "header", "consumed", "error", "accepted",
              "write_after", "rekey_after", "close_after", "terminal", "repeat", "repeat_quiet", "abort",
              "close", "verify", "complete", "zero_quiet", "steps", "after", "committed",
              "aborted", "owned", "published", "ordered", "purego_incompatible", "terminal_quiet",
              "close_again", "first_abort", "abort_again", "initial_read", "complete_before",
              "after_verify", "verify_quiet"}
    if type(value) in (bool, int):
        return value
    if isinstance(value, str) and value in statuses:
        return value
    if isinstance(value, list):
        return [public_result(v) for v in value]
    if isinstance(value, dict):
        if value.keys() <= fields:
            return {key: public_result(v) for key, v in value.items()}
    return "unexpected_error"


class History:
    def __init__(self, report, sid, label, sender, receiver):
        self.report, self.sid, self.label = report, sid, label
        self.tx, self.rx, self.s = sender, receiver, SUITES[sid]

    def record(self, name, expected, actual):
        return self.report.record(self.sid, f"{self.label}/{name}", expected, actual)

    def call(self, peer, name, expected, action, **kwargs):
        actual, packet = peer.call(self.sid, action, **kwargs)
        self.record(name, expected, actual)
        return packet

    def replay(self, packets):
        single, stream = packets[0], packets[1]
        self.call(self.rx, "archive/single", {"status": "ok", "bytes": ARCHIVE_SIZE, "match": True},
                  "open", archive=True, packet=single, size=1, prefix=ARCHIVE_SIZE)
        self.single_negatives("archive", single, archive=True, size=1)
        frames = frame_layout(self.s, ((0, ARCHIVE_SIZE), (2, 0), (1, ARCHIVE_SIZE)))
        self.record("archive/stream/wire", True, check_wire(self.s, self.sid, 1, 65536, frames, stream))
        self.stream_history("archive/stream", stream, frames, archive=True, size=2)

    def single_negatives(self, label, packet, *, mode="", archive=False, size=0):
        opts = {"mode": mode, "archive": archive, "size": size}
        for fault in ("aad", "key") + (("sender",) if self.s.sig else ()) + (("psk",) if mode == "psk" else ()):
            self.call(self.rx, f"{label}/single/{fault}", opening("open_failed"), "open",
                      packet=packet, fault=fault, **opts)
        neighbor = next(i for i in SUITES if i != self.sid and i >> 4 == self.sid >> 4)
        for name, data, status in (
            ("version", bytes([0x20 | (packet[0] & 15)]) + packet[1:], "unsupported_suite"),
            ("mode", bytes([0x3f]) + packet[1:], "open_failed"),
            ("suite", packet[:1] + bytes([neighbor]) + packet[2:], "suite_mismatch"),
            ("tag", packet[:-1] + bytes([packet[-1] ^ 1]), "open_failed"),
        ):
            self.call(self.rx, f"{label}/single/{name}", opening(status), "open", packet=data, **opts)
        fields = {"version_mode": 1, "suite": 2, **self.s.envelope_fields,
                  "body": len(packet) - self.s.tag, "tag": len(packet)}
        for field, end in fields.items():
            for where, cut in (("before", end - 1), ("at", end)):
                if cut < len(packet):
                    self.call(self.rx, f"{label}/single/cut/{field}_{where}", opening("open_failed"), "open",
                              packet=packet[:cut], **opts)
        if mode == "psk":
            self.call(self.rx, f"{label}/single/anonymous", opening("open_failed"), "open",
                      packet=packet, size=size)

    def singles(self, mode):
        label = mode or "standard"
        packet = b""
        for size in (0, 1, 214, 215):
            packet = self.call(self.tx, f"{label}/single/size{size}/send", {"status": "ok", "packet": True},
                               "seal", size=size, mode=mode)
            tag = 0x32 if mode == "psk" else 0x30
            self.record(f"{label}/single/size{size}/wire", True,
                        packet[:2] == bytes([tag, self.sid]) and len(packet) == 2 + self.s.enc + self.s.sig + self.s.tag + size)
            self.call(self.rx, f"{label}/single/size{size}/open", {"status": "ok", "bytes": size, "match": True},
                      "open", size=size, packet=packet, prefix=size, mode=mode)
        if packet:
            self.single_negatives(label, packet, size=215, mode=mode)
            for shape in ("prefix", "reallocate", "input_overlap", "offset_overlap", "aad_overlap"):
                name = f"{label}/single/append/{shape}"
                if shape in ("prefix", "reallocate"):
                    seal = {"status": "ok", "preserved": True, "packet": True}
                    op = {"status": "ok", "preserved": True, "match": True}
                else:
                    seal = op = {"status": "invalid_input", "preserved": True, "bytes": 0}
                appended = self.call(self.tx, name + "/seal", seal, "append_seal", size=215, shape=shape, mode=mode)
                self.call(self.rx, name + "/open", op, "append_open", size=215, shape=shape,
                          packet=appended or packet, mode=mode)
            reject = {"status": "open_failed", "preserved": True, "guard_unchanged": True, "bytes": 0}
            self.call(self.rx, f"{label}/single/append/bad_tag", reject, "append_open", mode=mode,
                      size=215, shape="auth_failure", packet=packet[:-1] + bytes([packet[-1] ^ 1]))
            self.call(self.rx, f"{label}/single/append/wrong_key", reject, "append_open", mode=mode,
                      size=215, shape="auth_failure", packet=packet, fault="key")
        if self.s.sig:
            self.call(self.tx, "standard/single/max", {"seal": "ok", "packet": True, "open": "ok", "match": True},
                      "single_limit", size=MAX_AUTH_MESSAGE)
            self.call(self.tx, "standard/single/max_plus_one", {"seal": "too_large", "packet": False},
                      "single_limit", size=MAX_AUTH_MESSAGE + 1)
            if packet:
                self.call(self.rx, "standard/single/open_max_plus_one", {"status": "too_large", "bytes": 0},
                          "oversize_open", packet=packet, size=215)

    def read(self, name, packet, expected, *, released=(), read_size=512, segment=0, **opts):
        self.call(self.rx, name, expected, "read_stream", packet=packet,
                  prefix=sum(n for n, _ in released), read_size=read_size, segment=segment, **opts)

    def stream_history(self, name, packet, frames, **opts):
        s = self.s
        cut_points = field_cuts(s, frames)
        for label, i in cut_points.items():
            for seg, read_size in SEGMENTS:
                released = cut_effect(frames, i)
                want = (initializing("truncated_stream", i) if i < s.header else
                        trace_expected(s.header, released, read_size, "truncated_stream", i))
                self.read(f"{name}/cut/{label}/{seg}", packet[:i], want, released=released,
                          read_size=read_size, segment=seg, **opts)
        released = [(f.plain, f.end) for f in frames if f.kind in (0, 1)]
        for seg, read_size in SEGMENTS:
            self.read(f"{name}/complete/{seg}", packet, trace_expected(s.header, released, read_size, "eof", len(packet)),
                      released=released, read_size=read_size, segment=seg, **opts)
        for fault in ("aad", "key") + (("sender",) if s.sig else ()) + (("psk",) if opts.get("mode") == "psk" else ()):
            want = (initializing("open_failed", s.header) if s.classical else
                    trace_expected(s.header, [], 512, "open_failed", frames[0].end))
            self.read(f"{name}/{fault}", packet, want, fault=fault, **opts)
        if opts.get("mode") == "psk":
            self.read(f"{name}/anonymous", packet, initializing("open_failed", 2),
                      **(opts | {"mode": ""}))
        neighbor = next(i for i in SUITES if i != self.sid and i >> 4 == self.sid >> 4)
        for label, altered, err in (
            ("version", bytes([0x20 | (packet[0] & 15)]) + packet[1:], "unsupported_suite"),
            ("mode", bytes([0x3f]) + packet[1:], "open_failed"),
            ("suite", packet[:1] + bytes([neighbor]) + packet[2:], "suite_mismatch"),
        ):
            self.read(f"{name}/{label}", altered, initializing(err, 2), **opts)
        for label, size in (("chunk_zero", 0), ("chunk_below_min", s.minimum - 1), ("chunk_above_max", MAX_CHUNK + 1)):
            altered = packet[:s.header - 4] + size.to_bytes(4, "big") + packet[s.header:]
            self.read(f"{name}/{label}", altered, initializing("open_failed", s.header), **opts)
        for i, frame in enumerate(frames):
            released = cut_effect(frames, frame.at)
            altered = packet[:frame.end-1] + bytes([packet[frame.end-1] ^ 1]) + packet[frame.end:]
            want = trace_expected(s.header, released, 512, "open_failed", frame.end)
            self.read(f"{name}/frame{i}_tag", altered, want, released=released, **opts)
        for label, prefix in (("frame_type", packet[s.header:s.header+4] + b"\xff"),
                              ("frame_length", b"\xff\xff\xff\xff" + packet[s.header+4:s.header+5])):
            self.read(f"{name}/{label}", packet[:s.header] + prefix + packet[s.header+5:],
                      trace_expected(s.header, [], 512, "open_failed", s.header + 5), **opts)
        released = cut_effect(frames, len(packet))
        self.read(f"{name}/trailing", packet + b"\x00\x00",
                  trace_expected(s.header, released, 512, "trailing_data", len(packet)+1), released=released, **opts)

    def streams(self, mode):
        s, label = self.s, mode or "standard"
        mode_num = {"": 1, "psk": 3, "delegate": 2}[mode]
        delegate = ((3, 0),) if mode == "delegate" else ()
        normal = {"init": "ok", "writer": True, "accepted": True, "close": "ok", "terminal": True,
                  "write_after": "closed", "rekey_after": "closed"}
        history_packet = b""
        for shape, size, chunk, plan in (
            ("history", HISTORY_SIZE, s.minimum + 1, HISTORY),
            ("empty", 0, s.minimum, ((1, 0),)),
            ("pre_rekey", 2, 0, ((1, 2),)),
            ("post_rekey", 53, s.minimum, ((0, 53), (2, 0), (1, 0))),
            ("abort", 1, s.minimum, ()),
            ("max_chunk", MAX_CHUNK+1, MAX_CHUNK, ((0, MAX_CHUNK), (1, 1))),
        ):
            name = f"{label}/stream/{shape}"
            want = normal
            if shape == "history":
                want = normal | {"repeat": "invalid_input", "repeat_quiet": True}
            if shape == "abort":
                want = normal | {"abort": "ok", "close": "closed"}
            packet = self.call(self.tx, name + "/send", want, "write_stream", mode=mode,
                               size=size, shape=shape, chunk=chunk)
            frames = frame_layout(s, delegate + plan)
            header_size = chunk or ((512 if s.sig else 64) << 10)
            if not self.record(name + "/wire", True, check_wire(s, self.sid, mode_num, header_size, frames, packet)):
                continue
            if shape == "history":
                history_packet = packet
                self.stream_history(name, packet, frames, mode=mode, size=size)
                for scenario, data, terminal, used, read_shape in (
                    ("close_early", packet, "incomplete", s.header, "close_early"),
                    ("abort_early", packet, "incomplete", s.header, "abort_early"),
                    ("verify_end", packet, "ok", len(packet), "verify_end"),
                    ("verify_truncated", packet[:-1], "truncated_stream", len(packet)-1, "verify_end"),
                    ("verify_trailing", packet + b"\x00\x00", "trailing_data", len(packet)+1, "verify_end"),
                ):
                    expected = lifecycle_expected(s.header, terminal, used, verify=read_shape == "verify_end")
                    if scenario == "abort_early":
                        expected["first_abort"] = "ok"
                    self.read(name + "/" + scenario, data, expected, mode=mode, size=size, shape=read_shape)
                first_data = frames[len(delegate)].end
                expected = lifecycle_expected(s.header, "incomplete", first_data) | {
                    "initial_read": {"bytes": 1, "status": "ok", "consumed": first_data},
                    "match": True, "complete_before": False,
                }
                self.read(name + "/close_after_data", packet, expected, mode=mode, size=size, shape="close_after_data")
                released = [(f.plain, f.end) for f in frames if f.kind in (0, 1)]
                self.read(name + "/reader_cap_equal", packet,
                          trace_expected(s.header, released, 512, "eof", len(packet)),
                          released=released, chunk=chunk, mode=mode, size=size)
                self.read(name + "/reader_cap_smaller", packet[:s.header], initializing("invalid_input", s.header),
                          chunk=s.minimum, mode=mode)
            else:
                status = "truncated_stream" if shape == "abort" else "eof"
                released = [(f.plain, f.end) for f in frames if f.kind in (0, 1)]
                self.read(name + "/open", packet, trace_expected(s.header, released, MAX_CHUNK, status, len(packet)),
                          released=released, read_size=MAX_CHUNK, segment=-4096, mode=mode, size=size)
                if shape == "pre_rekey":
                    expected = lifecycle_expected(s.header, "ok", len(packet), verify=True) | {
                        "initial_read": {"bytes": 1, "status": "ok", "consumed": len(packet)},
                        "match": True, "complete_before": True, "verify_quiet": True,
                        "after_verify": {"bytes": 0, "status": "eof", "consumed": len(packet)},
                    }
                    self.read(name + "/verify_buffered", packet, expected, mode=mode, size=size, shape="verify_buffered")
                if shape in ("post_rekey", "max_chunk"):
                    self.read(name + "/reader_cap_equal", packet,
                              trace_expected(s.header, released, MAX_CHUNK, "eof", len(packet)),
                              released=released, read_size=MAX_CHUNK, chunk=chunk, mode=mode, size=size)
                if shape == "max_chunk":
                    self.read(name + "/reader_cap", packet[:s.header], initializing("invalid_input", s.header),
                              chunk=MAX_CHUNK-1, mode=mode)
                    for cap in (s.minimum-1, MAX_CHUNK+1):
                        self.read(f"{name}/invalid_reader_cap_{cap}", packet[:s.header], initializing("invalid_input", 0),
                                  chunk=cap, mode=mode)
        for size in (s.minimum - 1, MAX_CHUNK + 1):
            self.call(self.tx, f"{label}/stream/chunk{size}/reject", {"init": "invalid_input", "writer": False, "consumed": 0},
                      "write_stream", mode=mode, chunk=size)
        for phase in ("header", "data", "rekey", "final"):
            if phase == "header":
                want = {"init": "short_write", "writer": False, "consumed": 1}
            else:
                want = {"init": "ok", "writer": True, "error": "short_write", "terminal": True,
                        "accepted": s.minimum if phase == "data" else 0,
                        "write_after": "short_write", "rekey_after": "short_write", "close_after": "short_write"}
            self.call(self.tx, f"{label}/stream/short_{phase}", want, "short_write", mode=mode,
                      chunk=s.minimum, shape=phase)
        if mode == "delegate":
            self.call(self.tx, f"{label}/stream/short_delegate",
                      {"init": "short_write", "writer": False, "consumed": s.header + 1},
                      "short_write", mode=mode, chunk=s.minimum, shape="delegate")
        return history_packet

    def stream_io(self, mode):
        s = self.s
        name = f"{mode or 'standard'}/stream/helpers"
        mode_num = {"": 1, "psk": 3, "delegate": 2}[mode]
        delegate = ((3, 0),) if mode == "delegate" else ()
        size = s.minimum + 1
        for fault, status, plan in (
            ("", "ok", ((0, s.minimum), (1, 1))),
            ("source", "test_io", ((0, s.minimum),)),
        ):
            label = name + ("/source_failure" if fault else "/success")
            packet = self.call(self.tx, label + "/encrypt", {"status": status, "owned": True, "consumed": size},
                               "encrypt_to", mode=mode, size=size, chunk=s.minimum, fault=fault)
            frames = frame_layout(s, delegate + plan)
            self.record(label + "/wire", True, check_wire(s, self.sid, mode_num, s.minimum, frames, packet))
            valid = not fault
            expected = {"status": "ok" if valid else "truncated_stream", "owned": True, "consumed": len(packet),
                        "bytes": size if valid else s.minimum, "match": True}
            self.call(self.rx, label + "/decrypt", expected, "decrypt_to", mode=mode, packet=packet,
                      size=size, prefix=expected["bytes"])
            commit = expected | {"committed": int(valid), "aborted": int(not valid),
                                 "published": size if valid else 0, "ordered": valid}
            self.call(self.rx, label + "/commit", commit, "decrypt_commit", mode=mode, packet=packet,
                      size=size, prefix=expected["bytes"])
            if valid:
                self.call(self.rx, name + "/commit_failure",
                          commit | {"status": "test_io", "aborted": 1, "published": 0}, "decrypt_commit",
                          mode=mode, packet=packet, size=size, prefix=size, fault="commit")
                for case, data, status, consumed, staged, fault in (
                    ("final_tag", packet[:-1] + bytes([packet[-1] ^ 1]), "open_failed", len(packet), s.minimum, ""),
                    ("trailing", packet + b"\x00\x00", "trailing_data", len(packet)+1, s.minimum, ""),
                    ("short_sink", packet, "short_write", frames[-2].end, 1, "short_sink"),
                    ("sink_error", packet, "test_io", frames[-2].end, 0, "sink"),
                ):
                    reject = {"status": status, "owned": True, "consumed": consumed, "bytes": staged, "match": True,
                              "committed": 0, "aborted": 1, "published": 0, "ordered": False}
                    self.call(self.rx, f"{name}/commit_{case}", reject, "decrypt_commit", packet=data,
                              size=size, prefix=staged, mode=mode, fault=fault)

    def policy(self, strict):
        denied = strict and self.sid in (0x12, 0x13, 0x32, 0x42)
        status = "unsupported_suite" if denied else "ok"
        for mode in ("", "psk") if self.sid in (0x31, 0x32) else ("",):
            expected = {"strict": strict}
            for operation in ("seal", "open", "writer", "reader"):
                expected[operation] = [status, status]
                expected[operation + "_consistent"] = True
            self.call(self.tx, f"{mode or 'standard'}/support", expected, "policy", mode=mode)
            if denied:
                self.call(self.tx, f"{mode or 'standard'}/seal", {"status": status, "packet": False}, "seal", mode=mode)
                self.call(self.tx, f"{mode or 'standard'}/open", opening(status), "open", packet=b"\xff", mode=mode)
                self.call(self.tx, f"{mode or 'standard'}/writer", {"init": status, "writer": False, "consumed": 0},
                          "write_stream", mode=mode)
                self.call(self.tx, f"{mode or 'standard'}/reader", initializing(status, 0),
                          "read_stream", packet=b"\xff", mode=mode)
            elif strict:
                label = mode or "standard"
                packet = self.call(self.tx, f"{label}/seal", {"status": "ok", "packet": True}, "seal",
                                   size=1, mode=mode)
                self.call(self.tx, f"{label}/open", {"status": "ok", "bytes": 1, "match": True}, "open",
                          packet=packet, size=1, prefix=1, mode=mode)
                self.strict_stream(mode)

    def strict_stream(self, mode, denied_packet=None):
        label = mode or "standard"
        chunk = self.s.minimum
        if denied_packet is not None:
            self.call(self.tx, f"{label}/writer", {"init": "unsupported_suite", "writer": False, "consumed": 0},
                      "write_stream", chunk=chunk, mode=mode)
            if self.record(f"{label}/input_mode", True, denied_packet[:2] == bytes([0x32, self.sid])):
                self.read(f"{label}/reader", denied_packet, initializing("unsupported_suite", 0), mode=mode)
            return
        packet = self.call(self.tx, f"{label}/writer",
                           {"init": "ok", "writer": True, "accepted": True, "close": "ok",
                            "write_after": "closed", "rekey_after": "closed", "terminal": True},
                           "write_stream", size=1, chunk=chunk, mode=mode)
        delegate = ((3, 0),) if mode == "delegate" else ()
        frames = frame_layout(self.s, delegate + ((1, 1),))
        wire_mode = {"": 1, "delegate": 2, "psk": 3}[mode]
        self.record(f"{label}/wire", True, check_wire(self.s, self.sid, wire_mode, chunk, frames, packet))
        end = frames[-1].end
        released = [(1, end)]
        self.read(f"{label}/reader", packet, trace_expected(self.s.header, released, 512, "eof", end),
                  released=released, size=1, mode=mode)
        if self.s.sig:
            self.read(f"{label}/wrong_sender", packet, initializing("open_failed", self.s.header),
                      fault="sender", mode=mode)


def load_archive():
    with gzip.open(ARCHIVE, "rt", encoding="utf-8") as file:
        fixtures = json.load(file)
    return {f["Spec"]["ID"]: {int(m): base64.b64decode(packet, validate=True) for m, packet in f["Packets"].items()}
            for f in fixtures if f["Spec"]["ID"] in SUITES}


STRICT_LABELS = ("strict_sender", "strict_receiver")


def strict_startup(path):
    proc = subprocess.run([str(path.resolve()), str(ARCHIVE)], env=debug_env(True), stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10, check=False)
    # The diagnostic prefix/version can differ; require the runtime's reason,
    # not a generic panic, a missing executable, or an ordinary EOF exit.
    first_line = proc.stderr.partition(b"\n")[0]
    return (proc.returncode != 0 and not proc.stdout and first_line.startswith(b"panic: fips140:")
            and b"incompatible with the purego build tag" in first_line)


def matrix(sender, receiver, report):
    archive = load_archive()
    purego = set()
    delegate_inputs = {}
    with ExitStack() as stack:
        peers = [stack.enter_context(Peer(p)) for p in (sender, receiver)]
        for label, peer in zip(STRICT_LABELS, peers, strict=True):
            settings, packet = peer.call(0x11, "build")
            if (settings.keys() != {"go", "os", "arch", "purego", "fips"} or settings["fips"] is not False
                    or type(settings["purego"]) is not bool or packet):
                raise RuntimeError("consumer returned invalid build configuration")
            report.peers.append(settings)
            if settings["purego"]:
                purego.add(label)
        for index, direction in enumerate(DIRECTIONS):
            for sid, suite in SUITES.items():
                run = History(report, sid, direction, peers[index], peers[1-index])
                run.replay(archive[sid])
                run.call(run.tx, "keys", {"round_trip": True}, "keys")
                run.policy(False)
                run.singles("")
                run.streams("")
                run.stream_io("")
                if sid in (0x31, 0x32):
                    run.singles("psk")
                    run.streams("psk")
                    run.stream_io("psk")
                if suite.sig:
                    delegated = run.streams("delegate")
                    if sid == 0x42:
                        delegate_inputs[STRICT_LABELS[index]] = delegated
                    run.stream_io("delegate")
    with ExitStack() as stack:
        for label, path in zip(STRICT_LABELS, (sender, receiver), strict=True):
            if label in purego:
                startup = {"purego_incompatible": strict_startup(path)}
                for sid in SUITES:
                    report.record(sid, f"{label}/startup", {"purego_incompatible": True}, startup)
                continue
            peer = stack.enter_context(Peer(path, strict=True))
            for sid in SUITES:
                run = History(report, sid, label, peer, peer)
                run.policy(True)
                if sid == 0x41:
                    run.strict_stream("delegate")
                elif sid == 0x42:
                    run.strict_stream("delegate", denied_packet=delegate_inputs[label])
                run.call(peer, "keys", {"round_trip": True}, "keys")
                if sid in (0x11, 0x31, 0x41):
                    run.replay(archive[sid])
    return purego


def required_coverage(purego=()):
    # Independent release floor: do not build this from emitted cases, peer
    # declarations, or the code that enumerates cuts.
    required = set()
    for sid in (0x11, 0x12, 0x13, 0x31, 0x32, 0x41, 0x42):
        envelope = ("salt_or_nonce",) if sid < 0x30 else ("classical", "envelope_body", "envelope_tag")
        common_fields = ("version_mode", "suite", *envelope)

        def require_single(scenarios, name):
            scenarios.update(f"{name}/single/cut/{field}_{where}"
                             for field in (*common_fields, "body", "tag")
                             for where in ("before", "at") if (field, where) != ("tag", "at"))

        def require_stream(scenarios, name, frame_count):
            ends = {*common_fields, "chunk_limit"}
            ends.update(f"frame{i}_{f}" for i in range(frame_count)
                        for f in ("length", "type", "payload", "tag"))
            for segment in (0, 1, -31):
                scenarios.add(f"{name}/complete/{segment}")
                for f in ends:
                    scenarios.add(f"{name}/cut/{f}_before/{segment}")
                    if f != f"frame{frame_count-1}_tag":
                        scenarios.add(f"{name}/cut/{f}_at/{segment}")
            scenarios.update(f"{name}/frame{i}_tag" for i in range(frame_count))
        for direction in DIRECTIONS:
            scenarios = {"keys", "standard/support", "archive/single", "archive/stream/wire"}
            require_single(scenarios, "archive")
            require_stream(scenarios, "archive/stream", 3)
            modes = ["standard"]
            if sid in (0x31, 0x32):
                modes.append("psk")
            if sid in (0x41, 0x42):
                modes.append("delegate")
                scenarios.update({"standard/single/max", "standard/single/max_plus_one", "standard/single/open_max_plus_one",
                                  "archive/single/sender", "standard/single/sender", "standard/stream/history/sender",
                                  "delegate/stream/history/sender", "delegate/stream/short_delegate"})
            for mode in modes:
                if mode != "delegate":
                    scenarios.update(f"{mode}/single/{item}" for item in (
                        "size0/open", "size1/open", "size214/open", "size215/open", "aad", "key", "version", "mode",
                        "suite", "tag", "append/prefix/open", "append/reallocate/open", "append/input_overlap/open",
                        "append/offset_overlap/open", "append/aad_overlap/open", "append/bad_tag", "append/wrong_key"))
                    scenarios.update(f"{mode}/single/append/{shape}/seal" for shape in (
                        "prefix", "reallocate", "input_overlap", "offset_overlap", "aad_overlap"))
                    require_single(scenarios, mode)
                # Wire v3: 0 means use the default. Only positive limits below
                # 1 KiB (64 KiB for AuthBox) or above 1 MiB are invalid.
                below = 65535 if sid in (0x41, 0x42) else 1023
                for cap in (below, 1048577):
                    scenarios.add(f"{mode}/stream/max_chunk/invalid_reader_cap_{cap}")
                    scenarios.add(f"{mode}/stream/chunk{cap}/reject")
                for item in ("history/send", "history/close_early", "history/close_after_data", "history/abort_early",
                             "history/verify_end", "history/verify_truncated", "history/verify_trailing",
                             "history/reader_cap_equal", "history/reader_cap_smaller", "pre_rekey/verify_buffered",
                             "history/aad", "history/key",
                             "history/version", "history/mode", "history/suite", "history/trailing", "history/frame_type",
                             "history/frame_length", "history/chunk_zero", "history/chunk_below_min", "history/chunk_above_max",
                             "empty/open", "pre_rekey/open", "post_rekey/open", "abort/open", "max_chunk/open",
                             "post_rekey/reader_cap_equal", "max_chunk/reader_cap_equal",
                             "max_chunk/reader_cap", "short_header", "short_data", "short_rekey", "short_final",
                             "helpers/success/encrypt", "helpers/success/decrypt", "helpers/success/commit",
                             "helpers/source_failure/encrypt", "helpers/source_failure/decrypt",
                             "helpers/source_failure/commit", "helpers/commit_failure", "helpers/commit_final_tag",
                             "helpers/commit_trailing", "helpers/commit_short_sink", "helpers/commit_sink_error"):
                    scenarios.add(f"{mode}/stream/{item}")
                require_stream(scenarios, f"{mode}/stream/history", 6 if mode == "delegate" else 5)
                if mode == "psk":
                    scenarios.update(("psk/single/psk", "psk/single/anonymous", "psk/stream/history/psk", "psk/stream/history/anonymous"))
            required.update((f"{sid:#04x}", f"{direction}/{s}") for s in scenarios)
        for label in STRICT_LABELS:
            if label in purego:
                required.add((f"{sid:#04x}", f"{label}/startup"))
                continue
            items = {"standard/support", "keys", "standard/seal", "standard/open", "standard/writer", "standard/reader"}
            if sid in (0x11, 0x31, 0x41):
                items.update(("archive/single", "archive/stream/complete/0", "standard/wire"))
                require_single(items, "archive")
            if sid in (0x31, 0x32):
                items.update(f"psk/{action}" for action in ("support", "seal", "open", "writer", "reader"))
            if sid == 0x41:
                items.update(("standard/wrong_sender", "delegate/wire", "delegate/writer", "delegate/reader", "delegate/wrong_sender"))
            if sid == 0x42:
                items.update(("delegate/input_mode", "delegate/writer", "delegate/reader"))
            required.update((f"{sid:#04x}", f"{label}/{s}") for s in items)
    return required


def validate_coverage(cases, purego=()):
    if set(purego) == set(STRICT_LABELS):
        raise ValueError("native binary required for strict Box policy evidence")
    seen = set()
    for row in cases:
        key = (row["id"], row["scenario"])
        if key in seen:
            raise ValueError(f"duplicate box case: {key}")
        seen.add(key)
    missing = required_coverage(purego) - seen
    if missing:
        raise ValueError(f"missing {len(missing)} required box cases (first: {min(missing)})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sender", required=True, type=Path)
    parser.add_argument("--receiver", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    report = Report()
    try:
        purego = matrix(args.sender, args.receiver, report)
    finally:
        args.out.write_text(json.dumps({"cases": report.cases, "peers": report.peers}, separators=(",", ":")) + "\n", encoding="utf-8")
    validate_coverage(report.cases, purego)
    failed = [row for row in report.cases if not row["passed"]]
    if failed:
        raise SystemExit(f"{len(failed)} box cases failed (first: {failed[0]['id']} {failed[0]['scenario']})")


if __name__ == "__main__":
    main()
