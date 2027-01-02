#!/usr/bin/env python3
"""Exercise independently linked Cascade peers; record only public outcomes."""

import argparse
import base64
import json
import selectors
import subprocess
import sys
import tempfile
from pathlib import Path

# Wire v3 dimensions: (classical public key, PQ public keys in order, PQ
# ciphertexts in order, handshake tag, transport tag). The controller models
# framing and public state transitions; it does not derive any protocol key.
PROFILES = {
    0x21: (56, (1568,), (1568,), 32, 32),
    0x22: (133, (1568,), (1568,), 48, 16),
    0x23: (56, (2067,), (1847,), 32, 32),
    0x24: (56, (1568, 7237), (1568, 14421), 48, 16),
    0x25: (56, (2067, 7237), (1847, 14421), 32, 32),
    0x26: (56, (1568,), (1568,), 48, 16),
}
SEGMENT = 1 << 18
BATCH = 4096
APP_SIZE = 18  # Size of the local fixture, not its contents.


class Mismatch(Exception):
    pass


class Peer:
    def __init__(self, binary, role, fixture):
        self.role = role
        self.proc = subprocess.Popen([binary, role, fixture], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.ready = selectors.DefaultSelector()
        self.ready.register(self.proc.stdout, selectors.EVENT_READ)

    def call(self, op, **args):
        try:
            for k, v in args.items():
                if isinstance(v, bytes):
                    args[k] = base64.b64encode(v).decode('ascii')
            self.proc.stdin.write(json.dumps({'op': op, **args}).encode() + b'\n')
            self.proc.stdin.flush()
            if not self.ready.select(timeout=45):
                raise RuntimeError('peer response timed out')
            return json.loads(self.proc.stdout.readline())
        except (OSError, ValueError):
            raise RuntimeError('peer protocol stopped responding') from None

    def close(self):
        self.ready.close()
        try:
            self.proc.stdin.close()
            self.proc.wait(timeout=3)
        except (OSError, subprocess.TimeoutExpired):
            self.proc.kill()
            self.proc.wait()
        finally:
            self.proc.stdout.close()


def wire(response, field='wire'):
    return base64.b64decode(response.get(field) or '', validate=True)


def flight_fields(suite, pattern, flight, *, app=0, hint=0):
    """Field order and framing: docs/cascade-pqs-spec.md, Handshake flights and ModeXX/ModeIK."""
    pk0, epks, cts, tag, _ = PROFILES[suite]
    static = pk0 + sum(epks)
    cpace = pk0 if suite != 0x22 else 0
    if pattern == 'XX':
        return {
            1: (2, pk0, *epks),
            2: (pk0, *cts, cpace, static, 32, tag),
            3: (cpace, *cts, tag, static, 32, app, tag),
            4: (*cts, 32, tag),
        }[flight]
    if flight == 1:
        tags = (tag,) * (len(cts) + 1)
        return (2, cpace, pk0, *epks, *cts, static, 2, hint, *tags)
    return (cpace, pk0, *cts, *cts, 32, app, tag, tag)


def cut_points(fields):
    """One byte before and at every field boundary, excluding the complete flight."""
    total = sum(fields)
    off, cuts = 0, {0}
    for size in fields:
        off += size
        cuts.update(point for point in (off - 1, off) if 0 <= point < total)
    return sorted(cuts)


def cut_read_trace(cut, frame_length, payload_length, close_length, limit):
    """One Data frame plus Close: release Data only if its tag is present."""
    data = cut >= frame_length
    reads = [{'n': min(limit, payload_length - off), 'consumed': frame_length if off == 0 else 0,
              'status': 'ok'} for off in range(0, payload_length, limit)] if data else []
    reads.append({'n': 0, 'consumed': cut - (frame_length if data else 0),
                  'status': 'eof' if cut == frame_length + close_length else 'truncated'})
    return reads


def stream_frames(data):
    """Decode public record boundaries without looking inside ciphertext."""
    sizes = []
    off = 0
    while off + 4 <= len(data):
        end = off + 4 + int.from_bytes(data[off:off + 4], 'big')
        if end > len(data):
            break
        sizes.append(end - off)
        off = end
    return sizes, off


class History:
    def __init__(self, peers, public, suite, pattern, transport, scenario):
        self.peers, self.public, self.suite = peers, public, suite
        self.pattern, self.transport = pattern, transport
        self.row = {'id': hex(suite), 'pattern': pattern, 'transport': transport,
                    'scenario': scenario, 'expected': [], 'observed': [], 'passed': False}
        self.tag = PROFILES[suite][-1]
        self.mask = False

    def check(self, event, expected, observed, **meta):
        # Callers supply explicit public fields, not whole peer responses.
        label = {'event': event, **meta}
        self.row['expected'].append({**label, **expected})
        self.row['observed'].append({**label, **observed})
        if expected != observed:
            raise Mismatch

    def call(self, side, op, want='ok', *, checks=None, label=None, **args):
        answer = self.peers[side].call(op, **args)
        expected = {'status': want, **(checks or {})}
        self.check(label or op, expected, {key: answer.get(key) for key in expected},
                   peer=self.peers[side].role)
        return answer

    def start(self, side, *, policy=None, auth='', context='matrix-v3', mask=None,
              window=0, hint=0, want='ok'):
        if policy is None:
            policy = 'pin' if self.pattern == 'IK' or side == 1 else 'verify'
        return self.call(side, 'start', want, checks={'handshake': want == 'ok'},
                         public=self.public[1 - side], policy=policy, auth=auth, context=context,
                         mask=self.mask if mask is None else mask, window=window, hint=hint)

    def write_flight(self, flight, *, app=False, hint=0, want='ok'):
        side = (flight - 1) % 2
        size = sum(flight_fields(self.suite, self.pattern, flight,
                                 app=APP_SIZE if app else 0, hint=hint)) if want == 'ok' else 0
        result = self.call(side, 'write-flight', want, app=app, checks={'size': size}, label=f'write-f{flight}')
        packet = wire(result)
        self.check(f'wire-f{flight}', {'size': size}, {'size': len(packet)})
        if flight == 1 and want == 'ok':
            self.check('start-header', {'header': [0x30 if self.pattern == 'XX' else 0x31, self.suite]},
                       {'header': list(packet[:2])})
        return packet

    def read_flight(self, flight, packet, *, app=False, calls=0, want='ok', label=None):
        return self.call(flight % 2, 'read-flight', want, wire=packet,
                         label=label or f'read-f{flight}',
                         checks={'size': APP_SIZE if app else 0, 'app': app, 'calls': calls, 'callback_ok': True})

    def finish(self, side, *, used_psk=False, want='ok', label=None):
        ok = want == 'ok'
        expected = {'done': ok, 'session': ok, 'info': ok}
        if ok:
            expected.update(pattern=self.pattern, used_psk=used_psk, peer_match=True, suite=self.suite)
        return self.call(side, 'finish', want, checks=expected, label=label)

    def confirm(self, side, confirmed, want=None, *, remember=False):
        return self.call(side, 'remember' if remember else 'confirm', want or ('ok' if confirmed else 'not-confirmed'),
                         checks={'confirmed': confirmed, 'zero_on_error': True})

    def connect(self, *, client=None, server=None, used_psk=False, legacy=False, hint=0, window=0):
        client, server = dict(client or {}), dict(server or {})
        client.setdefault('hint', hint)
        server.setdefault('hint', hint)
        client.setdefault('window', window)
        server.setdefault('window', window)
        self.start(0, **client)
        self.start(1, **server)
        # Check the same two peers before the first flight, then run the public
        # pattern schedule independently of what the peers advertise.
        self.finish(0, want='invalid-input', label='premature-finish')
        self.finish(1, want='invalid-input', label='premature-finish')
        client_calls, server_calls = 0, 0
        for flight in range(1, 5 if self.pattern == 'XX' else 3):
            if self.pattern == 'XX':
                app = legacy and flight == 3
                if flight == 3 and not legacy:
                    self.write_flight(flight, app=True, want='invalid-input')
                if flight == 2 and client.get('policy', 'verify') == 'verify':
                    client_calls += 1
                if flight == 3 and server.get('policy') == 'verify':
                    server_calls += 1
            else:
                app = flight == 2
                if flight == 1 and (server.get('auth', '').startswith(('required', 'optional')) or server.get('auth') == 'ticket'):
                    server_calls += 1
            if not app and (self.pattern == 'IK' or flight != 3):
                self.write_flight(flight, app=True, want='invalid-input')
            self.read_flight(flight, self.write_flight(flight, app=app, hint=hint), app=app,
                             calls=server_calls if flight % 2 else client_calls)
        a, b = (wire(self.finish(side, used_psk=used_psk), 'transcript') for side in (0, 1))
        self.check('transcript-agreement', {'equal': True}, {'equal': len(a) == 64 and a == b and any(a)})
        self.confirm(0, True)
        self.confirm(1, False)

    def seal(self, side, size=1, *, kind='', count=1, want='ok'):
        op = 'seal' if count == 1 else 'seal-batch'
        answer = self.call(side, op, want, size=size, kind=kind, count=count)
        data = wire(answer)
        if kind.startswith('ratchet-') and want == 'ok':
            length = sum(PROFILES[self.suite][1 if kind == 'ratchet-init' else 2]) + PROFILES[self.suite][0]
            length += 4 if kind == 'ratchet-init' else 40
        else:
            length = size if kind != 'close' else 0
        size_on_wire = count * (10 + self.tag + length) if want == 'ok' else 0
        self.check('datagram-wire', {'size': size_on_wire}, {'size': len(data)}, kind=kind or 'data', count=count)
        return data

    def opened(self, side, data, *, size=1, kind='data', epoch=0, seq=0, confirmed=False,
               want='ok', wrong=False, alias='', label=None):
        if want != 'ok':
            size, kind, epoch, seq, confirmed = 0, 'none', 0, 0, False
        return self.call(side, 'open', want, wire=data, wrongaad=wrong, kind=alias, label=label,
                         checks={'kind': kind, 'epoch': epoch, 'seq': seq, 'just_confirmed': confirmed,
                                 'size': size, 'match': True, 'has_ratchet': kind == 'ratchet-init'})

    def packet(self, sender, seq, *, epoch=0, size=1, kind='', confirmed=False):
        data = self.seal(sender, size, kind=kind)
        if not self.mask:
            header = bytes([(epoch & 3) << 6]) + seq.to_bytes(8, 'big')
            self.check('clear-datagram-header', {'valid': True}, {'valid': data.startswith(header)})
        self.opened(1 - sender, data, size=size if kind not in ('padding', 'close') else 0,
                    kind=kind or 'data', epoch=epoch, seq=seq, confirmed=confirmed)
        return data

    def attach(self, side, role, *, limit=0, wrong=False, want='ok'):
        self.call(side, role, want, limit=limit, wrongaad=wrong, checks={'attached': want == 'ok'})

    def stream_write(self, side, size=0, *, op='write-stream', count=1, chunk=0, mode='',
                     frame_sizes=None, want='ok', partial=0):
        if frame_sizes is None:
            frame_sizes = [size] * count if size and want == 'ok' else []
        expected_wire = [5 + self.tag + n for n in frame_sizes]
        expected_total = sum(expected_wire) + partial
        written = size * count if want == 'ok' and op.startswith('write-stream') else 0
        answer = self.call(side, op, want, size=size, chunk=chunk, count=count, mode=mode,
                           checks={'written': written, 'size': expected_total})
        data = wire(answer)
        sizes, consumed = stream_frames(data)
        self.check('stream-wire', {'frames': len(expected_wire), 'match': True, 'partial': partial},
                   {'frames': len(sizes), 'match': sizes == expected_wire, 'partial': len(data) - consumed})
        if chunk and expected_total > chunk and not mode:
            self.check('short-write-progress', {'multiple': True}, {'multiple': answer['writes'] > 1})
        return data

    def stream_read(self, side, data, *, size=0, limit=4096, chunk=0, want='ok',
                    pattern_size=0, consumed=None, label=None, calls=None, trace=None):
        expected = {'size': size, 'match': True, 'progress': True, 'complete': want == 'eof',
                    'consumed': len(data) if consumed is None else consumed}
        if calls is not None:
            expected.update(calls=calls[0], data_reads=calls[1], max_read=calls[2])
        if trace is not None:
            expected['read_trace'] = trace
        self.call(side, 'read-stream', want, wire=data, size=pattern_size, count=size, limit=limit,
                  chunk=chunk, kind='trace' if trace is not None else '',
                  mode='drain' if want != 'ok' else '', checks=expected, label=label)

    def exchange(self):
        if self.transport == 'datagram':
            packet = self.seal(0, 41)
            self.opened(1, packet, wrong=True, want='open-failed', label='bad-first-aad')
            self.confirm(1, False)
            self.opened(1, packet, size=41, confirmed=True)
            self.opened(1, packet, want='open-failed', label='first-packet-replay')
            self.packet(1, 0, size=33)
        else:
            for side in (0, 1):
                self.attach(side, 'writer')
                self.attach(1 - side, 'reader')
                data = self.stream_write(side, 41, chunk=3)
                self.stream_read(1 - side, data, size=41, limit=7, chunk=2, calls=(6, 6, 7))
        self.confirm(1, True)

    def close_streams(self):
        for sender in (0, 1):
            close = self.stream_write(sender, op='close-stream', frame_sizes=[0])
            self.stream_read(1 - sender, close, want='eof', calls=(1, 0, 0))
            self.stream_write(sender, op='close-stream')
            self.stream_write(sender, 1, want='closed')
            self.stream_read(1 - sender, close, want='eof', consumed=0)
            self.call(1 - sender, 'close-reader', checks={'complete': True})


def basic(h):
    h.connect()
    h.exchange()
    for side in (0, 1):
        h.confirm(side, True, remember=h.pattern == 'XX')
    if h.transport == 'stream':
        h.close_streams()


def resume(h):
    h.connect(client={'auth': 'ticket'}, server={'auth': 'ticket'}, used_psk=True, hint=8)
    h.exchange()
    if h.transport == 'stream':
        h.close_streams()


def handshake_auth(h, auth, *, legacy=False):
    opts = {'auth': auth}
    if legacy:
        opts['policy'] = 'any'
    h.connect(client=opts, server=opts, used_psk=bool(auth), legacy=legacy)
    h.exchange()


def resolver_case(h, auth, *, use_key=True, succeeds=False, hint=17):
    h.start(0, auth='resume' if use_key else '', hint=hint)
    h.start(1, auth=auth, hint=hint if use_key else 0)
    first = h.write_flight(1, hint=hint if use_key else 0)
    terminal = {'lookup-error': 'lookup-error', 'error-into': 'lookup-error',
                'destroyed': 'key-destroyed', 'cancel': 'canceled'}
    if auth in terminal:
        h.read_flight(1, first, calls=1, want=terminal[auth])
        h.finish(1, want='key-destroyed')
        h.write_flight(2, app=True, want='key-destroyed')
        h.finish(0, want='invalid-input')
        return
    h.read_flight(1, first, calls=1)
    second = h.write_flight(2, app=True)
    if succeeds:
        h.read_flight(2, second, app=True)
        a, b = (wire(h.finish(side, used_psk=use_key), 'transcript') for side in (0, 1))
        h.check('transcript-agreement', {'equal': True}, {'equal': len(a) == 64 and a == b and any(a)})
        h.confirm(0, True)
        h.confirm(1, False)
        h.exchange()
        return
    h.read_flight(2, second, want='open-failed')
    h.finish(0, want='key-destroyed')
    h.finish(1, used_psk=auth != 'optional-empty')
    h.confirm(1, False)


def mismatch(h, *, client=None, server=None, fail_at=2, calls=0, error='open-failed'):
    h.start(0, **(client or {}))
    h.start(1, **(server or {}))
    for flight in range(1, fail_at):
        approved = (h.pattern == 'XX' and flight == 2 and (client or {}).get('policy', 'verify') == 'verify')
        h.read_flight(flight, h.write_flight(flight, app=h.pattern == 'IK' and flight == 2), calls=int(approved))
    receiver = fail_at % 2
    app = (h.pattern == 'IK' and fail_at == 2) or (fail_at == 3 and (client or {}).get('policy') == 'any')
    packet = h.write_flight(fail_at, app=app)
    h.read_flight(fail_at, packet, calls=calls, want=error)
    # An IK/XX F1 rejection before peer verification does not consume an
    # unbound server handshake. No response can be emitted in either case.
    fatal = fail_at != 1 or calls != 0
    want = 'key-destroyed' if fatal else 'invalid-input'
    h.finish(receiver, want=want)
    if fail_at < (2 if h.pattern == 'IK' else 4):
        h.write_flight(fail_at + 1, want=want)
    if h.pattern == 'IK' and fail_at == 2:
        h.finish(1, used_psk=bool((server or {}).get('auth')))
        h.confirm(1, False)


def bad_header(h, first_byte, suite_byte=None):
    h.start(0)
    h.start(1)
    first = h.write_flight(1)
    packet = bytes([first_byte, h.suite if suite_byte is None else suite_byte]) + first[2:]
    h.read_flight(1, packet, want='open-failed')
    h.finish(1, want='invalid-input')
    h.write_flight(2, want='invalid-input')
    h.read_flight(1, first)


def cut_handshake(h, flight):
    hint = 17 if (h.pattern, flight) == ('IK', 1) else 0

    def prepare():
        h.start(0, policy='any' if h.pattern == 'XX' else 'pin', auth='resume' if hint else '', hint=hint)
        h.start(1, policy='any', auth='required' if hint else '', hint=hint)
        for step in range(1, flight):
            h.read_flight(step, h.write_flight(step))
        return h.write_flight(flight, app=app, hint=hint)

    app = (h.pattern, flight) in (('XX', 3), ('IK', 2))
    fields = flight_fields(h.suite, h.pattern, flight, app=APP_SIZE if app else 0, hint=hint)
    # First-flight framing errors leave the server ready for the original
    # flight. Later failures may consume the handshake; isolate their cuts.
    packet = prepare() if flight == 1 else None
    for cut in cut_points(fields):
        data = packet if packet is not None else prepare()
        h.read_flight(flight, data[:cut], want='open-failed', label=f'reject-f{flight}-at-{cut}')
    if packet is not None:
        h.finish(1, want='invalid-input')
        h.write_flight(2, want='invalid-input')
        h.read_flight(1, packet, calls=int(hint != 0))
        return
    # At least one terminal read failure must prevent Finish or exports. XX F3
    # has a special retryable Block3A gate; a complete A and truncated B uses
    # its fatal path (tested separately below).
    if (h.pattern, flight) != ('XX', 3):
        h.finish(flight % 2, want='key-destroyed')


def omit_ik_layer(h, *, with_tag):
    h.start(0)
    h.start(1)
    first = h.write_flight(1)
    # Truncate the wire sample by exactly the additional contribution size
    # (with or without its envelope). This is not a new authenticated flight.
    removed = PROFILES[h.suite][2][1] + (PROFILES[h.suite][3] if with_tag else 0)
    h.read_flight(1, first[:-removed], want='open-failed', label='reject-short-ik-layer')
    h.read_flight(1, first)


def xx_gate(h, *, failures, fatal):
    h.start(0, policy='any')
    h.start(1, policy='any')
    for step in (1, 2):
        h.read_flight(step, h.write_flight(step))
    third = h.write_flight(3, app=True)
    a = PROFILES[h.suite][0] if h.suite != 0x22 else 0
    a += sum(PROFILES[h.suite][2]) + PROFILES[h.suite][3]
    # Preserve framing and use ordinary corruption of the wire sample. No
    # ciphertext, tag or new authenticated frame is constructed by the runner.
    offset = a if fatal and failures == 1 else 0
    corrupt = third[:offset] + bytes([third[offset] ^ 1]) + third[offset+1:]
    for _ in range(failures):
        h.read_flight(3, corrupt, want='open-failed')
    if fatal:
        h.finish(1, want='key-destroyed')
        h.write_flight(4, want='key-destroyed')
    else:
        h.read_flight(3, third, app=True)
        h.read_flight(4, h.write_flight(4))
        h.finish(1)
        h.finish(0)


def datagram_replay(h, window, masked):
    h.mask = masked
    h.connect(window=window)
    h.exchange()
    width = window or 128
    stride = 11 + h.tag
    for sender in (0, 1):
        # With newest at W+1, sequence 1 is stale and sequence 2 is
        # the oldest acceptable. For W=1, packet 2 is the newest itself.
        data = h.seal(sender, count=width + 1)
        newest = data[-stride:]
        h.opened(1 - sender, newest, wrong=True, want='open-failed', label='bad-newest-aad')
        h.opened(1 - sender, newest, seq=width+1)
        if width > 1:
            h.opened(1 - sender, data[stride:2*stride], seq=2, label='reordered-window-edge')
            h.opened(1 - sender, data[stride:2*stride], want='open-failed', label='reordered-duplicate')
        h.opened(1 - sender, data[:stride], want='open-failed', label='outside-window')
        h.opened(1 - sender, newest, want='open-failed', label='newest-duplicate')
        h.packet(sender, width+2, kind='control', size=7)
        h.packet(sender, width+3, kind='padding', size=9)
        h.packet(sender, width+4, kind='close', size=0)
        h.opened(1 - sender, newest, want='open-failed', label='duplicate-after-close')


def datagram_bounds(h):
    h.connect()
    maximum = (1 << 20) if h.tag == 32 else (64 << 10)
    for invalid in ('overlap', 'exact-overlap'):
        h.seal(0, 12, kind=invalid, want='invalid-input')
    h.seal(0, maximum+1, want='too-large')
    h.seal(0, -1, kind='padding', want='invalid-input')
    h.attach(0, 'writer', limit=1023, want='invalid-input')
    h.attach(1, 'reader', limit=maximum+1, want='invalid-input')
    data = h.seal(0, 12, kind='disjoint')
    for cut in (0, 1, 8, 9, 10, 10 + h.tag, len(data)-1):
        h.opened(1, data[:cut], want='open-failed', label=f'datagram-cut-{cut}')
    for invalid in ('overlap', 'exact-overlap'):
        h.opened(1, data, alias=invalid, want='invalid-input')
    h.confirm(1, False)
    h.opened(1, data, size=12, alias='disjoint', confirmed=True)
    h.packet(0, 1, size=0)
    h.packet(0, 2, size=maximum)
    h.packet(1, 0, size=maximum)
    h.attach(0, 'writer', want='invalid-input')
    h.attach(1, 'reader', want='invalid-input')
    for side in (0, 1):
        h.call(side, 'destroy')
        h.call(side, 'destroy', label='destroy-idempotent')
        h.confirm(side, False, want='key-destroyed')
        h.seal(side, want='key-destroyed')
        h.opened(side, data, want='key-destroyed')


def datagram_segment(h):
    h.mask = True
    h.connect(window=4)
    h.packet(0, 0, confirmed=True)
    stride = 11 + h.tag
    for seq in range(1, SEGMENT-3, BATCH):
        count = min(BATCH, SEGMENT-3-seq)
        data = h.seal(0, count=count)
        h.call(1, 'open-batch', wire=data, size=1, limit=stride,
               checks={'count': count, 'epoch': 0, 'first': seq, 'last': seq+count-1, 'match': True})
    delayed, before, last, first, after = (h.seal(0) for _ in range(5))
    h.opened(1, first, wrong=True, want='open-failed', label='failed-next-segment-probe')
    h.opened(1, before, seq=SEGMENT-2, label='old-segment-after-failed-probe')
    h.opened(1, first, seq=SEGMENT, label='first-new-segment')
    h.opened(1, last, seq=SEGMENT-1, label='reordered-last-old-segment')
    h.opened(1, after, seq=SEGMENT+1, label='one-past-segment-boundary')
    # This checks the replay window. TestEpochSpeculativeProbeAndGraceCore
    # separately observes the old segment's initial grace counter.
    h.opened(1, delayed, want='open-failed', label='old-segment-outside-replay-window')
    h.opened(1, first, want='open-failed', label='new-segment-replay')


def ratchet(h, initiator, epoch, seq, *, challenge=False):
    responder = 1 - initiator
    req = h.seal(initiator, 0, kind='ratchet-init')
    h.opened(responder, req, size=0, kind='ratchet-init', epoch=epoch, seq=seq[initiator])
    resp = h.seal(responder, 0, kind='ratchet-response')
    if challenge:
        h.opened(initiator, resp, wrong=True, want='open-failed', label='bad-ratchet-response')
        h.packet(initiator, seq[initiator]+1, epoch=epoch)
        h.packet(responder, seq[responder]+1, epoch=epoch)
    h.opened(initiator, resp, size=0, kind='ratchet-complete', epoch=epoch, seq=seq[responder])
    first = h.seal(initiator)
    if challenge:
        h.opened(responder, first, wrong=True, want='open-failed', label='failed-pending-epoch-probe')
        h.packet(responder, seq[responder]+2, epoch=epoch)
    h.opened(responder, first, epoch=epoch+1, label='pending-epoch-accepted')
    h.packet(responder, 0, epoch=epoch+1)


def alternate_ratchets(h):
    h.connect(window=4)
    h.exchange()
    stale = h.seal(0)
    for epoch in range(4):
        ratchet(h, epoch % 2, epoch, [2, 1] if epoch == 0 else [1, 1], challenge=epoch == 0)
    h.opened(1, stale, want='open-failed', label='epoch-tag-wrap-rejects-epoch-zero')
    h.packet(0, 1, epoch=4)
    h.packet(1, 1, epoch=4)


def simultaneous_ratchets(h, *, late):
    h.mask = True
    h.connect(window=4)
    h.exchange()
    requests = [h.seal(side, 0, kind='ratchet-init') for side in (0, 1)]
    # Normalize a randomized public-key ordering into observable winner/loser
    # properties. No key, ordering bit or role choice is persisted.
    winner = 0 if h.public[0] <= h.public[1] else 1
    loser = 1 - winner

    def opened_as(side, packet, kind, label):
        answer = h.peers[side].call('open', wire=packet)
        expected = {'status': 'ok', 'kind': kind, 'epoch': 0, 'seq': 1,
                    'size': 0, 'has_ratchet': kind == 'ratchet-init'}
        h.check(label, expected, {k: answer.get(k) for k in expected})

    if not late:
        opened_as(winner, requests[loser], 'padding', 'winner-ignores-concurrent-init')
    opened_as(loser, requests[winner], 'ratchet-init', 'loser-accepts-winner-init')
    response = h.peers[loser].call('seal', kind='ratchet-response')
    packet = wire(response)
    want = 50 + h.tag + PROFILES[h.suite][0] + sum(PROFILES[h.suite][2])
    h.check('loser-response', {'status': 'ok', 'size': want},
            {'status': response.get('status'), 'size': len(packet)})
    answer = h.peers[winner].call('open', wire=packet)
    expected = {'status': 'ok', 'kind': 'ratchet-complete', 'epoch': 0, 'seq': 2, 'size': 0}
    h.check('winner-accepts-response', expected, {k: answer.get(k) for k in expected})
    for sender, receiver in ((winner, loser), (loser, winner)):
        out = h.peers[sender].call('seal', size=1)
        answer = h.peers[receiver].call('open', wire=wire(out))
        expected = {'status': 'ok', 'kind': 'data', 'epoch': 1, 'seq': 0, 'size': 1, 'match': True}
        h.check('winner-new-epoch' if sender == winner else 'loser-new-epoch',
                expected, {k: answer.get(k) for k in expected})
    if late:
        opened_as(winner, requests[loser], 'padding', 'winner-ignores-late-previous-epoch-init')


def previous_epoch_grace(h):
    h.connect(window=4)
    h.exchange()
    old = [h.seal(0) for _ in range(3)]
    ratchet(h, 0, 0, [4, 1])
    for seq in range(1, 8):
        accepted = h.packet(0, seq, epoch=1)
    h.opened(1, accepted, want='open-failed', label='current-packet-duplicate-not-counted')
    # Neither an invalid packet, duplicate, nor an accepted old epoch
    # packet may use the final grace unit.
    boundary = h.seal(0)
    h.opened(1, boundary, wrong=True, want='open-failed', label='authentication-failure-not-counted')
    h.opened(1, old[0], seq=1, label='old-epoch-with-one-grace-left')
    h.opened(1, old[0], want='open-failed', label='old-epoch-duplicate-not-counted')
    h.opened(1, old[1], seq=2, label='old-epoch-retry-before-expiry')
    h.opened(1, boundary, epoch=1, seq=8, label='last-current-packet-expires-old-epoch')
    h.opened(1, old[2], want='open-failed', label='old-epoch-expired')
    h.packet(0, 9, epoch=1)


def stream_segment(h):
    h.connect()
    h.attach(0, 'writer')
    h.attach(1, 'reader')
    for off in range(0, SEGMENT-1, BATCH):
        count = min(BATCH, SEGMENT-1-off)
        data = h.stream_write(0, 1, op='write-stream-batch', count=count)
        h.stream_read(1, data, size=count, pattern_size=1, calls=(count, count, 1))
    for label in ('before-segment', 'at-segment', 'after-segment'):
        frame = h.stream_write(0, 1)
        h.stream_read(1, frame, size=1, label=label, calls=(1, 1, 1))
    h.confirm(1, True)
    close = h.stream_write(0, op='close-stream', frame_sizes=[0])
    h.stream_read(1, close, want='eof')


def stream_rekey(h):
    h.connect()
    h.exchange()
    for sender in (0, 1):
        rekey = h.stream_write(sender, op='rekey-stream', frame_sizes=[0])
        h.stream_write(sender, op='rekey-stream')
        data = h.stream_write(sender, 13, chunk=2)
        h.stream_read(1 - sender, rekey + data, size=13, limit=5, chunk=1, calls=(3, 3, 5))
        rekey = h.stream_write(sender, op='rekey-stream', frame_sizes=[0])
        close = h.stream_write(sender, op='close-stream', frame_sizes=[0])
        h.stream_read(1 - sender, rekey + close, want='eof', calls=(1, 0, 0))


def stream_bounds(h):
    h.connect()
    maximum = (1 << 20) if h.tag == 32 else (64 << 10)
    h.attach(0, 'writer', limit=1023, want='invalid-input')
    h.attach(1, 'reader', limit=maximum+1, want='invalid-input')
    h.attach(0, 'writer', limit=maximum)
    h.attach(1, 'reader', limit=maximum)
    h.attach(0, 'writer', want='invalid-input')
    h.attach(1, 'reader', want='invalid-input')
    h.seal(0, want='invalid-input')
    h.seal(1, kind='ratchet-init', want='invalid-input')
    h.stream_write(0)
    frame = h.stream_write(0, maximum+1, frame_sizes=[maximum, 1])
    h.stream_read(1, frame, size=maximum+1, limit=maximum, calls=(2, 2, maximum))
    h.confirm(1, True)
    for side in (0, 1):
        h.call(side, 'destroy')
        h.confirm(side, False, want='key-destroyed')
    h.stream_write(0, 1, want='key-destroyed')
    h.stream_read(1, frame, want='key-destroyed', consumed=0)


def stream_reader_limits(h):
    h.connect()
    h.attach(0, 'writer', limit=2048)
    h.attach(1, 'reader', limit=1024)
    one = h.stream_write(0, 1024)
    two = h.stream_write(0, 1025)
    close = h.stream_write(0, op='close-stream', frame_sizes=[0])
    h.stream_read(1, one + two + close, size=1024, want='open-failed', consumed=len(one)+4,
                  calls=(2, 1, 1024))
    h.stream_read(1, close, want='open-failed', consumed=0)
    h.confirm(1, True)


def stream_failure(h, scenario):
    h.connect()
    h.attach(0, 'writer')
    h.attach(1, 'reader', wrong=scenario == 'bad-aad')
    if scenario in ('stall', 'error'):
        h.stream_write(0, 9, mode=scenario, want='short-write' if scenario == 'stall' else 'write-error',
                       partial=int(scenario == 'error'))
        h.stream_write(0, 9, want='key-destroyed')
        return
    first = h.stream_write(0, 31)
    final = h.stream_write(0, op='close-stream', frame_sizes=[0])
    if scenario == 'bad-aad':
        h.stream_read(1, first + final, want='open-failed', consumed=len(first), calls=(1, 0, 0))
        h.confirm(1, False)
        h.stream_read(1, final, want='open-failed', consumed=0)
        return
    raise ValueError('unknown stream failure case')


def stream_cuts(h):
    # The independent output oracle treats a Data frame as atomic and only an
    # authenticated Close as EOF. The same cuts run over two read schedules.
    sizes = [5+h.tag+23, 5+h.tag]
    end = sum(sizes)
    cuts = sorted({0, 1, 3, 4, 5, sizes[0]-1, sizes[0], sizes[0]+1,
                   sizes[0]+3, sizes[0]+4, end-1, end})
    for cut in cuts:
        for limit, chunk in ((5, 1), (64, 7)):
            h.connect()
            h.attach(0, 'writer')
            h.attach(1, 'reader')
            frame = h.stream_write(0, 23)
            close = h.stream_write(0, op='close-stream', frame_sizes=[0])
            trace = cut_read_trace(cut, sizes[0], 23, sizes[1], limit)
            prefix = sum(read['n'] for read in trace)
            status = trace[-1]['status']
            h.stream_read(1, (frame + close)[:cut], size=prefix, want=status, limit=limit, chunk=chunk,
                          trace=trace, label=f'cut-{cut}-buffer-{limit}-split-{chunk}')
            h.stream_read(1, frame + close, want=status, consumed=0, label='terminal-no-output',
                          trace=[{'n': 0, 'consumed': 0, 'status': status}])
            h.confirm(1, prefix != 0)


def stream_verify_end(h):
    h.connect()
    h.attach(0, 'writer')
    h.attach(1, 'reader')
    frame = h.stream_write(0, 33)
    final = h.stream_write(0, op='close-stream', frame_sizes=[0])
    h.stream_read(1, frame, size=1, limit=1, consumed=len(frame))
    h.call(1, 'verify-end', checks={'complete': True, 'consumed': len(final)}, wire=final+frame, chunk=1)
    h.stream_read(1, frame, want='eof', consumed=0)
    h.confirm(1, True)


def stream_unbound_contract(h):
    h.connect()
    h.attach(0, 'writer', limit=1024)
    h.attach(1, 'reader', limit=1024)
    h.call(1, 'close-reader', 'incomplete', checks={'complete': False})
    h.stream_write(0, op='abort-stream')
    h.stream_write(0, 1, want='key-destroyed')
    h.stream_read(1, b'', want='closed', consumed=0)


def scenarios(suite):
    # Resume immediately after each XX basic session, before another session
    # can replace it; the remembered ticket stays inside each peer process.
    for transport in ('datagram', 'stream'):
        yield 'XX', transport, 'basic', basic
        yield 'IK', transport, 'xx-resumption', resume
        yield 'IK', transport, 'basic', basic
    yield 'XX', 'datagram', 'shared-psk', lambda h: handshake_auth(h, 'psk')
    yield 'IK', 'datagram', 'shared-psk', lambda h: handshake_auth(h, 'psk')
    yield 'XX', 'datagram', 'legacy-any-peer-payload', lambda h: handshake_auth(h, '', legacy=True)
    for pattern in ('XX', 'IK'):
        if suite == 0x22:
            yield pattern, 'datagram', 'password-policy', lambda h: h.start(0, auth='password', want='policy')
        else:
            yield pattern, 'datagram', 'password', lambda h: handshake_auth(h, 'password')
            yield pattern, 'datagram', 'wrong-password', lambda h: mismatch(
                h, client={'auth': 'password'}, server={'auth': 'wrong-password'})
        yield pattern, 'datagram', 'wrong-context', lambda h: mismatch(
            h, server={'context': 'other-context'}, fail_at=1 if h.pattern == 'IK' else 2)
        yield pattern, 'datagram', 'wrong-psk', lambda h: mismatch(
            h, client={'auth': 'psk'}, server={'auth': 'wrong-psk'})
        yield pattern, 'datagram', 'psk-mode-mismatch', lambda h: mismatch(h, client={'auth': 'psk'})
        yield pattern, 'datagram', 'server-only-psk', lambda h: mismatch(h, server={'auth': 'psk'})
        yield pattern, 'datagram', 'wire-version-reject', lambda h: bad_header(h, 0x20 if h.pattern == 'XX' else 0x21)
        yield pattern, 'datagram', 'wire-mode-reject', lambda h: bad_header(h, 0x3f)
        yield pattern, 'datagram', 'wire-suite-reject', lambda h: bad_header(
            h, 0x30 if h.pattern == 'XX' else 0x31, suite_byte=0x27)
        for flight in range(1, 5 if pattern == 'XX' else 3):
            yield pattern, 'datagram', f'flight-{flight}-field-cuts', lambda h, f=flight: cut_handshake(h, f)
    yield 'XX', 'datagram', 'client-verifier-rejects', lambda h: mismatch(h, client={'policy': 'reject'}, calls=1)
    yield 'XX', 'datagram', 'client-verifier-cancel', lambda h: mismatch(
        h, client={'policy': 'cancel'}, calls=1, error='canceled')
    yield 'XX', 'datagram', 'server-verifier-rejects', lambda h: mismatch(
        h, client={'policy': 'any'}, server={'policy': 'reject'}, fail_at=3)
    yield 'XX', 'datagram', 'server-rejects-legacy-payload', lambda h: mismatch(h, client={'policy': 'any'}, fail_at=3)
    yield 'XX', 'datagram', 'block3a-retry', lambda h: xx_gate(h, failures=2, fatal=False)
    yield 'XX', 'datagram', 'block3a-terminal', lambda h: xx_gate(h, failures=3, fatal=True)
    yield 'XX', 'datagram', 'block3b-terminal', lambda h: xx_gate(h, failures=1, fatal=True)
    yield 'XX', 'datagram', 'required-resolver-rejects-xx', lambda h: mismatch(
        h, server={'auth': 'required'}, fail_at=1)
    yield 'XX', 'datagram', 'optional-resolver-allows-xx', lambda h: h.connect(server={'auth': 'optional-empty'})
    yield 'IK', 'datagram', 'wrong-responder-pin', lambda h: mismatch(h, client={'policy': 'wrong-pin'}, fail_at=1)
    yield 'IK', 'datagram', 'wrong-initiator-pin', lambda h: mismatch(h, server={'policy': 'wrong-pin'}, fail_at=1)
    yield 'IK', 'datagram', 'server-verifier-rejects', lambda h: mismatch(h, server={'policy': 'reject'}, fail_at=1, calls=1)
    yield 'IK', 'datagram', 'hint-1024', lambda h: resolver_case(h, 'required', succeeds=True, hint=1024)
    yield 'IK', 'datagram', 'hint-1025', lambda h: h.start(0, auth='resume', hint=1025, want='invalid-input')
    if len(PROFILES[suite][2]) == 2:
        yield 'IK', 'datagram', 'short-second-pq-contribution', lambda h: omit_ik_layer(h, with_tag=False)
        yield 'IK', 'datagram', 'short-second-pq-envelope', lambda h: omit_ik_layer(h, with_tag=True)
    for auth in ('required', 'optional', 'required-into', 'optional-into', 'required-empty',
                 'missing', 'missing-into', 'lookup-error', 'error-into', 'optional-empty',
                 'unusable', 'destroyed', 'cancel'):
        yield 'IK', 'datagram', f'resolver-{auth}', lambda h, a=auth: resolver_case(
            h, a, succeeds=a in ('required', 'optional', 'required-into', 'optional-into'))
    yield 'IK', 'datagram', 'resolver-optional-empty-nopsk', lambda h: resolver_case(
        h, 'optional-empty', use_key=False, succeeds=True)
    for value in (-1, 129):
        yield 'IK', 'datagram', f'reject-window-{value}', lambda h, v=value: [
            h.start(side, window=v, want='invalid-input') for side in (0, 1)]
    yield 'XX', 'datagram', 'reject-unset-policy', lambda h: [h.start(side, policy='unset', want='invalid-input') for side in (0, 1)]
    for masked in (False, True):
        for window in (0, 1, 4, 128):
            yield 'IK', 'datagram', f'replay-window-{window}-mask-{int(masked)}', lambda h, w=window, m=masked: datagram_replay(h, w, m)
    yield 'IK', 'datagram', 'datagram-bounds-and-mode', datagram_bounds
    yield 'IK', 'datagram', 'segment-boundary', datagram_segment
    yield 'IK', 'datagram', 'bilateral-epoch-wrap', alternate_ratchets
    yield 'IK', 'datagram', 'simultaneous-ratchet', lambda h: simultaneous_ratchets(h, late=False)
    yield 'IK', 'datagram', 'late-simultaneous-ratchet', lambda h: simultaneous_ratchets(h, late=True)
    yield 'IK', 'datagram', 'previous-epoch-grace', previous_epoch_grace
    yield 'IK', 'stream', 'segment-boundary', stream_segment
    yield 'IK', 'stream', 'explicit-rekey-and-idempotence', stream_rekey
    yield 'IK', 'stream', 'stream-chunk-bounds-and-mode', stream_bounds
    yield 'IK', 'stream', 'receiver-frame-bound', stream_reader_limits
    yield 'IK', 'stream', 'stream-cut-prefixes', stream_cuts
    yield 'IK', 'stream', 'local-stream-lifetime', stream_unbound_contract
    yield 'IK', 'stream', 'verify-end-discards-buffered-data', stream_verify_end
    for case in ('bad-aad', 'stall', 'error'):
        yield 'IK', 'stream', f'stream-{case}', lambda h, c=case: stream_failure(h, c)


def run(initiator, responder):
    cases = []
    with tempfile.TemporaryDirectory(prefix='cascade-peers-') as tmp:
        fixture = str(Path(tmp) / 'psk')
        subprocess.run([initiator, 'provision', fixture], stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, check=True, timeout=10)
        peers = []
        try:
            for binary, role in ((initiator, 'initiator'), (responder, 'responder')):
                peers.append(Peer(binary, role, fixture))
            settings = [peer.call('build') for peer in peers]
            for item in settings:
                if (item.pop('status', None) != 'ok' or item.keys() != {'go', 'os', 'arch', 'purego', 'fips'}
                        or item['fips'] is not False or type(item['purego']) is not bool):
                    raise RuntimeError('unexpected peer build configuration')
            for suite in PROFILES:
                identities = [peer.call('identity', id=suite) for peer in peers]
                public = tuple(wire(answer, 'public') for answer in identities)
                expected_size = 2 + PROFILES[suite][0] + sum(PROFILES[suite][1])
                if any(answer.get('status') != 'ok' or answer.get('identity_roundtrip') is not True
                       for answer in identities) or not all(
                        len(key) == expected_size and key[:2] == bytes((0x38, suite)) for key in public):
                    raise RuntimeError(f'{hex(suite)}: invalid peer identity response')
                for pattern, transport, scenario, exercise in scenarios(suite):
                    h = History(peers, public, suite, pattern, transport, scenario)
                    try:
                        if scenario == 'basic':
                            for peer, identity in zip(peers, identities, strict=True):
                                h.check('identity-roundtrip', {'match': True},
                                        {'match': identity['identity_roundtrip']}, peer=peer.role)
                        exercise(h)
                    except Mismatch:
                        print(f'{hex(suite)} {pattern} {transport} {scenario}: '
                              f'{h.row["observed"][-1]} != {h.row["expected"][-1]}', file=sys.stderr)
                    else:
                        h.row['passed'] = True
                    cases.append(h.row)
        finally:
            for peer in peers:
                peer.close()
    return cases, settings


def write_cases(path, cases, settings):
    with path.open('w', encoding='utf-8') as out:
        json.dump({'cases': cases, 'peers': settings}, out, sort_keys=True, separators=(',', ':'))
        out.write('\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--initiator', required=True, type=Path)
    parser.add_argument('--responder', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    try:
        cases, settings = run(str(args.initiator.resolve()), str(args.responder.resolve()))
    except (OSError, subprocess.SubprocessError, RuntimeError) as exc:
        # Process exceptions can embed absolute command lines. Keep those and
        # all peer stderr out of the public report.
        detail = str(exc) if type(exc) is RuntimeError else type(exc).__name__
        print(f'Cascade peer matrix could not complete: {detail}', file=sys.stderr)
        return 1
    write_cases(args.out, cases, settings)
    passed = sum(row['passed'] for row in cases)
    print(f'Cascade peer matrix: {passed}/{len(cases)} histories passed')
    return int(passed != len(cases))


if __name__ == '__main__':
    sys.exit(main())
