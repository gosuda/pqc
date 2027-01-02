"""Check the public operation trace of masked Go datagrams across a KEM ratchet."""

import re
from collections.abc import Sequence
from dataclasses import dataclass

from protocol_overlay import ROOT, mark_sites, replace_once, run_overlay

CHECKS = [
    'split_ep0_transcript_and_direction_bindings',
    'split_ep1_ratchet_transcript_and_direction_bindings',
    'hp_i2r', 'hp_r2i', 'ratchet_0', 'ratchet_hp_i2r', 'ratchet_hp_r2i', 'ratchet_root',
    'ratchet_encapsulation_and_decapsulation',
    'plain_header_aad_and_ciphertext_tail_sample',
    'candidate_authentication_before_replay_commit',
    'invalid_aad_no_promotion_or_consumption',
    'pending_rotation_on_first_authenticated_packet',
    'duplicate_rejected_before_aead_including_previous_epoch',
    'delayed_packet_accepted_until_previous_epoch_eviction',
]

PROTOCOL = 'cascade/protocol_gen.go'
SESSION = 'cascade/session.go'
EPOCH = 'cascade/epoch.go'
RATCHET = 'cascade/ratchet.go'
REPLAY = 'cascade/replay.go'
SPLIT_CALLS = {
    'if err := hkdfExpandDomains(st.ck[:], st.h[:], outputs); err != nil {': 'split_ep0',
    'if err := hkdfExpandDomains(rk[:], hr[:], outputs); err != nil {': 'split_ep1',
}


def direction_bindings(keys: str) -> str:
    # Compare pointers, not key contents. Both the data chain and header key
    # must come from the same directional output.
    return ''.join(
        f', {side}Chain == &{keys}.c{direction} && {side}HP == &{keys}.kHP{direction}'
        for side in ('send', 'recv') for direction in ('I2R', 'R2I')
    )


# Each print precedes one active Go statement. Values are public domains,
# epochs, sent/authenticated sequence numbers, frame IDs and branch metadata.
HOOKS = {
    PROTOCOL: {
        **{call: f'"{name}", len(outputs)' for call, name in SPLIT_CALLS.items()},
        'hr := computeRatchetHash(in)': '"ratchet_hash", in.RatchetID, in.NewEpoch, domainPQSRatchetH',
        'rk, err := deriveRatchetRK(rRoot, in.DHRaw, in.PQSS)': '"ratchet_extract", len(in.PQSS)',
    },
    SESSION: {
        'sRecv.rRoot = p.keys.rRoot': '"initial_bind", p.initiator, p.headerMask' + direction_bindings('p.keys'),
        'aad := buildDatagramAAD(pktEpoch, &plainHdr, userAAD)': '"aad", pktEpoch, len(plainHdr)',
        'out, err := s.send.seg.seal(dst, inner, aad, pktSeq%segSizeCore)': '"seal", pktEpoch, pktSeq, frameType',
        'maskDatagramHeader(out[origLen:origLen+datagramHeaderSize], ctAndTag[len(ctAndTag)-16:], s.send.hpBlock)':
            '"mask", pktEpoch, pktSeq',
        'cipher.NewCTR(hpBlock, sample).XORKeyStream(mask[:], zero[:])': '"mask_shape", len(hdr), len(sample)',
        'return s.dispatchAuthenticatedFrameLocked(dst, m, frameType, payload)':
            '"frame", m.epoch, m.pktSeq, frameType, m.kind',
        'm.slot.applyAuthenticatedStep(slotStep, m.pktSeq)': '"commit", m.epoch, m.pktSeq, m.kind',
        's.recv.prevSlot.destroy()': '"evict", s.recv.prevSlot.core.Epoch',
    },
    EPOCH: {
        'st.hpBlock = blk': '"send_ready", st.epoch, st.seq, blk != nil',
        'sl.hpBlock = blk': '"recv_ready", sl.core.Epoch, blk != nil',
        'plainHdr := sl.unmaskHeader(packet[:datagramHeaderSize], sample, headerMask)':
            '"unmask", sl.core.Epoch, datagramHeaderSize, len(sample), headerMask',
        'cipher.NewCTR(sl.hpBlock, sample).XORKeyStream(mask[:], zero[:])': '"unmask_ctr"',
        'aad := buildDatagramAAD(sl.core.Epoch, &plainHdr, userAAD)': '"aad", sl.core.Epoch, len(plainHdr)',
        'pt, err := cand.open(nil, ctAndTag, aad, pktSeq%segSizeCore)': '"open", sl.core.Epoch',
        'return pt, pktSeq, true': '"authenticated", sl.core.Epoch, pktSeq',
        'sl.replay.mark(pktSeq)': '"mark_epoch", sl.core.Epoch',
    },
    REPLAY: {
        'func (w *replayWindow) check(counter uint64) bool {': '"replay_check"',
        'func (w *replayWindow) mark(counter uint64) {': '"replay_mark", counter',
    },
    RATCHET: {
        'shared, c, e := st.Encapsulate(pks[i])': '"encaps", i',
        'shared, err := sks[i].Decapsulate(ctR[off:end])': '"decaps", i',
        'func (s *Session) applyInitiatorRatchetCommitLocked(step pqsSessionStep, newEpoch uint32, keys *ratchetStepKeys) error {':
            '"apply", newEpoch, s.initiator',
        'm.slot.applyAuthenticatedStep(slotStep, m.pktSeq)': '"commit", m.epoch, m.pktSeq, m.kind',
    },
}

# Record completed transition state only after both the slot and core update.
RATCHET_TRANSITIONS = {
    '\ts.recv.rRoot = keys.rRootNext\n'
    '\ts.recv.pendingSendActive = true\n'
    '\ts.recv.pendingSendEpoch = newEpoch\n'
    '\ts.recv.pendingSendChain = *sendChain\n'
    '\ts.recv.pendingSendHPKey = *sendHP\n'
    '\ts.recv.core = step.Next\n':
        '"install", newEpoch, s.initiator, s.recv.core.HasPendingRecvEpoch, s.recv.core.PendingRecvEpoch'
        + direction_bindings('keys'),
    '\ts.recv.outbound.destroy()\n'
    '\ts.recv.rRoot = keys.rRootNext\n'
    '\ts.recv.core = step.Next\n':
        '"apply_done", s.recv.core.PendingRecvEpoch, s.initiator' + direction_bindings('keys'),
    '\ts.recv.prevSlot.destroy()\n'
    '\ts.recv.prevSlot = s.recv.curSlot\n'
    '\ts.recv.curSlot = s.recv.pendingSlot\n'
    '\ts.recv.pendingSlot = epochSlot{}\n'
    '\ts.recv.core = promStep.Next\n':
        '"promote", s.recv.curSlot.core.Epoch, s.recv.prevSlot.core.Epoch, s.initiator, '
        's.recv.core.CurEpoch, s.recv.core.HasPendingRecvEpoch',
}


# Operand anchors distinguish compatible but incorrect bindings, such as a
# direction swap applied at both peers. Runtime records check the control flow.
BINDINGS = {
    PROTOCOL: (
        '''{domainPQSTransportI2R, sk.cI2R[:]},
            {domainPQSTransportR2I, sk.cR2I[:]},
            {domainPQSHPI2R, sk.kHPI2R[:]},
            {domainPQSHPR2I, sk.kHPR2I[:]},
            {domainPQSRatchet0, sk.rRoot[:]},''',
        '''{domainPQSRatchetCI2R, out.cI2R[:]},
            {domainPQSRatchetCR2I, out.cR2I[:]},
            {domainPQSRatchetHPI2R, out.kHPI2R[:]},
            {domainPQSRatchetHPR2I, out.kHPR2I[:]},
            {domainPQSRatchetRoot, out.rRootNext[:]},''',
        '''info = append(info, out.domain...)
            info = append(info, suffix...)
            if err := hkdfExpandInto(prk, info, out.dst); err != nil {''',
        '''binary.BigEndian.PutUint32(meta[0:4], in.RatchetID)
            binary.BigEndian.PutUint32(meta[4:8], in.NewEpoch)
            _, _ = h.Write(meta[:])
            _, _ = h.Write(in.ER)
            _, _ = h.Write(in.EKR)
            _, _ = h.Write(in.ER2)
            _, _ = h.Write(in.CTR)''',
        'dhHash = sha512.Sum512(dhRaw)',
        'if err := hkdfExtractInto(dhHash[:], rRoot[:], &rk); err != nil {',
        '''for _, ss := range pqss {
            if err := hkdfExtractInto(ss, rk[:], &rk); err != nil {''',
        'if err = hkdfExpandDomains(chain[:], segBuf[:], outputs); err != nil {',
    ),
    'cascade/handshake_xx_f34.go': ('sk, err := h.st.splitTransportKeys()', 'h.split = sk'),
    'cascade/handshake.go': ('keys:           &h.split,', 'initiator:      h.core.Initiator,'),
    SESSION: (
        '''sendChain, recvChain := &p.keys.cI2R, &p.keys.cR2I
            sendHP, recvHP := &p.keys.kHPI2R, &p.keys.kHPR2I
            if !p.initiator {
            sendChain, recvChain = &p.keys.cR2I, &p.keys.cI2R
            sendHP, recvHP = &p.keys.kHPR2I, &p.keys.kHPI2R''',
        'suite: p.suite, epoch: 0, chain0: sendChain, hpKey: sendHP, headerMask: p.headerMask,',
        'suite: p.suite, epoch: 0, chain0: recvChain, hpKey: recvHP,',
        '''pktEpoch := s.send.core.SendEpoch
            pktSeq := s.send.core.SendSeq''',
        '''plainHdr[0] = byte(pktEpoch&0x03) << 6
            binary.BigEndian.PutUint64(plainHdr[1:datagramHeaderSize], pktSeq)''',
        'inner[0] = frameType',
        '''dst = append(dst, plainHdr[:]...)
            ctStart := len(dst)''',
        'ctAndTag := out[ctStart:]',
        'hdr[i] ^= mask[i]',
        '''binary.BigEndian.PutUint32(epBuf[:], epoch)
            aad = append(aad, epBuf[:]...)
            aad = append(aad, plainHdr[:]...)
            return appendLP64(aad, userAAD)''',
        'if !isValidDatagramFrame(frameType, payload) {',
    ),
    EPOCH: (
        'plain[i] ^= mask[i]',
        'if err := st.seg.init(in.suite, &segKey, &baseIV); err != nil {',
        'if err := sl.curSeg.init(in.suite, &segKey, &baseIV); err != nil {',
        '''ctAndTag := packet[datagramHeaderSize:]
            sample := ctAndTag[len(ctAndTag)-16:]''',
        'pktSeq = binary.BigEndian.Uint64(plainHdr[1:datagramHeaderSize])',
        'if !isValidCandidateSegCore(sl.core, pktSeg) || !sl.replay.check(pktSeq) {',
        'cand, candOK := sl.candidateCipher(s, pktSeg)',
    ),
    RATCHET: (
        'ctR, ssR, err := s.encapsRatchetPQ(s.recv.inbound.ekrStages)',
        'ssR, err := decapsRatchetPQ(s.suite, s.recv.outbound.pqSKs, rf.ctR)',
        'suite: s.suite, epoch: newEpoch, chain0: sendChain, hpKey: sendHP, headerMask: s.headerMask,',
        '''suite: s.suite, epoch: s.recv.pendingSendEpoch,
            chain0: &s.recv.pendingSendChain, hpKey: &s.recv.pendingSendHPKey, headerMask: s.headerMask,''',
    ),
}

EPOCH_INPUTS = (
    'segKey, baseIV, nextChain, err := deriveSegmentMaterial(in.chain0, 0, in.suite.ivLen())',
    'blk, err = aes.NewCipher(in.hpKey[:])',
)
RATCHET_DIRECTION = (
    '''sendChain, recvChain := &keys.cI2R, &keys.cR2I
        sendHP, recvHP := &keys.kHPI2R, &keys.kHPR2I
        if !s.initiator {
        sendChain, recvChain = &keys.cR2I, &keys.cI2R
        sendHP, recvHP = &keys.kHPR2I, &keys.kHPI2R''',
    'suite: s.suite, epoch: newEpoch, chain0: recvChain, hpKey: recvHP,',
)
SCOPED_BINDINGS = {
    EPOCH: {
        'func (st *sendState) initEpoch(in sendEpochInit) error {': EPOCH_INPUTS,
        'func (sl *epochSlot) init(in epochSlotInit) error {': EPOCH_INPUTS,
    },
    RATCHET: {
        'func (s *Session) computeRatchetRespPayloadLocked(newEpoch uint32) (ratchetStepKeys, []byte, error) {': (
            '''keys, err := computeRatchetKeys(&s.recv.rRoot, ratchetKeyInput{
                RatchetID: s.recv.inbound.ratchetID,
                NewEpoch:  newEpoch,
                ER:        s.recv.inbound.erBytes,
                EKR:       s.recv.inbound.ekrBytes,
                ER2:       er2,
                CTR:       ctR,
                DHRaw:     dhRaw,
                PQSS:      ssR,
                })''',
        ),
        'func (s *Session) deriveAndVerifyRatchetRespLocked(rf ratchetRespFields) (ratchetStepKeys, bool) {': (
            '''keys, err := computeRatchetKeys(&s.recv.rRoot, ratchetKeyInput{
                RatchetID: rf.ratchetID,
                NewEpoch:  rf.newEpoch,
                ER:        s.recv.outbound.erBytes,
                EKR:       s.recv.outbound.ekrBytes,
                ER2:       rf.er2,
                CTR:       rf.ctR,
                DHRaw:     dhRaw,
                PQSS:      ssR,
                })''',
        ),
        'func (s *Session) applyInitiatorRatchetCommitLocked(step pqsSessionStep, newEpoch uint32, keys *ratchetStepKeys) error {':
            RATCHET_DIRECTION,
        'func (s *Session) installResponderPendingEpochLocked(step pqsSessionStep, newEpoch uint32, keys *ratchetStepKeys) error {':
            RATCHET_DIRECTION,
    },
}

GO_LEXICAL = re.compile(
    r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|`[^`]*`|//[^\n]*|/\*.*?\*/', re.DOTALL
)


def active_lines(src: str) -> str:
    def keep_literal(match: re.Match[str]) -> str:
        token = match[0]
        if token.startswith('/'):
            return ' ' + '\n' * token.count('\n')
        return token.replace('\n', r'\n')

    lines = GO_LEXICAL.sub(keep_literal, src).splitlines()
    return '\n' + '\n'.join(line.strip() for line in lines if line.strip()) + '\n'


def unique_site(path: str, active: str, site: str) -> int:
    block = active_lines(site)
    start = active.find(block)
    if start < 0 or active.find(block, start + 1) >= 0:
        raise ValueError(f'{path}: expected a unique active datagram trace site: {site.splitlines()[0].strip()}')
    return start


def instrument(path: str, src: str) -> str:
    active = active_lines(src)
    hooks = HOOKS.get(path, {})
    transitions = RATCHET_TRANSITIONS if path == RATCHET else {}
    for site in (*hooks, *BINDINGS.get(path, ()), *transitions):
        unique_site(path, active, site)
    for signature, sites in SCOPED_BINDINGS.get(path, {}).items():
        start = unique_site(path, active, signature)
        end = active.find('\nfunc ', start + 1)
        body = active[start:] if end < 0 else active[start:end + 1]
        for site in sites:
            unique_site(path, body, site)
    for site, event in transitions.items():
        src = replace_once(src, site, site + f'\tprintln("PQC33H:op", {event})\n')
    if hooks:
        src = mark_sites(path, src, hooks, 'PQC33H:op')
    if path == PROTOCOL:
        for call in SPLIT_CALLS:
            site = f'\t{call}\n'
            src = replace_once(src, site, '\tfor _, traceOutput := range outputs {\n'
                               '\t\tprintln("PQC33H:op", "domain", traceOutput.domain)\n\t}\n' + site)
    return src


SUITES = (0x21, 0x22, 0x26)
SUITE_NAMES = {str(suite): suite for suite in SUITES}
DIRECTIONS = ('i2r', 'r2i')
SPLIT0 = ['split_ep0 7', 'domain cascade.v3.tr.i2r', 'domain cascade.v3.tr.r2i',
          'domain cascade.v3.hp.i2r', 'domain cascade.v3.hp.r2i', 'domain cascade.v3.ratchet.0',
          'domain cascade.v3.psk.next', 'domain cascade.v3.psk.id']
SPLIT1 = ['split_ep1 5', 'domain cascade.v3.r.c.i2r', 'domain cascade.v3.r.c.r2i',
          'domain cascade.v3.r.hp.i2r', 'domain cascade.v3.r.hp.r2i', 'domain cascade.v3.r.root']
COMMON = frozenset(('aad', 'seal', 'mask', 'unmask', 'open', 'commit'))


@dataclass(frozen=True)
class Miss:
    epoch: int


Stage = tuple[str, str, Sequence[str | Miss]]
Sections = dict[tuple[int, str, str], list[str]]
DatagramTraces = dict[int, dict[str, dict[str, list[str]]]]


def sealed(epoch: int, seq: int, frame: int = 1) -> list[str]:
    return [f'aad {epoch} 9', f'seal {epoch} {seq} {frame}', f'mask {epoch} {seq}', 'mask_shape 9 16']


def unmasked(epoch: int) -> list[str]:
    return [f'unmask {epoch} 9 16 true', 'unmask_ctr']


def attempted(epoch: int) -> list[str]:
    return unmasked(epoch) + ['replay_check', f'aad {epoch} 9', f'open {epoch}']


def authenticated(epoch: int, seq: int, slot: int, frame: int = 1) -> list[str]:
    return attempted(epoch) + [f'authenticated {epoch} {seq}', f'frame {epoch} {seq} {frame} {slot}']


def committed(epoch: int, seq: int, slot: int) -> list[str]:
    return [f'commit {epoch} {seq} {slot}', f'mark_epoch {epoch}', f'replay_mark {seq}']


def opened(epoch: int, seq: int, slot: int, frame: int = 1) -> list[str]:
    return authenticated(epoch, seq, slot, frame) + committed(epoch, seq, slot)


def expected_stages() -> list[Stage]:
    stages: list[Stage] = [
        ('both', 'setup', [*SPLIT0, *SPLIT0, 'send_ready 0 0 true', 'initial_bind true true true false false true',
                           'recv_ready 0 true', 'send_ready 0 0 true', 'initial_bind false true false true true false',
                           'recv_ready 0 true']),
    ]
    for direction in DIRECTIONS:
        stages.extend([
            (direction, 'seal0', sealed(0, 0)),
            (direction, 'open0', opened(0, 0, 2)),
            (direction, 'duplicate0', unmasked(0) + ['replay_check']),
            (direction, 'hold0', sealed(0, 1)),
            (direction, 'hold_expired0', sealed(0, 2)),
        ])
    derived = ['ratchet_hash 1 1 cascade.v3.ratchet.h', 'ratchet_extract 1', *SPLIT1]
    stages.extend([
        ('i2r', 'ratchet_init', sealed(0, 3, 4) + opened(0, 3, 2, 4)),
        ('r2i', 'ratchet_resp', ['encaps 0'] + derived + sealed(0, 3, 5)
         + ['recv_ready 1 true', 'install 1 false true 1 false true true false']
         + authenticated(0, 3, 2, 5) + ['decaps 0'] + derived + committed(0, 3, 2)
         + ['apply 1 true', 'recv_ready 1 true', 'send_ready 1 0 true', 'apply_done 1 true true false false true']),
    ])
    for direction, receiver in (('i2r', 'false'), ('r2i', 'true')):
        stages.extend([
            (direction, 'seal1', sealed(1, 0)),
            (direction, 'bad_aad1', [*attempted(1), Miss(0)]),
        ])
        open1 = authenticated(1, 0, 1)
        if direction == 'i2r':
            stages.extend([
                ('r2i', 'still_seal0', sealed(0, 4)),
                ('r2i', 'still_open0', [Miss(1), *opened(0, 4, 2)]),
            ])
            open1 = open1 + ['send_ready 1 0 true']
        open1 = open1 + committed(1, 0, 1) + [f'promote 1 0 {receiver} 1 false']
        stages.extend([
            (direction, 'open1', open1),
            (direction, 'duplicate1', [*unmasked(1), 'replay_check', Miss(0)]),
        ])
    grace = [op for seq in range(1, 11) for op in sealed(1, seq) + opened(1, seq, 2)] + ['evict 0']
    old_duplicate = [Miss(1), *unmasked(0), 'replay_check']
    for direction in DIRECTIONS:
        stages.extend([
            (direction, 'replay_old0', old_duplicate),
            (direction, 'delayed0', [Miss(1), *opened(0, 1, 3)]),
            (direction, 'duplicate_delayed0', old_duplicate),
            (direction, 'grace', grace),
            (direction, 'expired0', [Miss(1)]),
        ])
    return stages


def read_sections(lines: list[str]) -> Sections:
    sections: Sections = {}
    current: list[str] | None = None
    for line in lines:
        if not line.startswith('PQC33H:'):
            continue  # go test's own status lines
        tag, *fields = line.split()
        if tag == 'PQC33H:begin' and len(fields) == 3 and current is None:
            sid, direction, stage = fields
            if sid not in SUITE_NAMES:
                raise ValueError('unexpected datagram trace suite')
            key = (SUITE_NAMES[sid], direction, stage)
            if key in sections:
                raise ValueError('duplicate datagram trace section')
            current = sections[key] = []
        elif tag == 'PQC33H:op' and fields and current is not None:
            current.append(' '.join(fields))
        elif tag == 'PQC33H:end' and not fields and current is not None:
            current = None
        else:
            raise ValueError('malformed datagram trace record')
    if current is not None:
        raise ValueError('unterminated datagram trace section')
    return sections


def matches(ops: list[str], expected: Sequence[str | Miss]) -> bool:
    cursor = 0
    for want in expected:
        if isinstance(want, str):
            if cursor == len(ops) or ops[cursor] != want:
                return False
            cursor += 1
            continue
        # A header unmasked with the wrong slot's key may pass the cheap
        # header, segment and replay gates. It must never authenticate.
        prefix = unmasked(want.epoch)
        if ops[cursor:cursor + len(prefix)] != prefix:
            return False
        cursor += len(prefix)
        if cursor < len(ops) and ops[cursor] == 'replay_check':
            cursor += 1
            if ops[cursor:cursor + 2] == [f'aad {want.epoch} 9', f'open {want.epoch}']:
                cursor += 2
    return cursor == len(ops)


def parse_datagram_trace(lines: list[str]) -> DatagramTraces:
    sections = read_sections(lines)
    stages = expected_stages()
    expected = [(suite, direction, stage) for suite in SUITES for direction, stage, _ in stages]
    if list(sections) != expected:
        raise ValueError('missing, unexpected or reordered datagram trace sections')
    traces: DatagramTraces = {suite: {direction: {} for direction in DIRECTIONS} for suite in SUITES}
    for suite in SUITES:
        for direction, stage, expected_ops in stages:
            ops = sections[suite, direction, stage]
            if not matches(ops, expected_ops):
                raise ValueError(f'datagram trace operation mismatch: suite {suite:#04x} {direction} {stage}')
            if stage in ('seal0', 'open0', 'seal1', 'open1'):
                names = (op.split(' ', 1)[0] for op in ops)
                traces[suite][direction]['O_' + stage] = [name for name in names if name in COMMON]
    return traces


def _capture_datagram_trace() -> list[str]:
    sources = {}
    for path in sorted(HOOKS.keys() | BINDINGS.keys()):
        try:
            src = (ROOT / path).read_text(encoding='utf-8')
        except FileNotFoundError:
            raise ValueError(f'{path}: missing datagram trace source') from None
        checked = instrument(path, src)
        if path in HOOKS:
            sources[path] = checked
    return run_overlay(sources, 'scripts/testdata/protocol/datagrams_test.go', 'TestCVHeaderTrace')


def datagram_traces() -> dict[int, dict[str, dict[str, list[str]]]]:
    return parse_datagram_trace(_capture_datagram_trace())
