"""Two-stage Cascade paths in the archived XX and resumed IK exchanges."""

from check_protocol_traces import compare, read_traces
from protocol_overlay import ROOT, instrument, mark_sites, replace_once, run_overlay

SUITES = (0x21, 0x22, 0x26)
ROLES = ('Initiator', 'Responder')

# Keep the concrete order independent of both CryptoVerif reductions. The
# observer on mixKey itself records an extract for every DH or PQ contribution.
XX = {
    'cascade/handshake_xx.go': {
        'err = h.st.mixKey(s0.cpaceISK[:])': '"mix isk"',
        'err = h.st.mixDH(s0.dhEE)': '"mix ee"',
        'if err := mixPQSS(&h.st, ssE); err != nil {': '"ephemeral PQ"',
        'err = h.st.mixKey(h.kSym[:])': '"mix sym"',
        'if !verifyConfirmTag(pt[len(pt)-confirmTagSize:], &wantConfirmR) {': '"verify r1"',
    },
    'cascade/handshake_xx_f34.go': {
        'if err := h.st.mixDH(dhES); err != nil {': '"mix es"',
        'if err := stTmp.mixDH(dhES); err != nil {': '"mix es"',
        'if err := h.st.mixDH(dhEE); err != nil {': '"mix ee"',
        'if err := stTmp.mixDH(dhEE); err != nil {': '"mix ee"',
        'return mixPQSS(&h.st, ssSR)': '"responder PQ"',
        'return mixPQSS(stTmp, ssSR)': '"responder PQ"',
        'if err := h.st.mixDH(dhSE); err != nil {': '"mix se"',
        'if err := mixPQSS(&h.st, ssSI); err != nil {': '"initiator PQ"',
        'if len(pt) < pkSize+confirmTagSize || !verifyConfirmTag(pt[pkSize:pkSize+confirmTagSize], wantConfirmI) {': '"verify i1"',
        'if len(pt) != ctLen+confirmTagSize || !verifyConfirmTag(pt[ctLen:], &wantConfirmR2) {': '"verify r2"',
    },
}


def bracket_exchange(src: str) -> str:
    # A flight is sent by the initiator on even steps (step 0 is flight 1).
    peers = 'cli, srv := w.newPeers()'
    src = replace_once(src, peers, '''pattern := "xx"
    if w.psk != nil { pattern = "ik" }
    println("PQC32:begin", w.peers.suite.ID(), pattern)
    ''' + peers)
    for call, direction in [('f := mustCascadeFlight(w.t, cli, []byte(plain))', 'send'),
                            ('mustCascadeRead(w.t, srv, f, plain)', 'receive')]:
        src = replace_once(src, call, f'println("PQC32:op", "flight", step, "{direction}")\n' + call)
    done = 'i, r := w.finish(&got, cli, srv)'
    src = replace_once(src, done, done + '''
    println("PQC32:op", "finish", i.PeerConfirmed(), r.PeerConfirmed())''')
    for anchor in ('event, got, err := recv.Open(archived, wireAAD)',
                   'got, err := readWireStream(func(r io.Reader, aad []byte) (wireStreamReader, error) {'):
        src = replace_once(src, anchor, 'if w.direction == 0 { println("PQC32:op", "before", recv.PeerConfirmed()) }\n' + anchor)
    return replace_once(src, 'return got, r', '''println("PQC32:op", "traffic", r.PeerConfirmed())
    println("PQC32:end")
    return got, r''')


def observed_handshake_sources() -> dict[str, str]:
    shared = ('crypto', 'protocol_gen', 'handshake_ik', 'handshake_ik_f2', 'handshake')
    sources = {}
    for stem in shared:
        path = f'cascade/{stem}.go'
        sources[path] = instrument(path, (ROOT / path).read_text())
    gen = 'cascade/protocol_gen.go'
    sources[gen] = mark_sites(gen, sources[gen], {
        '_, _ = h.Write([]byte(domainPQSH0))': '"init", domainPQSH0, len(ikResponderStaticRaw) != 0',
        'if err := hkdfExtractInto(st.h[:], []byte(domainPQSCK0), &st.ck); err != nil {': '"ck0", domainPQSCK0',
    }, 'PQC32:op')
    for path, hooks in XX.items():
        sources[path] = mark_sites(path, (ROOT / path).read_text(), hooks, 'PQC32:op')
    session = 'cascade/session.go'
    sources[session] = mark_sites(session, (ROOT / session).read_text(), {
        's.peerConfirmed = true': '"peer confirmation", s.initiator',
    }, 'PQC32:op')
    harness = 'suites/wire_cascade_test.go'
    sources[harness] = bracket_exchange((ROOT / harness).read_text())
    return sources


def capture() -> dict[str, list[list[str]]]:
    sources = observed_handshake_sources()
    lines = run_overlay(sources, 'scripts/testdata/protocol/cv_handshake_test.go', 'TestCVHandshakeTrace')
    return read_traces(lines)


def schedule(pattern: str, cpace: bool, *, kem_stages: tuple[str, ...] = ()) -> list[str]:
    """Full concrete schedule, including operations absent from the model."""
    initial = ['init cascade.v3.h0 ' + str(pattern == 'ik').lower(), 'ck0 cascade.v3.ck0']
    events = initial.copy()
    second_pq = len(kem_stages) == 2

    def kem(op: str, only: int | None = None) -> None:
        for index, name in enumerate(kem_stages):
            if only is None or index == only:
                events.append(f'kem {op} {index} {name}')

    def digest(label: str) -> None:
        events.append(f'hash {label} cascade.v3.h')

    def derive(label: str) -> None:
        events.append(f'derive {pattern}.{label} cascade.v3.k')

    def confirm(role: str) -> None:
        events.append(f'confirm {role} cascade.v3.confirm')

    def mix(label: str) -> None:
        events.extend(['mix ' + label, 'extract'])

    def pq(kind: str) -> None:
        events.append(kind + ' PQ')
        mix('PQ 0')
        if second_pq:
            mix('PQ 1')

    def xx(step: int, send: bool) -> None:
        op = 'seal' if send else 'open'
        if step == 0:
            if send:
                kem('ephemeral-key')
            digest('xx.f1')
        elif step == 1:
            kem('seal' if send else 'open-ephemeral')
            digest('xx.f2a')
            digest('mode')
            mix('isk' if cpace else 'ee')
            pq('ephemeral')
            mix('sym')
            derive('f2')
            confirm('r1')
            events.append(op)
            if not send:
                events.append('verify r1')
            digest('xx.f2c')
        elif step == 2:
            derive('f3a')
            if send:
                kem('seal')
            events.append(op)
            digest('xx.f3a')
            if not send:
                kem('open-static')
            mix('es')
            if cpace:
                mix('ee')
            pq('responder')
            if not send:
                confirm('i1')
            derive('f3b')
            if send:
                confirm('i1')
            events.append(op)
            if not send:
                events.append('verify i1')
            digest('xx.f3b')
        else:
            if send:
                kem('seal')
            confirm('r2')
            derive('f4')
            events.append(op)
            if not send:
                events.append('verify r2')
            digest('xx.f4')
            if not send:
                kem('open-static')
            mix('se')
            pq('initiator')

    def ik(step: int, send: bool) -> None:
        if step == 0:
            if send:
                kem('ephemeral-key')
            digest('ik.f1a')
            mix('es')
            derive('f1o')
            if send:
                kem('seal', 0)
            else:
                events.append('open')
            digest('ik.f1b')
            if not send:
                kem('open-static', 0)
            mix('static 0')
            if second_pq:
                derive('f1s1')
                if send:
                    kem('seal', 1)
                else:
                    events.append('open')
                digest('ik.f1b2')
                if not send:
                    kem('open-static', 1)
                mix('static 1')
            derive('f1i')
            events.extend(['seal'] * (3 if second_pq else 2) if send else ['open'])
            digest('ik.f1c')
        else:
            if send:
                kem('seal')
                kem('seal')
            else:
                kem('open-ephemeral')
            digest('ik.f2a')
            digest('mode')
            if cpace:
                mix('isk')
            mix('ee')
            mix('se')
            pq('ephemeral')
            mix('sym')
            derive('f2pre')
            if not send:
                events.append('open')
                kem('open-static')
            pq('static')
            digest('ik.f2s')
            confirm('r1')
            derive('f2post')
            events.extend(['seal', 'seal'] if send else ['open', 'verify r1'])
            digest('ik.f2c')

    flights = 4 if pattern == 'xx' else 2
    for step in range(flights):
        for direction in ('send', 'receive'):
            events.append(f'flight {step} {direction}')
            if step == 0 and direction == 'receive':
                events.extend(initial)
            (xx if pattern == 'xx' else ik)(step, direction == 'send')
            if step == flights - 1:
                events.append('split cascade.v3.tr.i2r cascade.v3.tr.r2i')
    events.extend(['finish true false', 'before false', 'peer confirmation false', 'traffic true'])
    return events


def project(events: list[str], pattern: str, suite: int, library: str = 'pq') -> dict[str, list[str]]:
    compare(f'{suite:02x} {pattern}', events, schedule(pattern, suite != 0x22))
    roles = {name: [] for name in ROLES}
    keys = []
    for event in events:
        if event.startswith('flight '):
            _, step, direction = event.split()
            role = ROLES[int(step) % 2 ^ int(direction == 'receive')]
            out = roles[role]
        elif event.startswith('derive '):
            label = event.split()[1].split('.')[1]
            keys.append(label)
        elif event in ('seal', 'open'):
            label = keys.pop()
            # IK outer F1 and inner F2 are not modeled.
            if label not in ('f1o', 'f2post'):
                out.append(f'{event}:{label}')
        elif pattern == 'ik' and library == 'default':
            if event == 'mix es':
                out.append('mix:sr')
            elif event == 'mix ee':
                out.append('mix:e')
            elif event == 'mix se':
                out.append('mix:se')
            elif event.startswith('split '):
                out.append('split')
            elif event == 'finish true false':
                roles['Initiator'].append('accept')
                roles['Responder'].append('finish')
            elif event == 'peer confirmation false':
                roles['Responder'].append('confirmed')
        elif event == 'mix static 0':
            out.append('mix:sr')
        elif event.endswith(' PQ'):
            kind = {'ephemeral PQ': 'e', 'static PQ': 'si', 'initiator PQ': 'si', 'responder PQ': 'sr'}
            out.append('mix:' + kind[event])
        elif event.startswith('split '):
            out.append('split')
        elif event == 'finish true false':
            roles['Initiator'].append('accept')
            roles['Responder'].append('finish')
        elif event == 'peer confirmation false':
            roles['Responder'].append('confirmed')
    if keys:
        raise ValueError('unconsumed handshake key')
    return roles
