"""Instrument selected Go calls in a disposable build, never in the checkout."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

# Match complete source lines, including operands. Changes to the observed
# call sites must be reviewed before the overlay can be applied again.
HOOKS = {
    'cascade/crypto.go': {
        'func hsSeal(in hsAEADInput, pt []byte) ([]byte, error) {': '"seal"',
        'func hsOpen(in hsAEADInput, ct []byte) ([]byte, error) {': '"open"',
    },
    'cascade/protocol_gen.go': {
        '_, _ = h.Write([]byte(domainPQSH))': '"hash", label, domainPQSH',
        'info = append(info, domainPQSK...)': '"derive", label, domainPQSK',
        'info = append(info, domainPQSConfirm...)': '"confirm", role, domainPQSConfirm',
        'return hkdfExtractInto(ikm, st.ck[:], &st.ck)': '"extract"',
        'if err := hkdfExpandDomains(st.ck[:], st.h[:], outputs); err != nil {': '"split", outputs[0].domain, outputs[1].domain',
    },
    'cascade/handshake_ik.go': {
        'if err := h.st.mixDH(dhES); err != nil {': '"mix es"',
        'return stTmp.mixDH(dhES)': '"mix es"',
        'if err := h.st.mixKey(ssSR1); err != nil {': '"mix static 0"',
        'if err := h.st.mixKey(ssSR2); err != nil {': '"mix static 1"',
        'return stTmp.mixKey(ss)': '"mix static", stageIdx',
    },
    'cascade/handshake_ik_f2.go': {
        'if err := h.st.mixKey(s0.cpaceISK[:]); err != nil {': '"mix isk"',
        'if err := h.st.mixDH(s0.dhEE); err != nil {': '"mix ee"',
        'if err := h.st.mixDH(s0.dhSE); err != nil {': '"mix se"',
        'if err := mixPQSS(&h.st, ssE); err != nil {': '"ephemeral PQ"',
        'if err := mixPQSS(&h.st, ssSI); err != nil {': '"static PQ"',
        'err := h.st.mixKey(h.kSym[:])': '"mix sym"',
        'if len(innerPT) < confirmTagSize || !verifyConfirmTag(innerPT[:confirmTagSize], &wantConfirmR) {': '"verify r1"',
    },
    'cascade/handshake.go': {
        'if err := st.mixKey(s); err != nil {': '"mix PQ", traceStage',
    },
    'authbox/stream.go': {
        'h.write([]byte(domAuthStreamInit))': '"chain0", domAuthStreamInit',
        'h.write([]byte(domAuthStreamDelegate))': '"delegate", domAuthStreamDelegate',
        'sigDeleg, err := sw.senderSK.signWithContext(domAuthStreamDelegateSig, delegDigest[:])': '"sign delegate", domAuthStreamDelegateSig',
        'h.write([]byte(domAuthStreamChunkMsg))': '"digest", frameType, chunkSeq, domAuthStreamChunkMsg',
        'return sw.senderSK.signWithContext(domAuthStreamChunkSig, digest)': '"sign direct", domAuthStreamChunkSig',
        'return sw.senderSK.suite.sig.sign(sw.ephSK, digest, domAuthStreamChunkSig)': '"sign delegate", domAuthStreamChunkSig',
        'func advanceChainDelegate(chain0, delegDigest [64]byte, sigDeleg []byte) [64]byte {': '"chain delegate", domAuthStreamChain',
        'func advanceChainChunk(chain [64]byte, sig []byte) [64]byte {': '"chain chunk", domAuthStreamChain',
    },
    'authbox/stream_reader.go': {
        'vErr := sig.verify(sr.senderVK.raw, delegDigest[:], sigDeleg, domAuthStreamDelegateSig)': '"verify delegate", domAuthStreamDelegateSig',
        'return sr.senderVK.suite.sig.verify(vk, digest, sig, domAuthStreamChunkSig)': '"verify chunk", sr.ephVK != nil, domAuthStreamChunkSig',
        'sr.pending = pt': '"emit", ft',
    },
    'internal/boxaead/stream.go': {
        'xof.Write([]byte(domStreamInit))': '"init", domStreamInit',
        'func (st *StreamState) advanceAfterFrame(frameType uint8, ptLen uint32) error {': '"frame", frameType, st.epoch, st.seq, ptLen == 0',
        'xof.Write([]byte(domStreamRekey))': '"rotate", epoch, seq, domStreamRekey',
        'if err := CheckNoTrailingData(r); err != nil {': '"eof"',
    },
    'internal/cascade/cascade_gen.go': {
        'xofCK.write([]byte(DomainCK0PSK))': '"ck0_psk", DomainCK0PSK',
        'xof.write([]byte(DomainPSKFinal))': '"psk_final", DomainPSKFinal',
    },
    'sealbox/stream.go': {
        'rootKey, noncePrefix := sr.State.DeriveStreamRoot()': '"stream_root", cascade.DomainStream',
        'rootKey, noncePrefix := or.State.DeriveStreamRoot()': '"stream_root", cascade.DomainStream',
    },
}


def replace_once(src: str, old: str, new: str) -> str:
    if src.count(old) != 1:
        raise ValueError(f'expected a unique trace site: {old}')
    return src.replace(old, new)


def instrument(path: str, src: str) -> str:
    if path == 'cascade/handshake.go':
        src = replace_once(src, 'for _, s := range ss {\n\t\tif err := st.mixKey(s);',
                           'for traceStage, s := range ss {\n\t\tif err := st.mixKey(s);')
    return mark_sites(path, src, HOOKS[path], 'PQC32:op')


def mark_sites(path: str, src: str, hooks: dict[str, str], prefix: str) -> str:
    lines, seen = [], dict.fromkeys(hooks, 0)
    for line in src.splitlines():
        site = line.strip()
        if site in hooks:
            seen[site] += 1
            mark = f'println("{prefix}", {hooks[site]})'
            if site.startswith('func '):
                line += '\n' + mark
            else:
                line = mark + '\n' + line
        lines.append(line)
    for site, count in seen.items():
        # Both peers mix the initiator's static PQ secrets.
        expected = 2 if hooks[site] == '"static PQ"' else 1
        if count != expected:
            raise ValueError(f'expected {expected} trace sites in {path}, found {count}: {site}')
    return '\n'.join(lines) + '\n'


def instrument_replay(src: str) -> str:
    src = replace_once(src, 'second, _ := run.exchange(ik)',
                       'second, _ := run.exchange(ik)\ntraceRejectedFlights(run, ik)')
    for call, direction in [('f := mustCascadeFlight(w.t, cli, []byte(plain))', 'send'),
                            ('mustCascadeRead(w.t, srv, f, plain)', 'receive')]:
        src = replace_once(src, call,
                           'if w.psk != nil { println("PQC32:begin", w.peers.suite.ID(), "ik", step, "' + direction + '") }\n'
                           + call + '\nif w.psk != nil { println("PQC32:end") }')
    return src


def replay() -> list[str]:
    sources = {path: instrument(path, (ROOT / path).read_text(encoding='utf-8')) for path in HOOKS}
    harness = 'suites/wire_cascade_test.go'
    sources[harness] = instrument_replay((ROOT / harness).read_text(encoding='utf-8'))
    return run_overlay(sources, 'scripts/testdata/protocol/trace_test.go', 'TestProtocolTrace')


def run_overlay(sources: dict[str, str], driver: str, test: str) -> list[str]:
    """Compile a test-only suites driver and its instrumented sources in isolation."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        overlay = {str(ROOT / 'suites/protocol_trace_test.go'): str(ROOT / driver)}
        for path, patched in sources.items():
            target = tmp / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(patched, encoding='utf-8')
            overlay[str(ROOT / path)] = str(target)
        config = tmp / 'overlay.json'
        config.write_text(json.dumps({'Replace': overlay}), encoding='utf-8')
        env = dict(os.environ, CGO_ENABLED='0', GODEBUG='fips140=off', GOEXPERIMENT='')
        command = ['go', 'test', '-overlay=' + str(config), '-count=1', '-v',
                   f'-run=^{test}$', './suites']
        try:
            result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
        except FileNotFoundError:
            raise SystemExit('protocol replay requires Go on PATH') from None
        except subprocess.TimeoutExpired:
            raise SystemExit('protocol replay exceeded 240 seconds') from None
        if result.returncode:
            # Avoid copying test failure payloads into the public trace report.
            for line in result.stdout.splitlines():
                if '.go:' in line:
                    print(line.split(': ', 1)[0], file=sys.stderr)
            raise SystemExit('protocol trace replay failed')
        return result.stdout.splitlines()
