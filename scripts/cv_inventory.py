"""Inventory shared by the live CryptoVerif runner and correspondence gate."""

from collections import Counter
from pathlib import Path
import re

from cv_syntax import active

MODELS = Path(__file__).resolve().parents[1] / 'verify/cryptoverif/generated'
HEADER = 'cascade_v3_header_mask.ocv'
EXPECTED = {
    HEADER: ('default', 6),
    'cascade_v3_ik_classical_sound.ocv': ('default', 7),
    'cascade_v3_ik_pq_sound.ocv': ('pq', 7),
    'cascade_v3_xx_classical_sound.ocv': ('default', 5),
    'cascade_v3_xx_pq_sound.ocv': ('pq', 5),
}


def expected_queries(name: str) -> list[str]:
    if name == HEADER:
        return [f'secret b_{kind}{i} [cv_bit]' for i in (0, 1) for kind in ('ep', 'hdr')] + [
            f'n: nonce, hdr: block_t, uaad: bitstring, m: plaintext; '
            f'inj-event(RecvEpoch{i}(n, hdr, uaad, m)) ==> inj-event(SendEpoch{i}(n, hdr, uaad, m))'
            for i in (0, 1)]
    key = 'pkey' if EXPECTED[name][0] == 'pq' else 'G'
    events = [('InitAccept', 'RespFinish'), ('RespConfirm', 'InitAccept')]
    secrets = ['k_i2r_init', 'k_r2i_init', 'k_fs_i2r']
    if '_ik_' in name:
        events.append(('RespKCIConfirm', 'InitKCISend'))
        secrets.append('k_kci_r2i')
    args = '(pk_i, pk_r, tr, k1, k2)'
    return ['secret ' + value for value in secrets] + [
        f'pk_i: {key}, pk_r: {key}, tr: bitstring, k1: aead_key, k2: aead_key; '
        f'inj-event({left}{args}) ==> inj-event({right}{args})' for left, right in events]


def inventory(directory: Path = MODELS) -> dict[str, str]:
    entries = {}
    for line in (directory / 'manifest.txt').read_text(encoding='utf-8').splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        name, library, count = line.split()
        if name in entries or name not in EXPECTED or (library, count) != tuple(map(str, EXPECTED[name])):
            raise ValueError(f'unexpected CryptoVerif inventory entry: {line}')
        entries[name] = (directory / name).read_text(encoding='utf-8')
    if entries.keys() != EXPECTED.keys() or {p.name for p in directory.glob('*.ocv')} != entries.keys():
        raise ValueError('missing or unregistered CryptoVerif model')
    for name, text in entries.items():
        body = active(text)
        queries = re.findall(r'\bquery\s+([^.]+)\.', body)
        normalized = Counter(' '.join(q.split()) for q in queries)
        if len(queries) != EXPECTED[name][1] or normalized != Counter(expected_queries(name)):
            raise ValueError(f'{name}: unexpected security queries')
    return entries


if __name__ == '__main__':
    inventory()
