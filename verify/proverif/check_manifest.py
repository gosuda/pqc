"""Check the generated ProVerif inventory before calling the live prover."""

from pathlib import Path
import re
import sys

ACCEPTANCE = re.compile(
    r'^event\s+([A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\.',
    re.MULTILINE,
)
ANY_EVENT = re.compile(
    r'^event\s+([A-Za-z0-9_]+)\s*\(([^)]*)\)\s*\.',
    re.MULTILINE,
)
STREAM = {'DataAccepted', 'RekeyAccepted', 'FinalAccepted'}
REQUIRED = {
    'cascade_v3_ik_3stage.pv': {
        'queries': 4,
        'acceptance': {'InitAccepted', 'RespConfirmed'},
        'negative': set(),
        'allow_phase': False,
    },
    'authbox_stream_direct_rekey.pv': {
        'queries': 4,
        'acceptance': STREAM,
        'negative': set(),
        'allow_phase': False,
    },
    'authbox_stream_delegate_rekey.pv': {
        'queries': 4,
        'acceptance': STREAM | {'DelegateAccepted'},
        'negative': set(),
        'allow_phase': False,
    },
    'cascade_v3_ik_psk_resolver.pv': {
        'queries': 4,
        'acceptance': {'InitResolvedAccepted', 'RespResolvedConfirmed', 'RespFallbackEmittedDone'},
        'negative': {'FallbackSessionHijack'},
        'allow_phase': False,
    },
    'cascade_v3_stream.pv': {
        'queries': 3,
        'acceptance': {'StreamFrameOpened', 'StreamClosedDone'},
        'negative': set(),
        'allow_phase': True,
    },
    'sealbox_stream.pv': {
        'queries': 4,
        'acceptance': {'SealStreamOpened', 'SealStreamPSKOpened', 'SealStreamPSKDone'},
        'negative': set(),
        'allow_phase': True,
    },
}


def check(directory: Path) -> None:
    entries = {}
    for raw in (directory / 'manifest.txt').read_text(encoding='utf-8').splitlines():
        line = raw.strip()
        if not line or line.startswith('#'):
            continue
        name, count = line.split()
        if name in entries or not re.fullmatch(r'[a-z0-9_]+\.pv', name):
            raise ValueError(f'duplicate or invalid model: {name}')
        entries[name] = int(count)
    files = {f.name for f in directory.glob('*.pv')}
    if files != entries.keys() or not REQUIRED.keys() <= files:
        raise ValueError('missing or unregistered ProVerif model')
    for name, count in entries.items():
        text = (directory / name).read_text(encoding='utf-8')
        body = re.sub(r'(?s)\(\*.*?\*\)', '', text)
        events = [event for event, _ in ACCEPTANCE.findall(body)]
        if not events:
            raise ValueError(f'{name}: no acceptance events')
        if name in REQUIRED:
            spec = REQUIRED[name]
            if count != spec['queries'] or sorted(events) != sorted(spec['acceptance']):
                raise ValueError(f'{name}: wrong query count or acceptance events: {count}, {events}')
            if not spec['allow_phase'] and re.search(r'\bphase\b', body):
                raise ValueError(f'{name}: all acceptance checks must run without phases')
            all_events = {event for event, _ in ANY_EVENT.findall(body)}
            for neg in sorted(spec['negative']):
                if neg not in all_events:
                    raise ValueError(f'{name}: missing required negative safety event {neg}')
                if ACCEPTANCE.search(f'event {neg}().'):
                    raise ValueError(f'{name}: negative safety event {neg} must not match ACCEPTANCE regex')
                if not re.search(rf'\bquery\b[^.]*\bevent\s*\(\s*{re.escape(neg)}\s*\(', body, re.S):
                    raise ValueError(f'{name}: negative safety event {neg} is not queried')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
