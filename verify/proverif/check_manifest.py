"""Check the generated ProVerif inventory before calling the live prover."""

from pathlib import Path
import re
import sys

ACCEPTANCE = re.compile(
    r'^event\s+([A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*)\s*\(([^)]*)\)\s*\.',
    re.MULTILINE,
)
STREAM = {'DataAccepted', 'RekeyAccepted', 'FinalAccepted'}
REQUIRED = {
    'cascade_v3_ik_3stage.pv': {'InitAccepted', 'RespConfirmed'},
    'authbox_stream_direct_rekey.pv': STREAM,
    'authbox_stream_delegate_rekey.pv': STREAM | {'DelegateAccepted'},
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
            if count != 4 or sorted(events) != sorted(REQUIRED[name]):
                raise ValueError(f'{name}: wrong query count or acceptance events: {count}, {events}')
            if re.search(r'\bphase\b', body):
                raise ValueError(f'{name}: all acceptance checks must run without phases')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
