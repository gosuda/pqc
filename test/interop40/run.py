import base64
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from contextlib import contextmanager


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCES = json.loads((HERE / 'sources.json').read_text())
MLKEM = tuple(f'ML-KEM-{n}' for n in (512, 768, 1024))
MLDSA = tuple(f'ML-DSA-{n}' for n in (44, 65, 87))
SLHDSA = tuple(f'SLH-DSA-{h}-{n}{v}' for h in ('SHA2', 'SHAKE')
               for n in (128, 192, 256) for v in ('s', 'f'))
MATERIALS = {'seed-only': 'seed-only', 'expanded-only': 'priv-only', 'both': 'seed-priv'}
MESSAGE = b'pqc v0.4 external interoperability\x00\xff\n'
OPENSSL_PROFILES = {
    'HashSLH-DSA': ('HashSLH-DSA-SHA2-128s', 'SLH-DSA-SHA2-128s'),
    'MLDSA65-Ed25519-SHA512': ('MLDSA65-Ed25519-SHA512', 'ML-DSA-65'),
    'MLDSA87-Ed448-SHAKE256': ('MLDSA87-Ed448-SHAKE256', 'ML-DSA-87'),
}


def process(*args, cwd=None, env=None):
    return subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding='utf-8', errors='replace', timeout=600)


def require_success(args, result):
    if result.returncode:
        raise RuntimeError(f'{Path(args[0]).name} {args[1]} exited {result.returncode}\n{result.stdout[-5000:]}')


def command(*args, cwd=None, env=None, log=None):
    result = process(*args, cwd=cwd, env=env)
    if log:
        log.write_text(result.stdout)
    require_success(args, result)
    return result.stdout.strip()


def sha256(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b''):
            digest.update(chunk)
    return digest.hexdigest()


def inputs(cache):
    cache.mkdir(parents=True, exist_ok=True)
    files = {}
    for name, pin in SOURCES.items():
        target = cache / pin['file']
        if not target.exists():
            if os.getenv('INTEROP40_OFFLINE') == '1':
                raise RuntimeError(f'missing offline input: {pin["file"]}')
            with tempfile.TemporaryDirectory(dir=cache) as directory:
                download = Path(directory) / pin['file']
                command('curl', '-q', '--fail', '--silent', '--show-error', '--location',
                        '--proto', '=https', '--proto-redir', '=https', '--output', download, pin['url'])
                if sha256(download) != pin['sha256']:
                    raise RuntimeError(f'{name} download checksum mismatch')
                os.replace(download, target)
        if sha256(target) != pin['sha256']:
            raise RuntimeError(f'cached {name} checksum mismatch')
        files[name] = target
    return files


def extract(archive, directory):
    directory.mkdir()
    command('tar', '-xf', archive, '--strip-components=1', '-C', directory)
    return directory


def build(work, files, evidence):
    go_env = dict(os.environ, GOWORK='off', GOTOOLCHAIN='local',
                  GOPROXY='off', GOSUMDB='off', CGO_ENABLED='0')
    for name in ('GOOS', 'GOARCH', 'GOEXPERIMENT', 'GOFIPS140', 'GODEBUG', 'GOENV'):
        go_env.pop(name, None)
    go_env['GOENV'] = 'off'
    cc = shutil.which('cc')
    if not cc:
        raise RuntimeError('cc not found')
    evidence['tools'] = {
        'go': command('go', 'env', 'GOVERSION', env=go_env),
        'target': '/'.join(command('go', 'env', 'GOOS', 'GOARCH', env=go_env).splitlines()),
        'javac': command('javac', '-version').splitlines()[0],
        'java': next(line for line in command('java', '-version').splitlines() if ' version "' in line).split('"')[1],
        'cc': command(cc, '--version').splitlines()[0],
        'make': command('make', '--version').splitlines()[0],
        'perl': command('perl', '-e', 'print "$^V\n"'),
        'python': '.'.join(map(str, sys.version_info[:3])),
    }
    go = work / 'pqc'
    command('go', 'build', '-mod=readonly', '-tags=', '-trimpath', '-buildvcs=false', '-o', go, '.', cwd=HERE, env=go_env)
    classes = work / 'classes'
    classes.mkdir()
    jar = files['bouncy-castle']
    command('javac', '--release', '17', '-cp', jar, '-d', classes, HERE / 'Counterpart.java')

    pc = extract(files['pqclean'], work / 'pqclean')
    pc_bins = {}
    for algorithm in MLKEM:
        clean = pc / 'crypto_kem' / algorithm.lower() / 'clean'
        common = pc / 'common'
        output = work / algorithm
        prefix = 'PQCLEAN_' + algorithm.replace('-', '') + '_CLEAN'
        command(cc, '-std=c99', '-O2', '-I', clean, '-I', common, '-D' + f'PREFIX={prefix}',
                HERE / 'c/pqclean.c', *sorted(clean.glob('*.c')), common / 'fips202.c',
                common / 'randombytes.c', '-o', output)
        pc_bins[algorithm] = output

    source = extract(files['openssl'], work / 'openssl-source')
    build_dir = work / 'openssl-build'
    build_dir.mkdir()
    ssl_env = dict(os.environ, CC=cc)
    for name in ('CFLAGS', 'CPPFLAGS', 'LDFLAGS', 'OPENSSL_CONF', 'OPENSSL_CONF_INCLUDE',
                 'OPENSSL_MODULES', 'OPENSSL_ENGINES', 'MAKEFLAGS'):
        ssl_env.pop(name, None)
    command('perl', source / 'Configure', 'no-shared', 'no-tests', 'no-docs', 'no-module',
            cwd=build_dir, env=ssl_env, log=work / 'configure.log')
    command('make', '-s', '-j', os.getenv('INTEROP40_JOBS', '8'), 'build_sw',
            cwd=build_dir, env=ssl_env, log=work / 'build.log')
    openssl = build_dir / 'apps/openssl'
    config = work / 'openssl-fixed.cnf'
    config.write_text('config_diagnostics = 1\nopenssl_conf = interop\n[interop]\nproviders = providers\n'
                      '[providers]\ndefault = default_provider\n[default_provider]\nactivate = 1\n')
    ssl_env['OPENSSL_CONF'] = str(config)
    if command(openssl, 'version', env=ssl_env).split()[1] != SOURCES['openssl']['version']:
        raise RuntimeError('wrong OpenSSL version')
    for material, provider_choice in MATERIALS.items():
        (work / f'openssl-{material}.cnf').write_text(config.read_text() +
            'ml-kem = material\nml-dsa = material\n[material]\n'
            'input_formats = seed-priv, seed-only, priv-only\n'
            'prefer_seed = yes\nretain_seed = yes\n'
            f'output_formats = {provider_choice}\n')
    return go, (jar, classes), pc_bins, (openssl, ssl_env)


def probe_openssl(report, program, env, work):
    version = SOURCES['openssl']['version']
    for profile, (alias, control) in OPENSSL_PROFILES.items():
        def genpkey(algorithm, filename):
            args = ('genpkey', '-algorithm', algorithm, '-outform', 'DER', '-out', filename)
            return ['openssl', *args], process(program, *args, cwd=work, env=env)

        control_argv, positive = genpkey(control, 'test-only-probe-control.der')
        argv, negative = genpkey(alias, 'test-only-probe-alias.der')
        row = {'implementation': 'openssl', 'version': version, 'profile': profile, 'alias': alias,
               'argv': argv, 'exit_code': negative.returncode,
               'positive_control': {'algorithm': control, 'argv': control_argv, 'exit_code': positive.returncode},
               'result': 'unexpected'}
        report['availability_probes'].append(row)
        require_success(control_argv, positive)
        if (not (work / 'test-only-probe-control.der').stat().st_size or negative.returncode != 1
                or f'Error initializing {alias} context' not in negative.stdout
                or 'inner_evp_generic_fetch:unsupported' not in negative.stdout):
            raise RuntimeError(f'unexpected OpenSSL genpkey control result for {profile}')
        row['result'] = 'genpkey-unavailable-by-name'


@contextmanager
def bouncy_castle(jar, classes):
    with subprocess.Popen(('java', '-cp', os.pathsep.join(map(str, (jar, classes))), 'Counterpart'),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding='ascii') as proc:
        def invoke(*args, trace):
            trace('Counterpart', *args, protocol='bc-request')
            fields = (base64.b64encode(os.fsencode(arg)).decode('ascii') for arg in args)
            proc.stdin.write(' '.join(fields) + '\n')
            proc.stdin.flush()
            status = proc.stdout.readline().strip()
            if status == 'invalid-signature' and args[0] == 'verify':
                return False
            if status != 'ok':
                raise RuntimeError('Bouncy Castle counterpart failed')
            return True
        try:
            yield invoke
        finally:
            proc.stdin.close()
            if proc.wait(timeout=10):
                raise RuntimeError('Bouncy Castle process failed')


def openssl_op(program, env, work):
    def invoke(op, algorithm, encoding, material, keydir, *data, trace):
        private = keydir / 'test-only-private'
        public = keydir / 'test-only-public'
        def cli(*args, config=None):
            active_env = env if config is None else {**env, 'OPENSSL_CONF': str(work / config)}
            trace('openssl', *args, openssl_conf=Path(active_env['OPENSSL_CONF']).name)
            result = process(program, *args, env=active_env)
            if (op == 'verify' and result.returncode == 1
                    and result.stdout.rstrip().endswith('Signature Verification Failure')):
                return False
            require_success((program, *args), result)
            return True
        if op == 'generate':
            cli('genpkey', '-algorithm', algorithm, '-outform', encoding,
                '-out', private, config=f'openssl-{material}.cnf')
            cli('pkey', '-in', private, '-inform', encoding, '-pubout', '-outform', encoding, '-out', public)
        elif op == 'encapsulate':
            cli('pkeyutl', '-encap', '-pubin', '-inkey', public, '-keyform', encoding, '-out', data[0], '-secret', data[1])
        elif op == 'decapsulate':
            cli('pkeyutl', '-decap', '-inkey', private, '-keyform', encoding, '-in', data[0], '-secret', data[1])
        elif op == 'sign':
            cli('pkeyutl', '-sign', '-rawin', '-inkey', private, '-keyform', encoding, '-in', data[0], '-out', data[1])
        elif op == 'verify':
            return cli('pkeyutl', '-verify', '-rawin', '-pubin', '-inkey', public, '-keyform', encoding,
                       '-in', data[0], '-sigfile', data[1])
        elif op == 'agree':
            cli('pkeyutl', '-derive', '-inkey', private, '-keyform', encoding, '-peerkey', data[0], '-peerform', encoding, '-out', data[1])
        else:
            raise ValueError('unknown OpenSSL operation')
    return invoke


def pqclean_op(bins):
    def invoke(op, algorithm, encoding, material, keydir, *data, trace):
        assert encoding == 'raw' and material == 'expanded-only'
        if op == 'generate':
            paths = (keydir / 'test-only-public', keydir / 'test-only-private')
        else:
            paths = (keydir / ('test-only-public' if op == 'encapsulate' else 'test-only-private'), *data)
        trace(algorithm, op, *paths)
        command(bins[algorithm], op, *paths)
    return invoke


def compare_secret(left, right, size):
    a, b = left.read_bytes(), right.read_bytes()
    if len(a) != size or len(b) != size or not hmac.compare_digest(a, b):
        raise RuntimeError('shared secret length or equality check failed')


class Profile:
    def __init__(self, report, base, output, directory, encoding, material):
        self.report = report
        self.output = output
        self.directory = directory
        self.failure = dict(base, encoding=encoding, material=material)
        self.fixtures = set()

    def record(self, *args, protocol='exec', **settings):
        argv = [str(arg.relative_to(self.directory)) if isinstance(arg, Path) else arg for arg in args]
        self.failure['command'] = dict(argv=argv, protocol=protocol, **settings)

    def attempt(self, direction, stage, role, operation):
        self.failure.update(direction=direction, stage=stage, role=role, operation=operation)
        self.failure.pop('command', None)

    def preserve(self):
        self.report['failed_profile'] = self.failure
        self.output.parent.mkdir(parents=True, exist_ok=True)
        saved = Path(tempfile.mkdtemp(prefix='interop40-test-only-', dir=self.output.parent))
        reproduction = {'directory': saved.name, 'files': []}
        self.failure['reproduction'] = reproduction
        # Explicit allowlist: only key fixtures, test messages and public
        # outputs used by the case. Never walk the profile directory.
        entries = [(p, p.relative_to(self.directory)) for p in self.fixtures]
        config = self.failure.get('command', {}).get('openssl_conf')
        if config:
            entries.append((self.directory.parent / config, Path(config)))
        for source, relative in sorted(entries):
            if not source.is_file():
                continue
            dest = saved / relative
            dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            with source.open('rb') as src, open(dest, 'xb', opener=private_file) as dst:
                shutil.copyfileobj(src, dst)
            reproduction['files'].append(relative.as_posix())


def private_file(path, flags):
    return os.open(path, flags, 0o600)


def exchange(report, name, external, pqc, work, algorithm, encoding, material, spki_trial, output):
    base = {'implementation': name, 'version': SOURCES[name]['version'], 'algorithm': algorithm}
    with tempfile.TemporaryDirectory(dir=work) as directory:
        directory = Path(directory)
        profile = Profile(report, base, output, directory, encoding, material)
        message = directory / 'test-only-message.bin'
        go_keys, ext_keys = directory / 'go', directory / 'ext'
        for keys in (go_keys, ext_keys):
            profile.fixtures.update(keys / key for key in ('test-only-private', 'test-only-public'))

        def invoke(role, direction, stage, op, keys, *args):
            profile.attempt(direction, stage, role, op)
            driver = pqc if role == 'pqc' else external
            return driver(op, algorithm, encoding, material, keys, *args, trace=profile.record)

        def compare(direction, left, right, size):
            profile.attempt(direction, 'comparison', 'runner', 'compare-shared-secret')
            profile.record('compare-shared-secret', left, right, str(size), protocol='runner')
            compare_secret(left, right, size)

        def passed(direction, operation, public):
            if encoding == 'raw':
                fmt = 'raw-public' if public else 'raw-expanded-private'
            else:
                fmt = f'SPKI-{encoding}' if public else f'PKCS8-{encoding}:{material}'
            report['cases'].append(dict(base, direction=direction, operation=operation, format=fmt, passed=True))

        try:
            profile.attempt('bidirectional', 'fixture', 'runner', 'prepare-profile')
            profile.record('mkdir', go_keys, ext_keys, protocol='runner')
            go_keys.mkdir()
            ext_keys.mkdir()
            for role, keys, direction in (('pqc', go_keys, 'pqc-to-external'),
                                          (name, ext_keys, 'external-to-pqc')):
                invoke(role, direction, 'key-generation', 'generate', keys)
                if encoding != 'raw':
                    invoke('pqc', direction, 'key-inspection', 'inspect', keys)
            if algorithm == 'X448':
                left, right = directory / 'public-left', directory / 'public-right'
                go_pub, ext_pub = (keys / 'test-only-public' for keys in (go_keys, ext_keys))
                invoke('pqc', 'external-to-pqc', 'exchange', 'agree', go_keys, ext_pub, left)
                invoke(name, 'pqc-to-external', 'exchange', 'agree', ext_keys, go_pub, right)
                compare('bidirectional', left, right, 56)
                passed('external-to-pqc', 'agree', True)
                passed('pqc-to-external', 'agree', True)
                for reader, direction, keys, peer in (
                        ('pqc', 'external-to-pqc', ext_keys, go_pub),
                        (name, 'pqc-to-external', go_keys, ext_pub)):
                    shared = directory / f'{reader}-private'
                    invoke(reader, direction, 'exchange', 'agree', keys, peer, shared)
                    compare(direction, left, shared, 56)
                    passed(direction, 'agree', False)
                return

            if algorithm not in MLKEM:
                profile.attempt('bidirectional', 'fixture', 'runner', 'write-message')
                profile.record('write-message', message, protocol='runner')
                profile.fixtures.add(message)
                message.write_bytes(MESSAGE)
            for source, reader, keys, direction in (('pqc', name, go_keys, 'pqc-to-external'),
                                                     (name, 'pqc', ext_keys, 'external-to-pqc')):
                for pub in (True, False) if spki_trial else (False,):
                    stem = directory / f'test-only-{direction}-{"public" if pub else "private"}'
                    if algorithm in MLKEM:
                        encap, decap = (reader, source) if pub else (source, reader)
                        ct, ss, peer = stem.with_suffix('.ct'), stem.with_suffix('.ss'), stem.with_suffix('.peer')
                        profile.fixtures.add(ct)
                        invoke(encap, direction, 'exchange', 'encapsulate', keys, ct, ss)
                        invoke(decap, direction, 'exchange', 'decapsulate', keys, ct, peer)
                        compare(direction, ss, peer, 32)
                        passed(direction, 'encapsulate' if pub else 'decapsulate', pub)
                    else:
                        sign, verify = (source, reader) if pub else (reader, source)
                        sig = stem.with_suffix('.sig')
                        profile.fixtures.add(sig)
                        invoke(sign, direction, 'exchange', 'sign', keys, message, sig)
                        if not invoke(verify, direction, 'exchange', 'verify', keys, message, sig):
                            raise RuntimeError('valid cross-implementation signature rejected')
                        if algorithm == 'ML-DSA-44' and pub and encoding == 'DER' and material == 'seed-only':
                            altered = stem.with_suffix('.altered')
                            profile.attempt(direction, 'negative-control', 'runner', 'alter-signature')
                            profile.record('flip-last-signature-bit', sig, altered, protocol='runner')
                            data = bytearray(sig.read_bytes())
                            data[-1] ^= 1
                            profile.fixtures.add(altered)
                            altered.write_bytes(data)
                            if invoke(verify, direction, 'negative-control', 'verify', keys, message, altered) is not False:
                                raise RuntimeError('altered cross-implementation signature accepted')
                            report['negative_controls'].append(dict(base, format='SPKI-DER', direction=direction,
                                operation='verify', verifier=verify, control='flip-last-signature-bit',
                                positive='verified', negative='invalid-signature', passed=True))
                        passed(direction, 'verify' if pub else 'sign', pub)
        except Exception:
            profile.preserve()
            raise


def run(output):
    report = {
        'schema': 2,
        'sources': SOURCES,
        'driver_sha256': {name: sha256(HERE / name) for name in (
            'main.go', 'Counterpart.java', 'c/pqclean.c', 'run.py', 'go.mod', 'go.sum', 'sources.json')},
        'fixture': {'message_hex': MESSAGE.hex(), 'message_sha256': hashlib.sha256(MESSAGE).hexdigest(),
                    'keys': 'Fresh test-only keypairs; only retained in private local failure reproducers'},
        'scope': {'directions': 'Serialized key producer to consumer; operations name the consumer action',
                  'openssl': 'Statically built default provider; selected PKCS#8 output format configured per profile',
                  'bouncy-castle': 'bcprov lightweight APIs; selected ML-KEM/ML-DSA private key encoding',
                  'pqclean': 'Clean ML-KEM public C API; byte-exact raw input lengths',
                  'signatures': 'Pure mode, default empty context'},
        'signing_modes': {
            'pqc': {'ML-DSA': 'randomized', 'SLH-DSA': 'randomized', 'Ed448': 'deterministic'},
            'openssl': {'ML-DSA': 'randomized', 'SLH-DSA': 'randomized', 'Ed448': 'deterministic'},
            'bouncy-castle': {'ML-DSA': 'deterministic', 'SLH-DSA': 'deterministic', 'Ed448': 'deterministic'},
        },
        'generation_options': {
            'openssl': {'command': 'genpkey -algorithm <algorithm> -outform <DER|PEM>',
                        'ml-kem/ml-dsa output_formats': MATERIALS,
                        'key_generation_input_formats': ['seed-priv', 'seed-only', 'priv-only'],
                        'operation_input_formats': 'default provider defaults; all supported formats enabled',
                        'provider': 'default'},
            'bouncy-castle': 'Default generators with SecureRandom and algorithm parameter-set objects',
            'pqclean': 'Clean crypto_kem_keypair for the selected ML-KEM parameter set',
            'pqc': 'Public GenerateKey and x509key codec for the named algorithm and material',
        },
        'cases': [],
        'negative_controls': [],
        'availability_probes': [],
        'unsupported': [{
            'implementation': 'pqclean', 'version': SOURCES['pqclean']['version'],
            'algorithms': MLKEM, 'directions': ['pqc-to-external', 'external-to-pqc'],
            'formats': ['SPKI-DER', 'SPKI-PEM', 'PKCS8-DER:*', 'PKCS8-PEM:*', 'raw-seed-private'],
            'reason': 'The pinned clean api.h exposes only raw public and expanded private key arrays.',
            'evidence': [f'https://github.com/PQClean/PQClean/blob/{SOURCES["pqclean"]["version"]}'
                         f'/crypto_kem/{algorithm.lower()}/clean/api.h' for algorithm in MLKEM],
        }],
        'not_evaluated': [
            {'implementations': ['openssl'], 'algorithms': list(OPENSSL_PROFILES),
             'formats': ['SPKI-DER', 'SPKI-PEM', 'PKCS8-DER:fixed', 'PKCS8-PEM:fixed'],
             'reason': 'Named genpkey probes do not establish codec support or absence; no key exchange attempted.'},
            {'implementations': ['bouncy-castle'],
             'algorithms': ['HashSLH-DSA', 'MLDSA65-Ed25519-SHA512', 'MLDSA87-Ed448-SHAKE256'],
             'formats': ['SPKI-DER', 'SPKI-PEM', 'PKCS8-DER:fixed', 'PKCS8-PEM:fixed'],
             'reason': 'The lightweight driver covers pure non-composite signature key types only.'},
            {'implementations': ['openssl', 'bouncy-castle'],
             'formats': ['raw public', 'raw private'],
             'reason': 'These provider lanes are scoped to SPKI and PKCS#8; raw ML-KEM is exercised by the C lane.'},
        ],
        'complete': False,
    }
    with tempfile.TemporaryDirectory(prefix='interop40-') as directory:
        work = Path(directory)
        stage = 'setup'
        try:
            cache = Path(os.environ['INTEROP40_CACHE']).resolve() if 'INTEROP40_CACHE' in os.environ else work / 'inputs'
            go, java, c_bins, ssl = build(work, inputs(cache), report)
            stage = 'openssl-probe'
            probe_openssl(report, *ssl, work)
            stage = 'matrix'
            go_run_env = {k: v for k, v in os.environ.items() if k != 'GODEBUG'}
            def pqc(op, algorithm, encoding, material, keydir, *data, trace):
                args = (op, algorithm, encoding, material, keydir, *data)
                trace('pqc', *args)
                cwd = keydir.parent
                relative = (arg.relative_to(cwd) if isinstance(arg, Path) else arg for arg in args)
                result = process(go, *relative, cwd=cwd, env=go_run_env)
                if op == 'verify' and result.returncode == 3:
                    return False
                require_success((go, op), result)
                return True
            def providers(name, counterpart):
                for algorithm in (*MLKEM, *MLDSA, *SLHDSA, 'Ed448', 'X448'):
                    for encoding in ('DER', 'PEM'):
                        materials = MATERIALS if algorithm in (*MLKEM, *MLDSA) else ('fixed',)
                        for i, material in enumerate(materials):
                            exchange(report, name, counterpart, pqc, work, algorithm, encoding, material, i == 0, output)
            providers('openssl', openssl_op(*ssl, work))
            with bouncy_castle(*java) as counterpart:
                providers('bouncy-castle', counterpart)
            for algorithm in MLKEM:
                exchange(report, 'pqclean', pqclean_op(c_bins), pqc, work, algorithm, 'raw', 'expanded-only', True, output)
            report['complete'] = True
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
            report['failure_stage'] = stage
            diagnostic = str(exc).replace(str(work), '<scratch>').replace(str(ROOT), '<repo>')
            print(f'interop40: {diagnostic}', file=sys.stderr)
        finally:
            output.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(mode='w', dir=output.parent, delete=False) as stream:
                json.dump(report, stream, indent=2, sort_keys=True)
                stream.write('\n')
            os.replace(stream.name, output)
    return 0 if report['complete'] else 1


if __name__ == '__main__':
    sys.exit(run(Path(sys.argv[1]).resolve()))
