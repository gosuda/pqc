#!/usr/bin/env python3
"""Measure the v0.4.0 buffer APIs or their current replacements from a Go caller."""

import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

# Parameter choices are fixed across versions. These are API costs, not timing leakage tests.
KEMS = {'kem/mlkem': 'MLKEM768', 'kem/hqc': 'HQC1', 'kem/frodo': 'FrodoKEM640SHAKE',
        'kem/mceliece': 'McEliece348864f', 'kem/sntrup': 'SNTRUP761',
        'kem/hybrid/mlkemecdh': 'MLKEM768P256', 'kem/hybrid/xwing': '', 'kem/hybrid/openssh': ''}
SEEDS = {**KEMS, 'curve/ed448': '', 'curve/x448': '', 'sign/mldsa': 'MLDSA65',
         'sign/slhdsa': 'SLHDSASHAKE_128f', 'sign/hybrid/mldsaed448': '',
         'sign/hybrid/mldsaed25519': '', 'sign/exp/faest': 'FAEST128f',
         'sign/exp/fndsa': 'FNDSA512', 'sign/exp/mayo': 'MAYO1',
         'sign/exp/sdith': 'SDitHL1GF256', 'sign/exp/uov': 'OVIs'}


def bench(name, body):
    return f'''b.Run("{name}", func(b *testing.B) {{
        b.ReportAllocs()
        for range b.N {{ {body} }}
    }})\n'''


def exports(name, read, direct):
    result = f'key,err:=sk.{read}(); check(b,err); dst:=make([]byte,len(key)); clear(key)\n'
    consume = f'raw,err:=sk.{read}();check(b,err);'
    copy = f'check(b,sk.{name}(dst))' if direct else consume + 'copy(dst,raw);clear(raw)'
    result += bench(name+'/reuse', copy+'; octet=dst[0]')
    result += bench(name+'/immediate', consume+'octet=raw[0];clear(raw)')
    result += bench(name+'/retained', consume+'clear(held);held=raw')
    return result + 'clear(held); held=nil; clear(dst)\n'


def key_case(path, param, legacy, direct, baseline_v040=False):
    pkg = path.split('/')[-1]
    arg = f'{pkg}.{param}()' if param else ''
    code = f'sk,err:={pkg}.GenerateKey({arg});check(b,err);defer sk.Destroy()\n'
    code += exports('SeedTo', 'Seed' if legacy else 'ExportSeed', legacy or pkg in direct)
    if path in KEMS:
        code += 'pk:=sk.PublicKey()\n'
        code += 'ss,ct:=pk.Encapsulate()\n' if legacy else 'ss,ct,err:=pk.Encapsulate();check(b,err)\n'
        code += bench('EncapsulateTo', 'check(b,pk.EncapsulateTo(ss,ct));octet=ss[0]')
        code += bench('DecapsulateTo', 'check(b,sk.DecapsulateTo(ss,ct));octet=ss[0]')
        code += 'clear(ss)\n'
    elif pkg == 'x448':
        code += 'out:=make([]byte,x448.SharedKeySize);pk:=sk.PublicKey()\n'
        if legacy or baseline_v040:
            code += bench('ECDHTo', 'check(b,sk.ECDHTo(out,pk));octet=out[0]')
        else:
            code += bench('ECDHTo', 'ss,err:=sk.ECDH(pk);check(b,err);copy(out,ss);clear(ss);octet=out[0]')
    elif pkg == 'ed448':
        code += 'out:=make([]byte,ed448.SignatureSize);msg:=make([]byte,64)\n'
        if legacy:
            for method in ('SignWithContextTo', 'SignPreHashTo'):
                code += bench(method, f'check(b,sk.{method}(out,msg,nil));octet=out[0]')
        elif baseline_v040:
            code += 'ctx:=[]byte("pqc-bench-ctx")\n'
            for method in ('SignWithContextTo', 'SignPreHashTo'):
                code += bench(method, f'check(b,sk.{method}(out,msg,ctx));octet=out[0]')
        else:
            code += 'ctx:=[]byte("pqc-bench-ctx")\n'
            code += bench('SignWithContextTo',
                          'sig,err:=sk.SignWithOptions(msg,ed448.Options{Context:"pqc-bench-ctx"});check(b,err);copy(out,sig);octet=out[0]')
            code += bench('SignPreHashTo',
                          'sig,err:=sk.SignPreHash(msg,ctx);check(b,err);copy(out,sig);octet=out[0]')
    return code


def source(legacy, direct, baseline_v040=False):
    cases = {path.split('/')[-1]: key_case(path, param, legacy, direct, baseline_v040=baseline_v040)
             for path, param in SEEDS.items()}
    for kind in ('Key', 'DeterministicKey'):
        cases['secretbox'+kind] = (f'sk,err:=secretbox.Generate{kind}();check(b,err);defer sk.Destroy()\n'
                                   + exports('BytesTo', 'Bytes' if legacy else 'ExportRaw', legacy or 'secretbox'+kind in direct))
    cases['hpke'] = ('sk,err:=hpke.MLKEM768().GenerateKey(); check(b,err)\n'
                     'if key,ok:=any(sk).(interface{Destroy()});ok { defer key.Destroy() }\n'
                     + exports('BytesTo', 'Bytes', legacy))
    cases['authbox'] = '''sk,err:=authbox.GenerateSigningKey();check(b,err); defer sk.Destroy()
        r,err:=authbox.GenerateRecipientKey();check(b,err);defer r.Destroy()
        pk:=r.PublicKey();msg:=make([]byte,64);ct,err:=sk.SealTo(pk,msg,nil);check(b,err)
    ''' + bench('SealTo', 'out,err:=sk.SealTo(pk,msg,nil);check(b,err);octet=out[0]') + bench(
        'AppendSealTo', 'out,err:=sk.AppendSealTo(ct[:0],pk,msg,nil);check(b,err);octet=out[0]') + bench(
        'NewWriterTo', 'w,err:=sk.NewWriterTo(io.Discard,pk,nil);check(b,err);check(b,w.Close())')
    packages = [*SEEDS, 'hpke', 'authbox', 'secretbox']
    imports = '\n'.join(f'"gosuda.org/pqc/{p}"' for p in packages)
    body = '\n'.join(f'func BenchmarkAPI_{name}(b *testing.B) {{\n{code}\n}}' for name, code in cases.items())
    return f'''package consumer_test
import ("testing"; "io"; {imports})
var octet byte
var held []byte
func check(b *testing.B, err error) {{ if err!=nil {{b.Fatal(err)}} }}
{body}
'''


def budgets():
    path = Path(__file__).resolve().parents[1] / 'verify/buffer-contracts.json'
    rules = json.loads(path.read_bytes())
    zero = set(rules['required_zero'])
    measured = set(rules['report_only'])
    if len(zero) != 54 or len(measured) != 34 or zero & measured or not rules['reason']:
        raise ValueError('inconsistent buffer contracts')
    return zero, measured, set(rules['direct'])


def validate_budget(results, legacy):
    zero, measured, _ = budgets()
    if results.keys() != zero | measured:
        raise ValueError(f'wrong API benchmark names: {sorted(results.keys() ^ (zero | measured))}')
    if not legacy:
        lost = [k for k in sorted(zero) if results[k]['allocs/op'] or results[k]['B/op']]
        if lost:
            raise ValueError(f'nonzero cost for a required zero-allocation path: {lost}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--legacy', action='store_true')
    mode.add_argument('--baseline-v040', action='store_true')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--benchtime', default='100ms')
    parser.add_argument('--compare', type=Path)
    args = parser.parse_args()
    _, _, direct = budgets()
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp) / 'cost_test.go'
        test.write_text(source(args.legacy, direct, baseline_v040=args.baseline_v040))
        cmd = ['go', 'test', '-run=^$', '-bench=^BenchmarkAPI_', '-benchmem', '-benchtime='+args.benchtime, str(test)]
        run = subprocess.run(cmd, cwd=args.root, stdout=subprocess.PIPE, text=True,
                             env=dict(os.environ, GOWORK='off', CGO_ENABLED='0', GODEBUG='fips140=off'))
        if run.returncode:
            raise SystemExit(run.stdout or 'benchmark build failed')
    results = {}
    for name, ns, size, count in re.findall(r'^BenchmarkAPI_(\S+?)(?:-\d+)?\s+\d+\s+([\d.]+) ns/op\s+(\d+) B/op\s+(\d+) allocs/op', run.stdout, re.M):
        results[name] = {'ns/op': float(ns), 'B/op': int(size), 'allocs/op': int(count)}
    # Retained exports transfer ownership. Their allocation counts are report-only.
    validate_budget(results, args.legacy or args.baseline_v040)
    args.out.write_text(json.dumps(results, sort_keys=True, indent=2) + '\n')
    if args.compare:
        before = json.loads(args.compare.read_text())
        if before.keys() != results.keys():
            raise SystemExit('benchmark coverage differs')
        failed = [name for name, old in before.items() if old['allocs/op'] == 0 and results[name]['allocs/op'] != 0]
        if failed:
            raise SystemExit('lost zero allocation: ' + ', '.join(failed))


if __name__ == '__main__':
    main()
