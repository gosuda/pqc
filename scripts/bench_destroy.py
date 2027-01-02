#!/usr/bin/env python3
"""Measure read-lock contention and exclusive cleanup in a disposable test overlay."""

import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = '''package PACKAGE

import (
    "testing"
    "sync"
)

func BenchmarkDestroyPhases(b *testing.B) {
    waiting, clearing = 0, 0
    for range b.N {
        sk,err:=GenerateKey(PARAM())
        if err!=nil {b.Fatal(err)}
        SETUP
        started = make(chan struct{})
        var wg sync.WaitGroup
        wg.Go(func(){
            if _,err:=sk.METHOD(INPUT);err!=nil {b.Error(err)}
        })
        <-started
        sk.Destroy()
        wg.Wait()
    }
    b.ReportMetric(float64(waiting.Nanoseconds())/float64(b.N),"lock-ns/op")
    b.ReportMetric(float64(clearing.Nanoseconds())/float64(b.N),"cleanup-ns/op")
}
'''


def inject(text, function, anchor, replacement):
    start = text.index('func (sk *PrivateKey) ' + function + '(')
    end = text.index('\n}', start)
    method = text[start:end]
    if method.count(anchor) != 1:
        raise ValueError(f'unexpected {function} lock boundary')
    return text[:start] + method.replace(anchor, replacement) + text[end:]


def measure(package, params, method, reader, setup, value):
    directory = ROOT / package
    name = directory.name
    test = TEMPLATE.replace('PACKAGE', name).replace('PARAM', params).replace('SETUP', setup)
    test = test.replace('METHOD', method).replace('INPUT', value)
    observer = 'package ' + name + '''
import "time"
var started chan struct{}
var waiting, clearing time.Duration
var acquired, requested time.Time

func startDestroyMeasurement() { requested=time.Now() }
func acquiredDestroyLock() { acquired=time.Now(); waiting+=acquired.Sub(requested) }
func endDestroyMeasurement() { clearing+=time.Since(acquired) }
'''
    destroy = directory / (name + '.go')
    source = inject(destroy.read_text(), 'Destroy', 'sk.mu.Lock()\n\tdefer sk.mu.Unlock()',
                    'startDestroyMeasurement(); sk.mu.Lock(); acquiredDestroyLock()\n'
                    '\tdefer sk.mu.Unlock(); defer endDestroyMeasurement()')
    read_path = directory / ('sign.go' if name == 'mldsa' else 'mlkem.go')
    files = {directory / 'destroy_measurement_test.go': test, directory / 'destroy_observer.go': observer,
             destroy: source}
    current = files[read_path] if read_path in files else read_path.read_text()
    files[read_path] = inject(current, reader, 'sk.mu.RLock()', 'sk.mu.RLock(); close(started)')
    with tempfile.TemporaryDirectory() as tmp:
        overlay = {}
        for path, data in files.items():
            target = Path(tmp) / path.name
            target.write_text(data)
            overlay[str(path)] = str(target)
        config = Path(tmp) / 'overlay.json'
        config.write_text(json.dumps({'Replace': overlay}))
        subprocess.run(['go', 'test', '-overlay=' + str(config), '-run=^$', '-bench=^BenchmarkDestroyPhases$',
                        '-benchtime=100x', '-benchmem', './' + package], cwd=ROOT, check=True)


if __name__ == '__main__':
    measure('sign/mldsa', 'MLDSA65', 'Sign', 'signChecked', '', '[]byte("test")')
    measure('kem/mlkem', 'MLKEM768', 'Decapsulate', 'Decapsulate',
            'ss,ct,err:=sk.PublicKey().Encapsulate(); if err!=nil {b.Fatal(err)}; clear(ss)', 'ct')
