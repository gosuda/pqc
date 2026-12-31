package secretbox_test

import (
	"testing"

	"gosuda.org/pqc/secretbox"
)

func BenchmarkSecretBox(b *testing.B) {
	pt := make([]byte, 4096)
	aad := []byte("bench-aad")
	suites := []struct {
		name string
		s    secretbox.Suite
	}{
		{"AEGIS256CMT", secretbox.Default()},
		{"XAES256GCMCTX", secretbox.NIST()},
		{"XChaCha20CTX", secretbox.Alternative()},
	}
	for _, tc := range suites {
		k, _ := tc.s.GenerateKey()
		ctBuf := make([]byte, 0, len(pt)+128)
		ptBuf := make([]byte, 0, len(pt))
		ct, _ := k.Seal(pt, aad)
		b.Run(tc.name+"/AppendSeal", func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(len(pt)))
			for b.Loop() {
				var err error
				ctBuf, err = k.AppendSeal(ctBuf[:0], pt, aad)
				if err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(tc.name+"/AppendOpen", func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(len(pt)))
			for b.Loop() {
				var err error
				ptBuf, err = k.AppendOpen(ptBuf[:0], ct, aad)
				if err != nil {
					b.Fatal(err)
				}
			}
		})
		k.Destroy()
	}
}

func TestZeroAllocAEGIS256CMT(t *testing.T) {
	if raceDetectorEnabled {
		t.Skip("race detector instrumentation adds heap allocations")
	}
	k, err := secretbox.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer k.Destroy()
	pt := make([]byte, 1024)
	aad := []byte("aad")
	ctBuf := make([]byte, 0, len(pt)+128)
	ptBuf := make([]byte, 0, len(pt))
	if allocs := testing.AllocsPerRun(50, func() {
		var err error
		ctBuf, err = k.AppendSeal(ctBuf[:0], pt, aad)
		if err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("AppendSeal AEGIS-256-CMT allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(50, func() {
		var err error
		ptBuf, err = k.AppendOpen(ptBuf[:0], ctBuf, aad)
		if err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("AppendOpen AEGIS-256-CMT allocs = %v, want 0", allocs)
	}
}
