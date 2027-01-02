package secretbox_test

import (
	"bytes"
	"strconv"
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
	for _, aadLen := range []int{3, 214, 215} {
		t.Run(strconv.Itoa(aadLen), func(t *testing.T) {
			seal, open := measureAppendAllocs(t, k, aadLen)
			t.Logf("AAD %d: AppendSeal %.0f, AppendOpen %.0f heap allocs/op", aadLen, seal, open)
			if aadLen <= 214 && (seal != 0 || open != 0) {
				t.Errorf("want zero allocations through AAD length 214")
			}
		})
	}
}

func measureAppendAllocs(t *testing.T, k *secretbox.Key, aadLen int) (seal, open float64) {
	t.Helper()
	pt := bytes.Repeat([]byte{0x42}, 1024)
	aad := make([]byte, aadLen)
	ctBuf := make([]byte, len(pt)+k.Overhead())
	ptBuf := make([]byte, len(pt))
	seal = testing.AllocsPerRun(50, func() {
		if _, err := k.AppendSeal(ctBuf[:0], pt, aad); err != nil {
			t.Fatal(err)
		}
	})
	open = testing.AllocsPerRun(50, func() {
		if _, err := k.AppendOpen(ptBuf[:0], ctBuf, aad); err != nil {
			t.Fatal(err)
		}
	})
	if !bytes.Equal(ptBuf, pt) {
		t.Fatal("AppendOpen returned different plaintext")
	}
	return seal, open
}

func TestExportRawImmediateConsumptionAllocs(t *testing.T) {
	if raceDetectorEnabled {
		t.Skip("race detector instrumentation adds heap allocations")
	}
	raw := bytes.Repeat([]byte{0x9a}, secretbox.KeySize)
	k, err := secretbox.Default().ImportKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	defer k.Destroy()
	dk, err := secretbox.ImportDeterministicKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	defer dk.Destroy()
	if allocs := testing.AllocsPerRun(50, func() {
		out, err := k.ExportRaw()
		if err != nil || !bytes.Equal(out, raw) {
			t.Fatalf("Key.ExportRaw returned incorrect data: %v", err)
		}
		clear(out)
	}); allocs != 0 {
		t.Errorf("Key.ExportRaw immediate consumption: %g allocs, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(50, func() {
		out, err := dk.ExportRaw()
		if err != nil || !bytes.Equal(out, raw) {
			t.Fatalf("DeterministicKey.ExportRaw returned incorrect data: %v", err)
		}
		clear(out)
	}); allocs != 0 {
		t.Errorf("DeterministicKey.ExportRaw immediate consumption: %g allocs, want 0", allocs)
	}
}
