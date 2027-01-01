package x448_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
)

type x448Provider struct {
	seed []byte
	err  error
	n    int
}

func (p *x448Provider) GenerateRandom(dst []byte) error {
	p.n++
	copy(dst, p.seed)
	return p.err
}

func TestGenerateKeyWithRNG(t *testing.T) {
	if sk, err := x448.GenerateKeyWithRNG(nil); sk != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil provider: key=%v err=%v", sk != nil, err)
	}
	seed := bytes.Repeat([]byte{0x37}, x448.SeedSize)
	p := &x448Provider{seed: seed}
	sk, err := x448.GenerateKeyWithRNG(p)
	if fips140.Enforced() {
		if sk != nil || !errors.Is(err, pqc.ErrPolicyViolation) || p.n != 0 {
			t.Fatalf("strict policy: key=%v err=%v requests=%d", sk != nil, err, p.n)
		}
		return
	}
	if err != nil || p.n != 1 {
		t.Fatalf("key generation: err=%v requests=%d", err, p.n)
	}
	defer sk.Destroy()
	checkGeneratedSeed(t, sk, seed)
	checkProviderFailure(t, p)
}

func checkProviderFailure(t *testing.T, p *x448Provider) {
	t.Helper()
	p.err = io.ErrUnexpectedEOF
	if failed, err := x448.GenerateKeyWithRNG(p); failed != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, p.err) {
		t.Fatalf("partial entropy failure: key=%v err=%v", failed != nil, err)
	}
}

func checkGeneratedSeed(t *testing.T, sk *x448.PrivateKey, seed []byte) {
	t.Helper()
	got, err := sk.ExportSeed()
	if err != nil || !bytes.Equal(got, seed) {
		t.Fatalf("unclamped key seed differs from supplied seed: err=%v", err)
	}
	pqc.ClearBytes(got)
}

func TestECDHToUsesImportedPointAfterBufferReuse(t *testing.T) {
	sk, err := x448.ImportSeed(make([]byte, x448.SeedSize))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	buf := make([]byte, x448.PublicKeySize)
	buf[0] = 5 // RFC 7748 basepoint
	pk, err := x448.ImportPublicKey(buf)
	if err != nil {
		t.Fatal(err)
	}
	want, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	if err := sk.ECDHTo(buf, pk); err != nil || !bytes.Equal(buf, want) {
		t.Fatalf("reused input buffer: output=%x err=%v", buf, err)
	}
	checkECDHToReusedBuffer(t, sk, pk, ecdhBuffers{dst: buf, want: want})
	checkECDHSupport(t, sk)
}

func checkECDHSupport(t *testing.T, sk *x448.PrivateKey) {
	t.Helper()
	if s := sk.Support(pqc.OpECDH); !s.Allowed || s.Backend != pqc.BackendLocal || s.Reason != nil {
		t.Fatalf("live ECDH support = %+v", s)
	}
	sk.Destroy()
	if s := sk.Support(pqc.OpECDH); s.Allowed || !errors.Is(s.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ECDH support = %+v", s)
	}
}

type ecdhBuffers struct{ dst, want []byte }

func checkECDHToReusedBuffer(t *testing.T, sk *x448.PrivateKey, pk *x448.PublicKey, bufs ecdhBuffers) {
	t.Helper()
	buf, want := bufs.dst, bufs.want
	if err := sk.ECDHTo(buf, pk); err != nil || !bytes.Equal(buf, want) {
		t.Fatalf("second use with overwritten input: output=%x err=%v", buf, err)
	}
	low, err := x448.ImportPublicKey(make([]byte, x448.PublicKeySize))
	if err != nil {
		t.Fatal(err)
	}
	if err := sk.ECDHTo(buf, low); !errors.Is(err, pqc.ErrInvalidKey) || !bytes.Equal(buf, want) {
		t.Fatalf("rejected ECDH changed dst or returned incorrect error: %v", err)
	}
}
