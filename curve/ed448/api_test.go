package ed448_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
)

type ed448Provider struct {
	seed []byte
	err  error
	n    int
}

func (p *ed448Provider) GenerateRandom(dst []byte) error {
	p.n++
	copy(dst, p.seed)
	return p.err
}

func TestGenerateKeyWithRNG(t *testing.T) {
	var nilProvider *ed448Provider
	if sk, err := ed448.GenerateKeyWithRNG(nilProvider); sk != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed-nil provider: key=%v err=%v", sk != nil, err)
	}
	seed := bytes.Repeat([]byte{0x35}, ed448.SeedSize)
	p := &ed448Provider{seed: seed}
	sk, err := ed448.GenerateKeyWithRNG(p)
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

func checkProviderFailure(t *testing.T, p *ed448Provider) {
	t.Helper()
	p.err = io.ErrUnexpectedEOF
	if failed, err := ed448.GenerateKeyWithRNG(p); failed != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, p.err) {
		t.Fatalf("partial entropy failure: key=%v err=%v", failed != nil, err)
	}
}

func checkGeneratedSeed(t *testing.T, sk *ed448.PrivateKey, seed []byte) {
	t.Helper()
	got, err := sk.ExportSeed()
	if err != nil || !bytes.Equal(got, seed) {
		t.Fatalf("key seed differs from supplied seed: err=%v", err)
	}
	pqc.ClearBytes(got)
}

type rejectedReader struct{ called bool }

func (r *rejectedReader) Read([]byte) (int, error) {
	r.called = true
	return 0, io.ErrUnexpectedEOF
}

func TestBorrowedSignerReaderAndLifetime(t *testing.T) {
	sk, err := ed448.ImportSeed(make([]byte, ed448.SeedSize))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	a := sk.AsSigner()
	msg := []byte("reader policy")
	checkSignerReaderPolicy(t, a, msg)
	if s := sk.Support(pqc.OpSign); !s.Allowed || s.Backend != pqc.BackendLocal || s.Reason != nil {
		t.Fatalf("live sign support = %+v", s)
	}
	sk.Destroy()
	if sig, err := a.Sign(nil, msg, nil); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("borrowed signer after Destroy: err=%v", err)
	}
	if s := sk.Support(pqc.OpSign); s.Allowed || !errors.Is(s.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed sign support = %+v", s)
	}
}

func checkSignerReaderPolicy(t *testing.T, a crypto.MessageSigner, msg []byte) {
	t.Helper()
	r := new(rejectedReader)
	if sig, err := a.Sign(r, msg, nil); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) || r.called {
		t.Fatalf("Sign accepted or read a custom reader: err=%v called=%v", err, r.called)
	}
	if sig, err := a.SignMessage(r, msg, nil); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) || r.called {
		t.Fatalf("SignMessage accepted or read a custom reader: err=%v called=%v", err, r.called)
	}
	if sig, err := a.Sign(nil, msg, &ed448.SignerOptions{PreHash: true}); sig != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Sign accepted wrong Ed448ph digest length: err=%v", err)
	}
}

func TestEd448ContextModes(t *testing.T) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	msg := []byte("record")
	ctx := "v3"
	pure, err := sk.SignWithOptions(msg, ed448.Options{Context: ctx})
	if err != nil || pk.VerifyContext(msg, pure, ctx) != nil {
		t.Fatalf("pure: %v", err)
	}
	pre, err := sk.SignPreHash(msg, []byte(ctx))
	if err != nil || pk.VerifyPreHash(msg, pre, []byte(ctx)) != nil {
		t.Fatalf("prehash: %v", err)
	}
	if pk.VerifyContext(msg, pre, ctx) == nil || pk.VerifyPreHash(msg, pure, []byte(ctx)) == nil {
		t.Fatal("signature verified in a different domain")
	}
}

func TestEd448SignZeroAllocs(t *testing.T) {
	sk, err := ed448.ImportSeed(make([]byte, ed448.SeedSize))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	msg := []byte("zero-alloc ed448 signature message")
	const ctxStr = "zero-alloc-ctx"
	ctxBytes := []byte(ctxStr)

	var sig [ed448.SignatureSize]byte
	if allocs := testing.AllocsPerRun(20, func() {
		out, err := sk.Sign(msg)
		if err != nil {
			t.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("Sign allocs = %v, want 0", allocs)
	}
	if err := pk.Verify(msg, sig[:]); err != nil {
		t.Fatalf("Verify(Sign): %v", err)
	}

	opts := ed448.Options{Context: ctxStr}
	if allocs := testing.AllocsPerRun(20, func() {
		out, err := sk.SignWithOptions(msg, opts)
		if err != nil {
			t.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("SignWithOptions allocs = %v, want 0", allocs)
	}
	if err := pk.VerifyContext(msg, sig[:], ctxStr); err != nil {
		t.Fatalf("VerifyContext(SignWithOptions): %v", err)
	}

	if allocs := testing.AllocsPerRun(20, func() {
		out, err := sk.SignPreHash(msg, ctxBytes)
		if err != nil {
			t.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("SignPreHash allocs = %v, want 0", allocs)
	}
	if err := pk.VerifyPreHash(msg, sig[:], ctxBytes); err != nil {
		t.Fatalf("VerifyPreHash(SignPreHash): %v", err)
	}
}
