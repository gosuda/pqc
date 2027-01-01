package mceliece_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mceliece"
)

type scriptedProvider struct {
	// Retain test buffers only to check wiping after the operation returns.
	requests [][]byte
	failAt   int
}

func (p *scriptedProvider) GenerateRandom(dst []byte) error {
	for i := range dst {
		dst[i] = byte(i + 1)
	}
	p.requests = append(p.requests, dst)
	if len(p.requests) == p.failAt {
		return io.ErrUnexpectedEOF
	}
	return nil
}

func TestKeyGenerationProvider(t *testing.T) {
	params := mceliece.McEliece348864()
	var nilProvider *scriptedProvider
	if key, err := mceliece.GenerateKeyWithRNG(params, nilProvider); key != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed nil provider: %v", err)
	}
	p := &scriptedProvider{failAt: 1}
	key, err := mceliece.GenerateKeyWithRNG(params, p)
	if fips140.Enforced() {
		if key != nil || !errors.Is(err, pqc.ErrPolicyViolation) || len(p.requests) != 0 {
			t.Fatalf("strict provider key generation: %v, %d requests", err, len(p.requests))
		}
		return
	}
	if key != nil {
		key.Destroy()
		t.Fatal("provider failure returned a key")
	}
	checkEntropyFailure(t, p, err, 1)
	checkKeyGenerationProviderSuccess(t, params)
}

func checkKeyGenerationProviderSuccess(t *testing.T, params mceliece.Parameters) {
	t.Helper()
	p := new(scriptedProvider)
	key, err := mceliece.GenerateKeyWithRNG(params, p)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Destroy()
	seed, err := key.ExportSeed()
	if err != nil || len(seed) != params.SeedSize() || len(p.requests) != 1 {
		t.Fatalf("provider key generation: %v, %d requests", err, len(p.requests))
	}
	defer clear(seed)
	for i, b := range seed {
		if b != byte(i+1) {
			t.Fatal("exported seed differs from the provider's output")
		}
	}
}

func checkEntropyFailure(t *testing.T, p *scriptedProvider, err error, requests int) {
	t.Helper()
	if !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, io.ErrUnexpectedEOF) || len(p.requests) != requests {
		t.Fatalf("provider failure: %v, %d requests, want %d", err, len(p.requests), requests)
	}
	for _, buffer := range p.requests {
		for _, b := range buffer {
			if b != 0 {
				t.Fatal("provider scratch retained random bytes")
			}
		}
	}
}

func TestEncapsulationProvider(t *testing.T) {
	sk, err := mceliece.GenerateKey(mceliece.McEliece348864())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	if ss, ct, err := pk.EncapsulateWithRNG(nil); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil provider: %v", err)
	}
	p := &scriptedProvider{failAt: 1}
	ss, ct, err := pk.EncapsulateWithRNG(p)
	if ss != nil || ct != nil {
		t.Fatal("provider failure returned outputs")
	}
	if fips140.Enforced() {
		checkStrictEncapsulation(t, p, err)
		return
	}
	checkEntropyFailure(t, p, err, 1)
	checkEncapsulationProviderSuccess(t, sk)
}

func checkStrictEncapsulation(t *testing.T, p *scriptedProvider, err error) {
	t.Helper()
	if !errors.Is(err, pqc.ErrPolicyViolation) || len(p.requests) != 0 {
		t.Fatalf("strict provider encapsulation: %v, %d requests", err, len(p.requests))
	}
}

func checkEncapsulationProviderSuccess(t *testing.T, sk *mceliece.PrivateKey) {
	t.Helper()
	ss, ct, err := sk.PublicKey().EncapsulateWithRNG(new(scriptedProvider))
	if err != nil {
		t.Fatal(err)
	}
	got, err := sk.Decapsulate(ct)
	if !bytes.Equal(ss, got) || err != nil {
		t.Fatalf("decapsulation of provider ciphertext: %v", err)
	}
}

func TestStandardAdapters(t *testing.T) {
	params := mceliece.McEliece348864()
	sk, err := mceliece.GenerateKey(params)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	checkEncapsulationSupport(t, pk)
	ct := checkAdapterRoundTrip(t, sk)
	dec := sk.AsDecapsulator()
	sk.Destroy()
	if s := sk.Support(pqc.OpDecapsulate); s.Allowed || !errors.Is(s.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed decapsulation support: %+v", s)
	}
	if got, err := dec.Decapsulate(ct); got != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("adapter decapsulation after destruction: %v", err)
	}
}

func checkEncapsulationSupport(t *testing.T, pk *mceliece.PublicKey) {
	t.Helper()
	if s := pk.Support(pqc.OpEncapsulate); !s.Allowed || s.Backend != pqc.BackendLocal || s.Reason != nil {
		t.Fatalf("encapsulation support: %+v", s)
	}
}

func checkAdapterRoundTrip(t *testing.T, sk *mceliece.PrivateKey) []byte {
	t.Helper()
	pk := sk.PublicKey()
	enc, err := pk.AsEncapsulator()
	if err != nil {
		t.Fatal(err)
	}
	dec := sk.AsDecapsulator()
	raw, err := pk.ExportRaw()
	if err != nil || !bytes.Equal(raw, dec.Encapsulator().Bytes()) || !bytes.Equal(raw, enc.Bytes()) {
		t.Fatalf("adapter public key mismatch: %v", err)
	}
	ss, ct := enc.Encapsulate()
	got, err := dec.Decapsulate(ct)
	if !bytes.Equal(ss, got) || err != nil {
		t.Fatalf("adapter round trip: %v", err)
	}
	checkInPlaceDecapsulation(t, sk, ct, ss)
	return ct
}

func checkInPlaceDecapsulation(t *testing.T, sk *mceliece.PrivateKey, ct, want []byte) {
	t.Helper()
	for _, offset := range []int{0, 1, len(ct) - len(want)} {
		buf := bytes.Clone(ct)
		out := buf[offset : offset+len(want)]
		if err := sk.DecapsulateTo(out, buf); err != nil || !bytes.Equal(out, want) {
			t.Fatalf("in-place decapsulation at offset %d: %v", offset, err)
		}
	}
}
