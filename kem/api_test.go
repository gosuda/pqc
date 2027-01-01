package kem_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/frodo"
	"gosuda.org/pqc/kem/hqc"
	"gosuda.org/pqc/kem/mceliece"
	"gosuda.org/pqc/kem/sntrup"
	"gosuda.org/pqc/rng"
)

type publicKey interface {
	ExportRaw() ([]byte, error)
	Encapsulate() ([]byte, []byte, error)
	EncapsulateWithRNG(rng.Provider) ([]byte, []byte, error)
	AsEncapsulator() (crypto.Encapsulator, error)
	Support(pqc.Operation) pqc.OperationSupport
}

type decapsulation interface {
	Decapsulate([]byte) ([]byte, error)
	DecapsulateTo([]byte, []byte) error
	AsDecapsulator() crypto.Decapsulator
}

type privateKey interface {
	decapsulation
	ExportSeed() ([]byte, error)
	Support(pqc.Operation) pqc.OperationSupport
	Destroy()
}

type keyPair struct {
	privateKey
	public publicKey
}

type sizes interface {
	SeedSize() int
	SharedKeySize() int
	PublicKeySize() int
	CiphertextSize() int
}

type profile struct {
	params     sizes
	generate   func(rng.Provider) (*keyPair, error)
	defaultKey func() (*keyPair, error)
	requests   int
}

func exercise[P sizes, T any, U publicKey, K interface {
	*T
	privateKey
	PublicKey() U
}](params P, generate func(P) (K, error), supplied func(P, rng.Provider) (K, error), requests int) func(*testing.T) {
	pair := func(sk K, err error) (*keyPair, error) {
		if sk == nil {
			return nil, err
		}
		return &keyPair{sk, sk.PublicKey()}, err
	}
	c := profile{
		generate:   func(p rng.Provider) (*keyPair, error) { return pair(supplied(params, p)) },
		defaultKey: func() (*keyPair, error) { return pair(generate(params)) },
		params:     params,
		requests:   requests,
	}
	return func(t *testing.T) {
		t.Run("KeyGenerationProvider", c.keyGeneration)
		t.Run("EncapsulationProvider", c.encapsulation)
		t.Run("StandardAdapters", c.standardAdapters)
	}
}

func TestKEMContracts(t *testing.T) {
	t.Run("Frodo", exercise(frodo.FrodoKEM640SHAKE(), frodo.GenerateKey, frodo.GenerateKeyWithRNG, 2))
	t.Run("HQC", exercise(hqc.HQC1(), hqc.GenerateKey, hqc.GenerateKeyWithRNG, 2))
	t.Run("McEliece", exercise(mceliece.McEliece348864(), mceliece.GenerateKey, mceliece.GenerateKeyWithRNG, 1))
	t.Run("SNTRUP", exercise(sntrup.SNTRUP761(), sntrup.GenerateKey, sntrup.GenerateKeyWithRNG, 1))
}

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

func (c profile) keyGeneration(t *testing.T) {
	var nilProvider *scriptedProvider
	if key, err := c.generate(nilProvider); key != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed nil provider: %v", err)
	}
	p := &scriptedProvider{failAt: 1}
	key, err := c.generate(p)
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
	c.checkKeyGenerationProviderSuccess(t)
}

func (c profile) checkKeyGenerationProviderSuccess(t *testing.T) {
	t.Helper()
	p := new(scriptedProvider)
	key, err := c.generate(p)
	if err != nil {
		t.Fatal(err)
	}
	defer key.Destroy()
	seed, err := key.ExportSeed()
	if err != nil || len(seed) != c.params.SeedSize() || len(p.requests) != 1 {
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

func (c profile) encapsulation(t *testing.T) {
	sk, err := c.defaultKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.public
	if ss, ct, err := pk.EncapsulateWithRNG(nil); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil provider: %v", err)
	}
	p := &scriptedProvider{failAt: c.requests}
	ss, ct, err := pk.EncapsulateWithRNG(p)
	if ss != nil || ct != nil {
		t.Fatal("provider failure returned outputs")
	}
	if fips140.Enforced() {
		checkStrictEncapsulation(t, p, err)
		return
	}
	checkEntropyFailure(t, p, err, c.requests)
	checkEncapsulationProviderSuccess(t, sk)
}

func checkStrictEncapsulation(t *testing.T, p *scriptedProvider, err error) {
	t.Helper()
	if !errors.Is(err, pqc.ErrPolicyViolation) || len(p.requests) != 0 {
		t.Fatalf("strict provider encapsulation: %v, %d requests", err, len(p.requests))
	}
}

func checkEncapsulationProviderSuccess(t *testing.T, sk *keyPair) {
	t.Helper()
	ss, ct, err := sk.public.EncapsulateWithRNG(new(scriptedProvider))
	if err != nil {
		t.Fatal(err)
	}
	got, err := sk.Decapsulate(ct)
	if !bytes.Equal(ss, got) || err != nil {
		t.Fatalf("decapsulation of provider ciphertext: %v", err)
	}
}

func (c profile) standardAdapters(t *testing.T) {
	sk, err := c.defaultKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.public
	checkEncapsulationSupport(t, pk)
	ct := c.checkAdapterRoundTrip(t, sk)
	dec := sk.AsDecapsulator()
	sk.Destroy()
	if s := sk.Support(pqc.OpDecapsulate); s.Allowed || !errors.Is(s.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed decapsulation support: %+v", s)
	}
	if got, err := dec.Decapsulate(ct); got != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("adapter decapsulation after destruction: %v", err)
	}
}

func checkEncapsulationSupport(t *testing.T, pk publicKey) {
	t.Helper()
	if s := pk.Support(pqc.OpEncapsulate); !s.Allowed || s.Backend != pqc.BackendLocal || s.Reason != nil {
		t.Fatalf("encapsulation support: %+v", s)
	}
}

func (c profile) checkAdapterRoundTrip(t *testing.T, sk *keyPair) []byte {
	t.Helper()
	pk := sk.public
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
	c.checkSizes(t, raw, ss, ct)
	got, err := sk.Decapsulate(ct)
	if !bytes.Equal(ss, got) || err != nil {
		t.Fatalf("adapter round trip: %v", err)
	}
	checkInPlaceDecapsulation(t, sk, ct, ss)
	checkNativeCiphertext(t, pk, dec)
	return ct
}

func checkNativeCiphertext(t *testing.T, pk publicKey, dec crypto.Decapsulator) {
	t.Helper()
	local, other, err := pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	got, err := dec.Decapsulate(other)
	if err != nil || !bytes.Equal(got, local) {
		t.Fatalf("native encapsulation to standard decapsulation: %v", err)
	}
}

func checkInPlaceDecapsulation(t *testing.T, sk *keyPair, ct, want []byte) {
	t.Helper()
	for _, offset := range []int{0, 1, len(ct) - len(want)} {
		buf := bytes.Clone(ct)
		out := buf[offset : offset+len(want)]
		if err := sk.DecapsulateTo(out, buf); err != nil || !bytes.Equal(out, want) {
			t.Fatalf("in-place decapsulation at offset %d: %v", offset, err)
		}
	}
}

func (c profile) checkSizes(t *testing.T, raw, ss, ct []byte) {
	t.Helper()
	if len(raw) != c.params.PublicKeySize() || len(ss) != c.params.SharedKeySize() || len(ct) != c.params.CiphertextSize() {
		t.Fatalf("unexpected public key, secret or ciphertext sizes: %d/%d/%d", len(raw), len(ss), len(ct))
	}
}
