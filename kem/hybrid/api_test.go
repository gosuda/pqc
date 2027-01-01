package hybrid_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
	"gosuda.org/pqc/kem/hybrid/openssh"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/rng"
)

type publicKey interface {
	ExportRaw() ([]byte, error)
	Encapsulate() ([]byte, []byte, error)
	EncapsulateWithRNG(rng.Provider) ([]byte, []byte, error)
	AsEncapsulator() (crypto.Encapsulator, error)
	Support(pqc.Operation) pqc.OperationSupport
}

type privateKey interface {
	Decapsulate([]byte) ([]byte, error)
	ExportSeed() ([]byte, error)
	AsDecapsulator() crypto.Decapsulator
	Support(pqc.Operation) pqc.OperationSupport
	Destroy()
}

type keyPair struct {
	pub  publicKey
	priv privateKey
}

type suite struct {
	name         string
	support      func(pqc.Operation) pqc.OperationSupport
	generate     func(rng.Provider) (keyPair, error)
	importPublic func([]byte) (publicKey, error)
	importSeed   func([]byte) (keyPair, error)
	stdMLKEM     bool
	x25519       bool
}

func xwingSuite() suite {
	return suite{
		name: "xwing", support: xwing.Support, stdMLKEM: true, x25519: true,
		generate: func(p rng.Provider) (keyPair, error) {
			sk, err := xwing.GenerateKeyWithRNG(p)
			if err != nil {
				return keyPair{}, err
			}
			return keyPair{sk.PublicKey(), sk}, nil
		},
		importPublic: func(raw []byte) (publicKey, error) { return xwing.ImportPublicKey(raw) },
		importSeed: func(seed []byte) (keyPair, error) {
			sk, err := xwing.ImportSeed(seed)
			if err != nil {
				return keyPair{}, err
			}
			return keyPair{sk.PublicKey(), sk}, nil
		},
	}
}

func opensshSuite() suite {
	return suite{
		name: "openssh", support: openssh.Support, x25519: true,
		generate: func(p rng.Provider) (keyPair, error) {
			sk, err := openssh.GenerateKeyWithRNG(p)
			if err != nil {
				return keyPair{}, err
			}
			return keyPair{sk.PublicKey(), sk}, nil
		},
		importPublic: func(raw []byte) (publicKey, error) { return openssh.ImportPublicKey(raw) },
		importSeed: func(seed []byte) (keyPair, error) {
			sk, err := openssh.ImportSeed(seed)
			if err != nil {
				return keyPair{}, err
			}
			return keyPair{sk.PublicKey(), sk}, nil
		},
	}
}

func mlkemecdhSuite(params mlkemecdh.Parameters) suite {
	return suite{
		name: params.String(), support: params.Support, stdMLKEM: true,
		generate: func(p rng.Provider) (keyPair, error) {
			sk, err := mlkemecdh.GenerateKeyWithRNG(params, p)
			if err != nil {
				return keyPair{}, err
			}
			return keyPair{sk.PublicKey(), sk}, nil
		},
		importPublic: func(raw []byte) (publicKey, error) { return params.ImportPublicKey(raw) },
		importSeed: func(seed []byte) (keyPair, error) {
			sk, err := params.ImportSeed(seed)
			if err != nil {
				return keyPair{}, err
			}
			return keyPair{sk.PublicKey(), sk}, nil
		},
	}
}

func hybridSuites() []suite {
	return []suite{xwingSuite(), opensshSuite(), mlkemecdhSuite(mlkemecdh.MLKEM768P256()), mlkemecdhSuite(mlkemecdh.MLKEM1024P384())}
}

type scriptedProvider struct {
	calls  int
	failAt int
}

func (p *scriptedProvider) GenerateRandom(dst []byte) error {
	p.calls++
	dst[0] = byte(p.calls)
	if p.calls == p.failAt {
		return io.ErrUnexpectedEOF
	}
	for i := range dst {
		dst[i] = byte(i + p.calls)
	}
	return nil
}

func TestHybridProviderAndAdapter(t *testing.T) {
	for _, s := range hybridSuites() {
		t.Run(s.name, func(t *testing.T) {
			if fips140.Enforced() {
				checkStrictHybridAPI(t, s)
				return
			}
			pair := generateFromProvider(t, s)
			defer pair.priv.Destroy()
			pk := reimportPublic(t, s, pair.pub)
			checkProviderEncapsulation(t, s, pk, pair.priv)
			if fips140.Enabled() {
				checkAdapterUnavailable(t, pk, pair.priv)
				checkNativeRoundTrip(t, pk, pair.priv)
				return
			}
			checkAdapterRoundTrip(t, pk, pair.priv)
		})
	}
}

func checkKeyProviderRejection(t *testing.T, s suite) {
	t.Helper()
	var typedNil *scriptedProvider
	if pair, err := s.generate(typedNil); pair.priv != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed nil key provider: %v", err)
	}
	failing := &scriptedProvider{failAt: 1}
	if pair, err := s.generate(failing); pair.priv != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, io.ErrUnexpectedEOF) {
		t.Fatalf("key generation with partial entropy: %v", err)
	}
}

func generateFromProvider(t *testing.T, s suite) keyPair {
	t.Helper()
	checkKeyProviderRejection(t, s)
	provider := new(scriptedProvider)
	pair, err := s.generate(provider)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if provider.calls != 1 {
			t.Errorf("key generation provider reused by a later operation: %d calls", provider.calls)
		}
	})
	seed, err := pair.priv.ExportSeed()
	if want := scriptedSeed(); err != nil || !bytes.Equal(seed, want[:]) || provider.calls != 1 {
		t.Fatalf("key generation did not use exactly the supplied seed: calls=%d err=%v", provider.calls, err)
	}
	return pair
}

func scriptedSeed() [32]byte {
	var seed [32]byte
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	return seed
}

func reimportPublic(t *testing.T, s suite, pk publicKey) publicKey {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	imported, err := s.importPublic(raw)
	if err != nil {
		t.Fatal(err)
	}
	first := raw[0]
	raw[0] ^= 0xff
	got, err := imported.ExportRaw()
	if err != nil || got[0] != first || !bytes.Equal(got[1:], raw[1:]) {
		t.Fatalf("public key retained the caller's backing array: %v", err)
	}
	return imported
}

func checkEncapProviderRejection(t *testing.T, pk publicKey, delegated bool) {
	t.Helper()
	var typedNil *scriptedProvider
	if ss, ct, err := pk.EncapsulateWithRNG(typedNil); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed nil encapsulation provider: %v", err)
	}
	p := &scriptedProvider{failAt: 2}
	ss, ct, err := pk.EncapsulateWithRNG(p)
	if ss != nil || ct != nil {
		t.Fatal("encapsulation returned output on a rejected provider")
	}
	checkEncapEntropyError(t, err, p.calls, delegated)
}

func checkEncapEntropyError(t *testing.T, err error, calls int, delegated bool) {
	t.Helper()
	if delegated {
		if calls != 0 || !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("delegated encapsulation consumed entropy: calls=%d err=%v", calls, err)
		}
		return
	}
	if calls != 2 || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, io.ErrUnexpectedEOF) {
		t.Fatalf("second component entropy failure did not stop encapsulation: calls=%d err=%v", calls, err)
	}
}

func checkProviderEncapsulation(t *testing.T, s suite, pk publicKey, sk privateKey) {
	t.Helper()
	delegated := s.stdMLKEM && fips140.Enabled()
	checkEncapProviderRejection(t, pk, delegated)
	if delegated {
		return
	}
	ss, ct, err := pk.EncapsulateWithRNG(new(scriptedProvider))
	if err != nil {
		t.Fatal(err)
	}
	ss2, ct2, err := pk.EncapsulateWithRNG(new(scriptedProvider))
	if err != nil || !bytes.Equal(ss, ss2) || !bytes.Equal(ct, ct2) {
		t.Fatalf("encapsulation used randomness other than the supplied source: %v", err)
	}
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("provider ciphertext failed decapsulation: %v", err)
	}
}

func checkAdapterRoundTrip(t *testing.T, pk publicKey, sk privateKey) {
	t.Helper()
	enc, err := pk.AsEncapsulator()
	if err != nil {
		t.Fatal(err)
	}
	dec := sk.AsDecapsulator()
	checkAdapterKeys(t, pk, enc, dec)
	ss, ct := enc.Encapsulate()
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("native open of standard encapsulation: %v", err)
	}
	ss, ct, err = pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	if got, err := dec.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("standard open of native encapsulation: %v", err)
	}
	checkDestroyedAdapter(t, sk, dec, ct)
}

func checkAdapterKeys(t *testing.T, pk publicKey, enc crypto.Encapsulator, dec crypto.Decapsulator) {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil || dec == nil || !bytes.Equal(enc.Bytes(), raw) || !bytes.Equal(dec.Encapsulator().Bytes(), raw) {
		t.Fatalf("standard adapter public key mismatch: %v", err)
	}
	clear(enc.Bytes())
	clear(dec.Encapsulator().Bytes())
	if !bytes.Equal(enc.Bytes(), raw) || !bytes.Equal(dec.Encapsulator().Bytes(), raw) {
		t.Fatal("adapter exports alias stored key bytes")
	}
}

func checkDestroyedAdapter(t *testing.T, sk privateKey, dec crypto.Decapsulator, ct []byte) {
	t.Helper()
	sk.Destroy()
	if got, err := dec.Decapsulate(ct); got != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("existing adapter outlived the destroyed key: %v", err)
	}
	for _, op := range []pqc.Operation{pqc.OpDecapsulate, pqc.OpExportSeed} {
		if s := sk.Support(op); s.Allowed || !errors.Is(s.Reason, pqc.ErrKeyDestroyed) {
			t.Fatalf("operation %d supported after destruction: %+v", op, s)
		}
	}
}

func TestFIPS140OnlyContractHybridAPI(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires strict FIPS enforcement")
	}
	for _, s := range hybridSuites() {
		t.Run(s.name, func(t *testing.T) { checkStrictHybridAPI(t, s) })
	}
}

func checkStrictHybridAPI(t *testing.T, s suite) {
	t.Helper()
	p := new(scriptedProvider)
	if pair, err := s.generate(p); pair.priv != nil || p.calls != 0 || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("external key generation consumed entropy or returned a key: calls=%d err=%v", p.calls, err)
	}
	if s.x25519 {
		checkStrictX25519(t, s)
		return
	}
	seed := scriptedSeed()
	pair, err := s.importSeed(seed[:])
	if err != nil {
		t.Fatal(err)
	}
	defer pair.priv.Destroy()
	checkStrictNISTKey(t, pair, p)
}

func checkStrictX25519(t *testing.T, s suite) {
	t.Helper()
	checkStrictProviderPrecedence(t, s)
	seed := scriptedSeed()
	if pair, err := s.importSeed(seed[:]); pair.priv != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("strict X25519 import: %v", err)
	}
	if support := s.support(pqc.OpImportSeed); support.Allowed || !errors.Is(support.Reason, pqc.ErrUnsupportedSuite) {
		t.Fatalf("strict X25519 support: %+v", support)
	}
}

func checkStrictProviderPrecedence(t *testing.T, s suite) {
	t.Helper()
	// Strict mode won't import either X25519 key. Check refusal on the
	// zero value as well, without constructing a key outside the policy.
	var pk publicKey = new(xwing.PublicKey)
	size := xwing.PublicKeySize
	if s.name == "openssh" {
		pk = new(openssh.PublicKey)
		size = openssh.PublicKeySize
	}
	if _, err := s.importPublic(make([]byte, size)); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("strict public import: %v", err)
	}
	p := new(scriptedProvider)
	ss, ct, err := pk.EncapsulateWithRNG(p)
	if ss != nil || ct != nil || !errors.Is(err, pqc.ErrPolicyViolation) || p.calls != 0 {
		t.Fatalf("strict provider precedence: calls=%d err=%v", p.calls, err)
	}
}

func checkStrictNISTKey(t *testing.T, pair keyPair, p *scriptedProvider) {
	t.Helper()
	if ss, ct, err := pair.pub.EncapsulateWithRNG(p); ss != nil || ct != nil || p.calls != 0 || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("external encapsulation consumed entropy or returned output: calls=%d err=%v", p.calls, err)
	}
	if s := pair.pub.Support(pqc.OpEncapsulate); !s.Allowed || s.Reason != nil || s.Backend != pqc.BackendStandard {
		t.Fatalf("strict NIST encapsulation support: %+v", s)
	}
	checkAdapterUnavailable(t, pair.pub, pair.priv)
	checkNativeRoundTrip(t, pair.pub, pair.priv)
}

func checkAdapterUnavailable(t *testing.T, pk publicKey, sk privateKey) {
	t.Helper()
	if a, err := pk.AsEncapsulator(); a != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("standard public conversion in FIPS mode: %v", err)
	}
	if sk.AsDecapsulator() != nil {
		t.Fatal("standard private conversion succeeded without a supported encapsulator")
	}
}

func checkNativeRoundTrip(t *testing.T, pk publicKey, sk privateKey) {
	t.Helper()
	ss, ct, err := pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("native round trip: %v", err)
	}
}
