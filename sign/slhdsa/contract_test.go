package slhdsa_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"crypto/sha256"
	"errors"
	"strings"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/slhdsa"
)

func bindMode(t *testing.T, p slhdsa.Parameters, ph pqc.PreHash) slhdsa.Parameters {
	t.Helper()
	b, err := p.WithPreHash(ph)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func TestSLHSignatureModeBinding(t *testing.T) {
	sk, pk, pure := importModeKeys(t)

	msg := []byte("manifest v3")
	sum := sha256.Sum256(msg)
	digest := mustDigest(t, pqc.PreHashSHA256, sum[:])
	wrong := mustDigest(t, pqc.PreHashSHA3_256, sum[:])
	sig := verifyAdapterMode(t, sk, msg, digest)
	if err := pure.Verify(msg, sig); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("pure key accepted HashSLH-DSA signature: %v", err)
	}
	if err := pure.VerifyDigest(digest, sig); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("pure key accepted explicit pre-hash: %v", err)
	}
	if err := pk.VerifyDigest(wrong, sig); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("VerifyDigest accepted conflicting same-length pre-hash: %v", err)
	}
	if _, err := sk.SignDigest(wrong); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SignDigest accepted conflicting same-length pre-hash: %v", err)
	}
}

func importModeKeys(t *testing.T) (*slhdsa.PrivateKey, *slhdsa.PublicKey, *slhdsa.PublicKey) {
	t.Helper()
	base := slhdsa.SLHDSASHA2_128f()
	if _, bound := base.SignatureMode(); bound {
		t.Fatal("raw parameter set unexpectedly bound")
	}
	if _, err := base.WithPreHash(pqc.PreHash(255)); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("unknown hash: %v", err)
	}
	p := bindMode(t, base, pqc.PreHashSHA256)
	sk := importTestKey(t, p)
	assertBinding(t, sk.Parameters(), pqc.PreHashSHA256)
	raw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	pk, err := p.ImportPublicKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	pure, err := bindMode(t, base, pqc.PreHashNone).ImportPublicKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	assertBinding(t, pk.Parameters(), pqc.PreHashSHA256)
	assertBinding(t, pure.Parameters(), pqc.PreHashNone)
	if pk.Equal(pure) {
		t.Fatal("keys with the same bytes but different bindings compare equal")
	}
	return sk, pk, pure
}

func assertBinding(t *testing.T, p slhdsa.Parameters, want pqc.PreHash) {
	t.Helper()
	if ph, bound := p.SignatureMode(); !bound || ph != want {
		t.Fatalf("signature mode = %v, %v, want %v, true", ph, bound, want)
	}
}

func mustDigest(t *testing.T, ph pqc.PreHash, sum []byte) pqc.Digest {
	t.Helper()
	digest, err := pqc.NewDigest(ph, sum)
	if err != nil {
		t.Fatal(err)
	}
	return digest
}

func verifyAdapterMode(t *testing.T, sk *slhdsa.PrivateKey, msg []byte, digest pqc.Digest) []byte {
	t.Helper()
	a := sk.AsSigner()
	pk := sk.PublicKey()
	if !pk.Equal(a.Public()) {
		t.Fatal("adapter lost the key's mode")
	}
	sig, err := a.SignMessage(nil, msg, nil)
	if err != nil {
		t.Fatal(err)
	}
	if err := pk.VerifyDigest(digest, sig); err != nil {
		t.Fatalf("SignMessage did not pre-hash: %v", err)
	}
	raw := digest.Bytes()
	sig, err = a.Sign(nil, raw, crypto.SHA256)
	if err != nil {
		t.Fatal(err)
	}
	if err := pk.Verify(msg, sig); err != nil {
		t.Fatalf("adapter hashed digest again or signed in pure mode: %v", err)
	}
	if _, err := a.Sign(nil, raw, crypto.Hash(0)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("adapter accepted an explicit pure mode: %v", err)
	}
	if _, err := a.SignMessage(nil, msg, crypto.SHA3_256); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("adapter accepted a conflicting pre-hash: %v", err)
	}
	if _, err := a.SignMessage(bytes.NewReader(nil), msg, nil); !errors.Is(err, pqc.ErrRandomSourceNotAllowed) {
		t.Fatalf("adapter accepted a Reader: %v", err)
	}
	return sig
}

func TestSLHExportSeedImmediateConsumption(t *testing.T) {
	p := slhdsa.SLHDSASHA2_128f()
	input := bytes.Repeat([]byte{0xbe, 0x29, 0x13}, p.SeedSize()/3)
	sk, err := p.ImportSeed(input)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	want := sha256.Sum256(input)
	n := testing.AllocsPerRun(32, func() {
		seed, err := sk.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		got := sha256.Sum256(seed)
		clear(seed)
		if got != want {
			t.Fatal("exported bytes do not match the original seed")
		}
	})
	if n != 0 {
		t.Fatalf("ExportSeed allocated %v times for an immediately consumed result", n)
	}
}

type providerFunc func([]byte) error

func (p providerFunc) GenerateRandom(dst []byte) error { return p(dst) }

func TestSLHProviderFailure(t *testing.T) {
	p := slhdsa.SLHDSASHA2_128f()
	var typedNil providerFunc
	if sk, err := slhdsa.GenerateKeyWithRNG(p, typedNil); sk != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("GenerateKeyWithRNG with typed nil = %v", err)
	}
	failure := errors.New("generator failed")
	failing := providerFunc(func(dst []byte) error {
		dst[0] = 42
		return failure
	})
	if sk, err := slhdsa.GenerateKeyWithRNG(p, failing); sk != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, failure) {
		t.Fatalf("GenerateKeyWithRNG on provider failure = %v", err)
	}
	sk := importTestKey(t, p)
	checkProviderFailure(t, sk, failing, failure)
}

func importTestKey(t *testing.T, p slhdsa.Parameters) *slhdsa.PrivateKey {
	t.Helper()
	sk, err := p.ImportSeed(make([]byte, p.SeedSize()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sk.Destroy)
	return sk
}

func checkProviderFailure(t *testing.T, sk *slhdsa.PrivateKey, failing providerFunc, failure error) {
	t.Helper()
	never := providerFunc(func([]byte) error {
		t.Fatal("sign called provider for an invalid context")
		return nil
	})
	msg := []byte("manifest v3")
	if _, err := sk.SignWithOptions(msg, slhdsa.Options{Context: strings.Repeat("x", 256), RNG: never}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("oversized context: %v", err)
	}
	if sig, err := sk.SignWithOptions(msg, slhdsa.Options{RNG: failing}); sig != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, failure) {
		t.Fatalf("SignWithOptions on provider failure = %v", err)
	}
}

func TestSLHProviderDestroy(t *testing.T) {
	sk := importTestKey(t, slhdsa.SLHDSASHA2_128f())
	a := sk.AsSigner()
	msg := []byte("manifest v3")
	destroying := providerFunc(func(dst []byte) error {
		sk.Destroy()
		clear(dst)
		return nil
	})
	if sig, err := sk.SignWithOptions(msg, slhdsa.Options{RNG: destroying}); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("SignWithOptions after provider destroyed key = %v", err)
	}
	if _, err := a.SignMessage(nil, msg, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("borrowed adapter outlived key: %v", err)
	}
	assertDenied(t, sk.Support(pqc.OpSign), pqc.ErrKeyDestroyed)
}

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	p := slhdsa.SLHDSASHA2_128f()
	never := providerFunc(func([]byte) error {
		t.Fatal("policy rejection called external RNG")
		return nil
	})
	if key, err := slhdsa.GenerateKeyWithRNG(p, never); key != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("GenerateKeyWithRNG: %v", err)
	}
	sk, err := slhdsa.GenerateKey(p)
	assertSLHDecision(t, p.Support(pqc.OpGenerateKey), err)
	defer sk.Destroy()
	if sig, err := sk.SignWithOptions(nil, slhdsa.Options{RNG: never}); sig != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("strict signing with provider: %v", err)
	}
	checkSLHProviderRejection(t, sk, never)
	checkSLHRepresentations(t, p, sk)
	checkSLHOperations(t, sk)
}

func assertSLHDecision(t *testing.T, s pqc.OperationSupport, err error) {
	t.Helper()
	if !s.Allowed || s.Reason != nil || s.Backend != pqc.BackendLocal || err != nil {
		t.Fatalf("local operation: support=%+v, actual=%v", s, err)
	}
}

func checkSLHRepresentations(t *testing.T, p slhdsa.Parameters, sk *slhdsa.PrivateKey) {
	t.Helper()
	seed, err := sk.ExportSeed()
	assertSLHDecision(t, sk.Support(pqc.OpExportSeed), err)
	defer clear(seed)
	fromSeed, err := p.ImportSeed(seed)
	assertSLHDecision(t, p.Support(pqc.OpImportSeed), err)
	defer fromSeed.Destroy()
	exp, err := sk.ExportExpanded()
	assertSLHDecision(t, sk.Support(pqc.OpExportExpanded), err)
	defer clear(exp)
	fromExpanded, err := p.ImportExpandedKey(exp)
	assertSLHDecision(t, p.Support(pqc.OpImportExpandedKey), err)
	defer fromExpanded.Destroy()
	if !fromSeed.Equal(fromExpanded) || len(exp) != p.ExpandedPrivateKeySize() {
		t.Fatal("private key representations disagree")
	}
	pub, err := sk.PublicKey().ExportRaw()
	assertSLHDecision(t, sk.PublicKey().Support(pqc.OpExportRaw), err)
	roundTrip, err := p.ImportPublicKey(pub)
	assertSLHDecision(t, p.Support(pqc.OpImportPublicKey), err)
	if !roundTrip.Equal(sk.PublicKey()) {
		t.Fatal("public key differs after import")
	}
}

func checkSLHOperations(t *testing.T, sk *slhdsa.PrivateKey) {
	t.Helper()
	pk := sk.PublicKey()
	sig, err := sk.Sign(nil)
	assertSLHDecision(t, sk.Support(pqc.OpSign), err)
	assertSLHDecision(t, pk.Support(pqc.OpVerify), pk.Verify(nil, sig))
	sig, err = sk.SignDeterministic(nil)
	assertSLHDecision(t, sk.Support(pqc.OpSignDeterministic), err)
	assertSLHDecision(t, pk.Support(pqc.OpVerify), pk.Verify(nil, sig))
	sum := sha256.Sum256(nil)
	d, err := pqc.NewDigest(pqc.PreHashSHA256, sum[:])
	if err != nil {
		t.Fatal(err)
	}
	sig, err = sk.SignDigest(d)
	assertSLHDecision(t, sk.Support(pqc.OpSignDigest), err)
	assertSLHDecision(t, pk.Support(pqc.OpVerifyDigest), pk.VerifyDigest(d, sig))
}

func assertDenied(t *testing.T, s pqc.OperationSupport, want error) {
	t.Helper()
	if s.Allowed || !errors.Is(s.Reason, want) {
		t.Fatalf("support = %+v, want denied with %v", s, want)
	}
}

func checkSLHProviderRejection(t *testing.T, sk *slhdsa.PrivateKey, never providerFunc) {
	t.Helper()
	opts := slhdsa.Options{RNG: never}
	sum := sha256.Sum256(nil)
	digest, err := pqc.NewDigest(pqc.PreHashSHA256, sum[:])
	if err != nil {
		t.Fatal(err)
	}
	if sig, err := sk.SignDigestWithOptions(digest, opts); sig != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("digest provider: %v", err)
	}
	if sig, err := sk.SignDeterministicWithOptions(nil, opts); sig != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("deterministic provider: %v", err)
	}
	reader := bytes.NewReader(make([]byte, 32))
	if _, err := sk.AsSigner().Sign(reader, nil, nil); !errors.Is(err, pqc.ErrRandomSourceNotAllowed) || reader.Len() != 32 {
		t.Fatalf("adapter reader: %v", err)
	}
}
