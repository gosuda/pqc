package mldsa

import (
	"bytes"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha256"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func skUsesStdlib(sk *PrivateKey) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.std.usesStdlib()
}

func skHasCleanroomBuffers(sk *PrivateKey) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.skLen != 0 {
		return true
	}
	for _, b := range sk.skRaw {
		if b != 0 {
			return true
		}
	}
	for _, b := range sk.expanded.key {
		if b != 0 {
			return true
		}
	}
	for _, b := range sk.expanded.rho {
		if b != 0 {
			return true
		}
	}
	return false
}

func verifyDefaultVerifiedCore(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	defer sk.Destroy()
	if skUsesStdlib(sk) || sk.PublicKey().std.usesStdlib() {
		t.Fatalf("%s default key unexpectedly delegated to stdlib", params)
	}
	pkParsed, err := NewPublicKey(params, sk.PublicKey().Bytes())
	if err != nil {
		t.Fatalf("%s NewPublicKey: %v", params, err)
	}
	if pkParsed.std.usesStdlib() {
		t.Fatalf("%s parsed default public key unexpectedly delegated to stdlib", params)
	}
	sig, err := sk.SignDeterministic([]byte("verified-core-check"), nil)
	if err != nil {
		t.Fatalf("%s SignDeterministic: %v", params, err)
	}
	if err := Verify(pkParsed, []byte("verified-core-check"), sig, nil); err != nil {
		t.Fatalf("%s Verify: %v", params, err)
	}
}

func TestDefaultUsesVerifiedCore(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("fips140 enabled in this run; verified by TestFIPS140UsesStdlib")
	}
	for _, params := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		verifyDefaultVerifiedCore(t, params)
	}
}

func verifyFIPSStdlibAttributes(t *testing.T, params Parameters, sk *PrivateKey) []byte {
	t.Helper()
	if !skUsesStdlib(sk) || !sk.PublicKey().std.usesStdlib() {
		t.Fatalf("%s FIPS 140 key did not delegate to stdlib", params)
	}
	if skHasCleanroomBuffers(sk) {
		t.Fatalf("%s FIPS 140 key unexpectedly populated cleanroom secret buffers", params)
	}
	if _, err := sk.ExpandedBytes(); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s FIPS 140 ExpandedBytes err = %v, want ErrUnsupportedSuite", params, err)
	}
	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("%s Seed: %v", params, err)
	}
	return seed
}

func verifyFIPSStdlibSignModes(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	msg := []byte("fips140-check")
	verifyFIPSStdlibPure(t, params, sk, msg)
	verifyFIPSStdlibMu(t, params, sk)
	verifyFIPSStdlibPreHash(t, params, sk, msg)
}

func verifyFIPSStdlibPure(t *testing.T, params Parameters, sk *PrivateKey, msg []byte) {
	t.Helper()
	ctxOpts := &pqc.SignOptions{Context: "fips-ctx"}
	sigDet, err := sk.SignDeterministic(msg, ctxOpts)
	if err != nil {
		t.Fatalf("%s SignDeterministic: %v", params, err)
	}
	if err := Verify(sk.PublicKey(), msg, sigDet, ctxOpts); err != nil {
		t.Fatalf("%s Verify(pure det): %v", params, err)
	}
	sigRand, err := sk.Sign(rand.Reader, msg, ctxOpts)
	if err != nil {
		t.Fatalf("%s Sign(rand.Reader): %v", params, err)
	}
	if err := Verify(sk.PublicKey(), msg, sigRand, ctxOpts); err != nil {
		t.Fatalf("%s Verify(pure rand): %v", params, err)
	}
}

func verifyFIPSStdlibMu(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	var mu [MuSize]byte
	for i := range mu {
		mu[i] = byte(i + 1)
	}
	muOpts := &pqc.SignOptions{ExternalMu: true}
	sigMu, err := sk.Sign(rand.Reader, mu[:], muOpts)
	if err != nil {
		t.Fatalf("%s Sign(ExternalMu): %v", params, err)
	}
	var want error
	if fips140.Enforced() {
		want = pqc.ErrUnsupportedSuite
	}
	if err := Verify(sk.PublicKey(), mu[:], sigMu, muOpts); !errors.Is(err, want) {
		t.Fatalf("%s Verify(ExternalMu): err = %v, want %v", params, err, want)
	}
	if fips140.Enforced() {
		if err := Verify(sk.PublicKey(), mu[:], nil, muOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("%s Verify(ExternalMu, short signature): err = %v, want ErrUnsupportedSuite", params, err)
		}
		if err := Verify(sk.PublicKey(), mu[:MuSize-1], sigMu, muOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("%s Verify(short mu): err = %v, want ErrUnsupportedSuite", params, err)
		}
	}
}

func verifyFIPSStdlibPreHash(t *testing.T, params Parameters, sk *PrivateKey, msg []byte) {
	t.Helper()
	phOpts := &pqc.SignOptions{Context: "fips-ph", PreHash: pqc.PreHashSHA256}
	sigPH, err := sk.SignMessage(rand.Reader, msg, phOpts)
	if err != nil {
		t.Fatalf("%s SignMessage(PreHash): %v", params, err)
	}
	var want error
	if fips140.Enforced() {
		want = pqc.ErrUnsupportedSuite
	}
	if err := Verify(sk.PublicKey(), msg, sigPH, phOpts); !errors.Is(err, want) {
		t.Fatalf("%s Verify(PreHash): err = %v, want %v", params, err, want)
	}
	digest := sha256.Sum256(msg)
	sigD, err := sk.Sign(rand.Reader, digest[:], phOpts)
	if err != nil {
		t.Fatalf("%s Sign(PreHash digest): %v", params, err)
	}
	if err := VerifyDigest(sk.PublicKey(), digest[:], sigD, phOpts); !errors.Is(err, want) {
		t.Fatalf("%s VerifyDigest(PreHash): err = %v, want %v", params, err, want)
	}
	if fips140.Enforced() {
		if err := Verify(sk.PublicKey(), msg, nil, phOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("%s Verify(PreHash, short signature): err = %v, want ErrUnsupportedSuite", params, err)
		}
		if err := VerifyDigest(sk.PublicKey(), digest[:1], sigD, phOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("%s VerifyDigest(short digest): err = %v, want ErrUnsupportedSuite", params, err)
		}
	}
}

func verifyFIPSCustomReaderRejected(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	msg := []byte("fips140-custom-reader")
	digest := sha256.Sum256(msg)
	var mu [MuSize]byte
	customR := func() *bytes.Reader { return bytes.NewReader(make([]byte, 64)) }

	if _, err := sk.Sign(customR(), msg, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s pure Sign(custom reader) err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := sk.SignMessage(customR(), msg, &pqc.SignOptions{Context: "ctx"}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s pure SignMessage(custom reader) err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := sk.Sign(customR(), mu[:], &pqc.SignOptions{ExternalMu: true}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s ExternalMu Sign(custom reader) err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := sk.SignMessage(customR(), mu[:], &pqc.SignOptions{ExternalMu: true}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s ExternalMu SignMessage(custom reader) err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := sk.Sign(customR(), digest[:1], &pqc.SignOptions{PreHash: pqc.PreHashSHA256}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s PreHash Sign(custom reader, short digest) err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := sk.SignMessage(customR(), msg, &pqc.SignOptions{PreHash: pqc.PreHashSHA256}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s PreHash SignMessage(custom reader) err = %v, want ErrUnsupportedSuite", params, err)
	}
}

func verifyFIPSExpandedSignRejected(t *testing.T, params Parameters, skExp *PrivateKey) {
	t.Helper()
	msg := []byte("fips140-expanded-only")
	digest := sha256.Sum256(msg)
	var mu [MuSize]byte
	muOpts := &pqc.SignOptions{ExternalMu: true}
	phOpts := &pqc.SignOptions{PreHash: pqc.PreHashSHA256}

	if _, err := skExp.Sign(rand.Reader, msg, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded pure Sign err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.SignMessage(rand.Reader, msg, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded pure SignMessage err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.SignDeterministic(msg, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded pure SignDeterministic err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.Sign(rand.Reader, mu[:], muOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded ExternalMu Sign err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.SignDeterministic(mu[:], muOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded ExternalMu SignDeterministic err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.Sign(rand.Reader, digest[:1], phOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded PreHash Sign(short digest) err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.SignMessage(rand.Reader, msg, phOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded PreHash SignMessage err = %v, want ErrUnsupportedSuite", params, err)
	}
	if _, err := skExp.SignDeterministic(msg, phOpts); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("%s expanded PreHash SignDeterministic err = %v, want ErrUnsupportedSuite", params, err)
	}
}

func verifyFIPSCrossFormEqualAndExpandedReject(t *testing.T, params Parameters, skStd *PrivateKey, seed []byte) {
	t.Helper()
	spec, err := params.spec()
	if err != nil {
		t.Fatal(err)
	}
	var seedArr [SeedSize]byte
	copy(seedArr[:], seed)
	pkBuf := make([]byte, spec.pkSize)
	skBuf := make([]byte, spec.skSize)
	keyGenInternal(spec, &seedArr, pkBuf, skBuf)

	skExp, err := NewPrivateKeyFromExpanded(params, skBuf)
	if err != nil {
		t.Fatalf("%s NewPrivateKeyFromExpanded: %v", params, err)
	}
	defer skExp.Destroy()
	if skUsesStdlib(skExp) {
		t.Fatalf("%s expanded-only key unexpectedly marked stdlib-backed", params)
	}
	if !skStd.Equal(skExp) || !skExp.Equal(skStd) {
		t.Fatalf("%s cross-form Equal(std, expanded) returned false", params)
	}
	verifyFIPSExpandedSignRejected(t, params, skExp)

	otherSK, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey(other): %v", params, err)
	}
	defer otherSK.Destroy()
	if otherSK.Equal(skExp) || skExp.Equal(otherSK) {
		t.Fatalf("%s cross-form Equal matched unrelated key", params)
	}
}

func verifyFIPSStdlibDestroy(t *testing.T, params Parameters, sk *PrivateKey) {
	t.Helper()
	sk.Destroy()
	if sk.isAlive() {
		t.Fatalf("%s key still alive after Destroy", params)
	}
	if _, err := sk.Seed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed Seed err = %v, want ErrKeyDestroyed", params, err)
	}
	if _, err := sk.ExpandedBytes(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed ExpandedBytes err = %v, want ErrKeyDestroyed", params, err)
	}
	if _, err := sk.SignDeterministic([]byte("destroyed"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("%s destroyed SignDeterministic err = %v, want ErrKeyDestroyed", params, err)
	}
}

func verifyFIPSStdlibKey(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	seed := verifyFIPSStdlibAttributes(t, params, sk)
	sk2, err := NewPrivateKey(params, seed)
	if err != nil {
		t.Fatalf("%s NewPrivateKey: %v", params, err)
	}
	defer sk2.Destroy()
	if !skUsesStdlib(sk2) || skHasCleanroomBuffers(sk2) || !sk.Equal(sk2) || !sk2.Equal(sk) {
		t.Fatalf("%s FIPS NewPrivateKey delegation or Equal mismatch", params)
	}
	verifyFIPSStdlibSignModes(t, params, sk)
	verifyFIPSCustomReaderRejected(t, params, sk)
	verifyFIPSCrossFormEqualAndExpandedReject(t, params, sk, seed)
	verifyFIPSStdlibDestroy(t, params, sk)
}

func TestFIPS140UsesStdlib(t *testing.T) {
	if !stdMLDSAAvailable {
		t.Skip("stdlib crypto/mldsa requires Go 1.27+")
	}
	if !fips140.Enabled() {
		t.Skip("run with GODEBUG=fips140=on or GODEBUG=fips140=only to verify stdlib FIPS 140 delegation")
	}
	for _, params := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		verifyFIPSStdlibKey(t, params)
	}
}
