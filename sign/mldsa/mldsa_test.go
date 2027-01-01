package mldsa_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/internal/prehash"
	"gosuda.org/pqc/sign/mldsa"
)

func TestMLDSAExternalMuHashMLDSAAndStrictHintUnpack(t *testing.T) {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	var _ crypto.Signer = sk.AsSigner()
	var _ crypto.MessageSigner = sk.AsSigner()

	msg := []byte("hash-ml-dsa-all-12-prehash-modes")
	allPH := []pqc.PreHash{
		pqc.PreHashSHA224, pqc.PreHashSHA256, pqc.PreHashSHA384, pqc.PreHashSHA512,
		pqc.PreHashSHA512_224, pqc.PreHashSHA512_256, pqc.PreHashSHA3_224, pqc.PreHashSHA3_256,
		pqc.PreHashSHA3_384, pqc.PreHashSHA3_512, pqc.PreHashSHAKE128, pqc.PreHashSHAKE256,
	}
	for _, ph := range allPH {
		verifyOnePreHashMode(t, sk, msg, ph)
	}

	digest := sha256.Sum256(msg)
	opts256 := &pqc.SignOptions{Context: "digest-ctx", Hash: crypto.SHA256}
	sigD, err := sk.AsSigner().Sign(rand.Reader, digest[:], opts256)
	if err != nil {
		t.Fatalf("Sign(digest): %v", err)
	}
	want := wantExtendedVerifyError(sk, nil)
	typed := mustDigest(t, pqc.PreHashSHA256, digest[:])
	if err := sk.PublicKey().VerifyDigestContext(typed, sigD, opts256.Context); !errors.Is(err, want) {
		t.Fatalf("VerifyDigest: err = %v, want %v", err, want)
	}
	sigD, err = sk.SignDigestWithOptions(typed, mldsa.Options{Context: opts256.Context})
	if err != nil {
		t.Fatal(err)
	}
	if err := sk.PublicKey().VerifyDigestContext(digestForMessage(t, pqc.PreHashSHA256, msg), sigD, opts256.Context); !errors.Is(err, want) {
		t.Fatalf("Verify on SignDigest: err = %v, want %v", err, want)
	}
	verifyExternalMuAndHints(t, sk)
}

func wantExtendedVerifyError(sk *mldsa.PrivateKey, otherwise error) error {
	if fips140.Enforced() && sk.Parameters().Security().FIPS == pqc.FIPSOnly {
		return pqc.ErrPolicyViolation
	}
	return otherwise
}

func verifyOnePreHashMode(t *testing.T, sk *mldsa.PrivateKey, msg []byte, ph pqc.PreHash) {
	t.Helper()
	opts := &pqc.SignOptions{Context: "ph-ctx", PreHash: ph}
	sig, err := sk.AsSigner().SignMessage(rand.Reader, msg, opts)
	if err != nil {
		t.Fatalf("SignMessage(PreHash=%d): %v", ph, err)
	}
	digest := digestForMessage(t, ph, msg)
	if want, err := wantExtendedVerifyError(sk, nil), sk.PublicKey().VerifyDigestContext(digest, sig, opts.Context); !errors.Is(err, want) {
		t.Fatalf("Verify(PreHash=%d): err = %v, want %v", ph, err, want)
	}
	if want, err := wantExtendedVerifyError(sk, pqc.ErrInvalidSignature), sk.PublicKey().VerifyDigestContext(digest, sig, "wrong"); !errors.Is(err, want) {
		t.Fatalf("wrong ctx PreHash=%d: err = %v, want %v", ph, err, want)
	}
}

func verifyExternalMuAndHints(t *testing.T, sk *mldsa.PrivateKey) {
	t.Helper()
	var mu [mldsa.MuSize]byte
	for i := range mu {
		mu[i] = byte(i + 1)
	}
	sigMu, err := sk.SignExternalMu(mu[:])
	if err != nil {
		t.Fatalf("Sign(ExternalMu): %v", err)
	}
	if want, err := wantExtendedVerifyError(sk, nil), sk.PublicKey().VerifyExternalMu(mu[:], sigMu); !errors.Is(err, want) {
		t.Fatalf("Verify(ExternalMu): err = %v, want %v", err, want)
	}
	digest := mustDigest(t, pqc.PreHashSHAKE256, mu[:])
	if want, err := wantExtendedVerifyError(sk, pqc.ErrInvalidSignature), sk.PublicKey().VerifyDigest(digest, sigMu); !errors.Is(err, want) {
		t.Fatalf("VerifyDigest(ExternalMu signature) err = %v, want %v", err, want)
	}
	if _, err := sk.SignExternalMu(mu[:63]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("short mu err = %v, want ErrInvalidInput", err)
	}
	verifyExternalMuHints(t, sk, mu[:], sigMu)
}

func verifyExternalMuHints(t *testing.T, sk *mldsa.PrivateKey, mu, sigMu []byte) {
	t.Helper()
	badSig := append([]byte(nil), sigMu...)
	hintSection := badSig[len(badSig)-(55+6):]
	used := int(hintSection[55+5])
	want := wantExtendedVerifyError(sk, pqc.ErrInvalidSignature)
	if used == 55 && errors.Is(want, pqc.ErrPolicyViolation) {
		// Ensure strict mode exercises malformed padding even when the valid signature filled every hint byte.
		clear(hintSection[55:])
		used = 0
	}
	if used < 55 {
		hintSection[used] = 0x01
		if err := sk.PublicKey().VerifyExternalMu(mu, badSig); !errors.Is(err, want) {
			t.Fatalf("non-zero hint padding: err = %v, want %v", err, want)
		}
	}
}

func TestMLDSAAllParamsExpandedCorruptT0AndZeroAllocVerify(t *testing.T) {
	msg := []byte("mldsa-all-params-expanded-t0-check")
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyMLDSAExpandedCorruptT0AndVerify(t, p, msg)
		})
	}
}

func verifyMLDSAExpandedCorruptT0AndVerify(t *testing.T, p mldsa.Parameters, msg []byte) {
	t.Helper()
	sk, err := mldsa.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	expBytes, err := sk.ExportExpanded()
	if fips140.Enabled() && p.Security().FIPS == pqc.FIPSOnly {
		if !errors.Is(err, pqc.ErrKeyNotExportable) {
			t.Fatalf("%s FIPS ExportExpanded err = %v, want ErrKeyNotExportable", p, err)
		}
		verifyMLDSADetSignVerify(t, sk, msg)
		return
	}
	if err != nil {
		t.Fatalf("ExportExpanded: %v", err)
	}
	verifyMLDSACleanroomExpandedAndZeroAlloc(t, sk, expBytes, msg)
}

func verifyMLDSADetSignVerify(t *testing.T, sk *mldsa.PrivateKey, msg []byte) {
	t.Helper()
	sig, err := sk.SignDeterministic(msg)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if err := sk.PublicKey().Verify(msg, sig); err != nil {
		t.Fatalf("Verify: %v", err)
	}
}

func verifyMLDSACleanroomExpandedAndZeroAlloc(t *testing.T, sk *mldsa.PrivateKey, expBytes, msg []byte) {
	t.Helper()
	p := sk.Parameters()
	skExp, err := p.ImportExpandedKey(expBytes)
	if err != nil {
		t.Fatalf("ImportExpandedKey: %v", err)
	}
	defer skExp.Destroy()
	if !sk.Equal(skExp) {
		t.Fatal("seed key != expanded key")
	}
	verifyExpandedHasNoSeed(t, skExp)

	// Corrupt the final byte of packed t0 (must be rejected even though t1/tr are unchanged).
	badT0 := append([]byte(nil), expBytes...)
	badT0[len(badT0)-1] ^= 0x01
	if _, err := p.ImportExpandedKey(badT0); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s accepted corrupted t0 in expanded key: %v", p, err)
	}

	sig, err := skExp.SignDeterministic(msg)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if err := sk.PublicKey().Verify(msg, sig); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("%s Verify allocs = %v, want 0", p, allocs)
	}
}

func verifyExpandedHasNoSeed(t *testing.T, sk *mldsa.PrivateKey) {
	t.Helper()
	support := sk.Support(pqc.OpExportSeed)
	if seed, err := sk.ExportSeed(); seed != nil || !errors.Is(err, pqc.ErrNoSeed) || support.Allowed || !errors.Is(support.Reason, err) {
		t.Fatalf("expanded-only seed: exported=%t, support=%+v, err=%v", seed != nil, support, err)
	}
}

func TestMLDSAZeroKeyAndConcurrentDestroyEqual(t *testing.T) {
	verifyMLDSAZeroKey(t)
	sk1, err := mldsa.GenerateKey(mldsa.MLDSA44())
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mldsa.MLDSA44().ImportSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	if !sk1.Equal(sk2) {
		t.Fatal("identical seed keys not equal")
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.SignDeterministic([]byte("msg")); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed SignDeterministic = %v, want ErrKeyDestroyed", err)
	}
}

func verifyMLDSAZeroKey(t *testing.T) {
	t.Helper()
	var nilSK *mldsa.PrivateKey
	var zeroSK mldsa.PrivateKey
	if nilSK.Public() != nil || zeroSK.Public() != nil {
		t.Fatal("nil or zero PrivateKey.Public() returned non-nil interface")
	}
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Seed err = %v", err)
	}
	if _, err := zeroSK.ExportExpanded(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportExpanded err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.SignDeterministic([]byte("msg")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.SignDeterministic err = %v, want ErrInvalidKey", err)
	}
	verifyMLDSATypedNilOpts(t)
}

type badSignerOpts struct{}

func (badSignerOpts) HashFunc() crypto.Hash { return 0 }

func TestZeroValueAndNilSafety(t *testing.T) {
	verifyMLDSAZeroKey(t)
	sk, err := mldsa.GenerateKey(mldsa.MLDSA44())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if _, err := sk.AsSigner().Sign(rand.Reader, []byte("msg"), badSignerOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown SignerOpts err = %v, want ErrInvalidInput", err)
	}
}

func verifyMLDSATypedNilOpts(t *testing.T) {
	t.Helper()
	sk, err := mldsa.GenerateKey(mldsa.MLDSA44())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var typedNilOpts *pqc.SignOptions
	sig, err := sk.AsSigner().Sign(rand.Reader, []byte("typed-nil"), typedNilOpts)
	if err != nil {
		t.Fatalf("Sign with typed-nil *pqc.SignOptions failed: %v", err)
	}
	if err := sk.PublicKey().Verify([]byte("typed-nil"), sig); err != nil {
		t.Fatalf("Verify with typed-nil *pqc.SignOptions failed: %v", err)
	}
}

func mustExportRaw(t testing.TB, pk *mldsa.PublicKey) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return raw
}

func mustDigest(t testing.TB, ph pqc.PreHash, sum []byte) pqc.Digest {
	t.Helper()
	digest, err := pqc.NewDigest(ph, sum)
	if err != nil {
		t.Fatal(err)
	}
	return digest
}

func digestForMessage(t testing.TB, ph pqc.PreHash, msg []byte) pqc.Digest {
	t.Helper()
	var buf [64]byte
	sum, err := prehash.Sum(&buf, ph, msg)
	if err != nil {
		t.Fatal(err)
	}
	return mustDigest(t, ph, sum)
}

type acvpMLDSAKeyGenCase struct {
	ParameterSet string `json:"parameterSet"`
	TCID         int    `json:"tcId"`
	Seed         string `json:"seed"`
	PKSHA256     string `json:"pk_sha256"`
	SKSHA256     string `json:"sk_sha256"`
}

type acvpMLDSASigGenCase struct {
	ParameterSet       string `json:"parameterSet"`
	TCID               int    `json:"tcId"`
	SignatureInterface string `json:"signatureInterface"`
	PreHash            string `json:"preHash"`
	ExternalMu         bool   `json:"externalMu"`
	HashAlg            string `json:"hashAlg"`
	Context            string `json:"context"`
	Message            string `json:"message"`
	Mu                 string `json:"mu"`
	SK                 string `json:"sk"`
	SignatureSHA256    string `json:"signature_sha256"`
}

type acvpMLDSAFixture struct {
	KeyGen []acvpMLDSAKeyGenCase `json:"keygen"`
	SigGen []acvpMLDSASigGenCase `json:"siggen"`
}

func mldsaParamByName(t *testing.T, name string) mldsa.Parameters {
	t.Helper()
	switch name {
	case "ML-DSA-44":
		return mldsa.MLDSA44()
	case "ML-DSA-65":
		return mldsa.MLDSA65()
	case "ML-DSA-87":
		return mldsa.MLDSA87()
	default:
		t.Fatalf("unknown ML-DSA parameter set %q", name)
		return mldsa.Parameters{}
	}
}

func acvpPreHash(t *testing.T, name string) pqc.PreHash {
	t.Helper()
	switch name {
	case "SHA2-512/224":
		return pqc.PreHashSHA512_224
	case "SHA2-256":
		return pqc.PreHashSHA256
	case "SHA2-512":
		return pqc.PreHashSHA512
	default:
		t.Fatalf("unmapped ACVP hashAlg %q", name)
		return pqc.PreHashNone
	}
}

// TestMLDSANISTACVPFIPS204Vectors verifies cleanroom and stdlib ML-DSA against official
// NIST ACVP FIPS 204 KeyGen (44/65/87) and SigGen (pure, HashML-DSA, ExternalMu) vectors
// across both Go 1.26 and Go 1.27.
func TestMLDSANISTACVPFIPS204Vectors(t *testing.T) {
	raw, err := os.ReadFile("testdata/acvp_mldsa.json")
	if err != nil {
		t.Fatal(err)
	}
	var tv acvpMLDSAFixture
	if err := json.Unmarshal(raw, &tv); err != nil {
		t.Fatal(err)
	}
	for _, kg := range tv.KeyGen {
		verifyMLDSAACVPKeyGen(t, kg)
	}
	for _, sg := range tv.SigGen {
		verifyMLDSAACVPSigGen(t, sg)
	}
}

func verifyMLDSAACVPKeyGen(t *testing.T, kg acvpMLDSAKeyGenCase) {
	t.Helper()
	p := mldsaParamByName(t, kg.ParameterSet)
	seed, _ := hex.DecodeString(kg.Seed)
	sk, err := p.ImportSeed(seed)
	if err != nil {
		t.Fatalf("ACVP KeyGen %s tcId=%d: %v", kg.ParameterSet, kg.TCID, err)
	}
	defer sk.Destroy()
	pkSum := sha256.Sum256(mustExportRaw(t, sk.PublicKey()))
	if got := hex.EncodeToString(pkSum[:]); got != kg.PKSHA256 {
		t.Fatalf("ACVP KeyGen %s pk sha256 = %s, want %s", kg.ParameterSet, got, kg.PKSHA256)
	}
	exp, err := sk.ExportExpanded()
	if fips140.Enabled() && p.Security().FIPS == pqc.FIPSOnly {
		if !errors.Is(err, pqc.ErrKeyNotExportable) {
			t.Fatalf("ACVP KeyGen %s FIPS ExportExpanded err = %v, want ErrKeyNotExportable", kg.ParameterSet, err)
		}
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	skSum := sha256.Sum256(exp)
	if got := hex.EncodeToString(skSum[:]); got != kg.SKSHA256 {
		t.Fatalf("ACVP KeyGen %s sk sha256 = %s, want %s", kg.ParameterSet, got, kg.SKSHA256)
	}
}

func resolveACVPSigGenInput(t *testing.T, sg acvpMLDSASigGenCase) acvpSigInput {
	t.Helper()
	ctxBytes, _ := hex.DecodeString(sg.Context)
	if sg.ExternalMu {
		mu, _ := hex.DecodeString(sg.Mu)
		return acvpSigInput{input: mu, externalMu: true}
	}
	input, _ := hex.DecodeString(sg.Message)
	res := acvpSigInput{input: input, ctx: string(ctxBytes)}
	if sg.PreHash == "preHash" {
		res.digest = digestForMessage(t, acvpPreHash(t, sg.HashAlg), input)
	}
	return res
}

func verifyMLDSAACVPSigGen(t *testing.T, sg acvpMLDSASigGenCase) {
	t.Helper()
	p := mldsaParamByName(t, sg.ParameterSet)
	skRaw, _ := hex.DecodeString(sg.SK)
	sk, err := p.ImportExpandedKey(skRaw)
	if err != nil {
		t.Fatalf("ACVP SigGen tcId=%d ImportExpandedKey: %v", sg.TCID, err)
	}
	defer sk.Destroy()

	gotExp, err := sk.ExportExpanded()
	if err != nil || !bytes.Equal(gotExp, skRaw) {
		t.Fatalf("ACVP SigGen tcId=%d ExportExpanded mismatch: %v", sg.TCID, err)
	}
	input := resolveACVPSigGenInput(t, sg)
	sig, err := input.sign(sk)
	if fips140.Enabled() && p.Security().FIPS == pqc.FIPSOnly {
		if !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("ACVP SigGen tcId=%d FIPS expanded SignDeterministic err = %v, want ErrUnsupportedSuite", sg.TCID, err)
		}
		return
	}
	verifyMLDSAACVPSigMatch(t, sg, sk.PublicKey(), acvpSigCheck{input: input, sig: sig, err: err})
}

type acvpSigInput struct {
	input      []byte
	ctx        string
	digest     pqc.Digest
	externalMu bool
}

func (i acvpSigInput) sign(sk *mldsa.PrivateKey) ([]byte, error) {
	opts := mldsa.Options{Context: i.ctx}
	switch {
	case i.externalMu:
		return sk.SignExternalMuDeterministic(i.input)
	case i.digest.Algorithm() != pqc.PreHashNone:
		return sk.SignDigestDeterministicWithOptions(i.digest, opts)
	default:
		return sk.SignDeterministicWithOptions(i.input, opts)
	}
}

func (i acvpSigInput) verify(pk *mldsa.PublicKey, sig []byte) error {
	switch {
	case i.externalMu:
		return pk.VerifyExternalMu(i.input, sig)
	case i.digest.Algorithm() != pqc.PreHashNone:
		return pk.VerifyDigestContext(i.digest, sig, i.ctx)
	default:
		return pk.VerifyContext(i.input, sig, i.ctx)
	}
}

type acvpSigCheck struct {
	input acvpSigInput
	sig   []byte
	err   error
}

func verifyMLDSAACVPSigMatch(t *testing.T, sg acvpMLDSASigGenCase, pk *mldsa.PublicKey, chk acvpSigCheck) {
	t.Helper()
	if chk.err != nil {
		t.Fatalf("ACVP SigGen tcId=%d SignDeterministic: %v", sg.TCID, chk.err)
	}
	sigSum := sha256.Sum256(chk.sig)
	if got := hex.EncodeToString(sigSum[:]); got != sg.SignatureSHA256 {
		t.Fatalf("ACVP SigGen tcId=%d sig sha256 = %s, want %s", sg.TCID, got, sg.SignatureSHA256)
	}
	if err := chk.input.verify(pk, chk.sig); err != nil {
		t.Fatalf("ACVP SigGen tcId=%d Verify failed: %v", sg.TCID, err)
	}
}

func TestMLDSAMetaDigest(t *testing.T) {
	runDigest := func(p mldsa.Parameters) ([32]byte, error) {
		return kemtest.ComputeSigTestVectorsSHA256(p.String(), mldsa.SeedSize, 32, func(seed, msg []byte) ([]byte, []byte, error) {
			sk, err := p.ImportSeed(seed)
			if err != nil {
				return nil, nil, err
			}
			defer sk.Destroy()
			sig, err := sk.SignDeterministic(msg)
			if err != nil {
				return nil, nil, err
			}
			if err := sk.PublicKey().Verify(msg, sig); err != nil {
				return nil, nil, err
			}
			raw, err := sk.PublicKey().ExportRaw()
			return raw, sig, err
		})
	}
	got65, err := runDigest(mldsa.MLDSA65())
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256(65): %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got65); err != nil {
		t.Fatal(err)
	}
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		got, err := runDigest(p)
		if err != nil {
			t.Fatalf("ComputeSigTestVectorsSHA256(%s): %v", p, err)
		}
		if err := kemtest.VerifyMetaParamDigest("META.yml", p.String(), got); err != nil {
			t.Fatal(err)
		}
	}
}
