package slhdsa_test

import (
	"bytes"
	"crypto"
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
	"gosuda.org/pqc/sign/slhdsa"
)

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("bad hex %q: %v", s, err)
	}
	return b
}

type acvpSLHDSAFixture struct {
	KeyGen []struct {
		ParameterSet string `json:"parameterSet"`
		TCID         int    `json:"tcId"`
		Seed         string `json:"seed"`
		SK           string `json:"sk"`
		PK           string `json:"pk"`
	} `json:"keygen"`
	SigGen []struct {
		ParameterSet    string `json:"parameterSet"`
		TCID            int    `json:"tcId"`
		PreHash         string `json:"preHash"`
		HashAlg         string `json:"hashAlg"`
		Context         string `json:"context"`
		Message         string `json:"message"`
		SK              string `json:"sk"`
		PK              string `json:"pk"`
		SignatureSHA256 string `json:"signature_sha256"`
	} `json:"siggen"`
}

func slhParamByName(t *testing.T, name string) slhdsa.Parameters {
	t.Helper()
	all := []slhdsa.Parameters{
		slhdsa.SLHDSASHA2_128f(), slhdsa.SLHDSASHA2_192f(), slhdsa.SLHDSASHA2_256f(),
		slhdsa.SLHDSASHAKE_128f(), slhdsa.SLHDSASHAKE_192f(), slhdsa.SLHDSASHAKE_256f(),
		slhdsa.SLHDSASHA2_128s(), slhdsa.SLHDSASHA2_192s(), slhdsa.SLHDSASHA2_256s(),
		slhdsa.SLHDSASHAKE_128s(), slhdsa.SLHDSASHAKE_192s(), slhdsa.SLHDSASHAKE_256s(),
	}
	for _, p := range all {
		if p.String() == name {
			return p
		}
	}
	t.Fatalf("unknown SLH-DSA parameter set %q", name)
	return slhdsa.Parameters{}
}

func acvpSLHPreHash(t *testing.T, name string) pqc.PreHash {
	t.Helper()
	switch name {
	case "SHA2-224":
		return pqc.PreHashSHA224
	case "SHA2-256":
		return pqc.PreHashSHA256
	case "SHA2-384":
		return pqc.PreHashSHA384
	case "SHA2-512":
		return pqc.PreHashSHA512
	case "SHAKE-128":
		return pqc.PreHashSHAKE128
	case "SHAKE-256":
		return pqc.PreHashSHAKE256
	default:
		t.Fatalf("unmapped ACVP SLH-DSA hashAlg %q", name)
		return pqc.PreHashNone
	}
}

// TestSLHDSANISTACVPFIPS205Vectors verifies ALL 12 official NIST ACVP FIPS 205 KeyGen
// parameter sets and official SigGen (pure and preHash) vectors across Cat-1, Cat-3, and Cat-5.
func TestSLHDSANISTACVPFIPS205Vectors(t *testing.T) {
	t.Parallel()
	raw, err := os.ReadFile("testdata/acvp_slhdsa.json")
	if err != nil {
		t.Fatal(err)
	}
	var tv acvpSLHDSAFixture
	if err := json.Unmarshal(raw, &tv); err != nil {
		t.Fatal(err)
	}
	if len(tv.KeyGen) != 12 {
		t.Fatalf("expected 12 ACVP KeyGen vectors, got %d", len(tv.KeyGen))
	}
	for _, kg := range tv.KeyGen {
		t.Run("KeyGen/"+kg.ParameterSet, func(t *testing.T) {
			t.Parallel()
			p := slhParamByName(t, kg.ParameterSet)
			sk, err := p.ImportSeed(mustHex(t, kg.Seed))
			if err != nil {
				t.Fatalf("ImportSeed tcId=%d: %v", kg.TCID, err)
			}
			defer sk.Destroy()
			exp, err := sk.ExportExpanded()
			if err != nil || !bytes.Equal(exp, mustHex(t, kg.SK)) {
				t.Fatalf("SK mismatch for %s tcId=%d: %v", kg.ParameterSet, kg.TCID, err)
			}
			pub, err := sk.PublicKey().ExportRaw()
			if err != nil || !bytes.Equal(pub, mustHex(t, kg.PK)) {
				t.Fatalf("PK mismatch for %s tcId=%d: %v", kg.ParameterSet, kg.TCID, err)
			}
		})
	}
	for _, sg := range tv.SigGen {
		t.Run("SigGen/"+sg.ParameterSet+"/"+sg.PreHash, func(t *testing.T) {
			t.Parallel()
			p := slhParamByName(t, sg.ParameterSet)
			if sg.PreHash == "preHash" {
				var err error
				p, err = p.WithPreHash(acvpSLHPreHash(t, sg.HashAlg))
				if err != nil {
					t.Fatal(err)
				}
			}
			sk, err := p.ImportExpandedKey(mustHex(t, sg.SK))
			if err != nil {
				t.Fatalf("ImportExpandedKey tcId=%d: %v", sg.TCID, err)
			}
			defer sk.Destroy()
			opts := slhdsa.Options{Context: string(mustHex(t, sg.Context))}
			msg := mustHex(t, sg.Message)
			sig, err := sk.SignDeterministicWithOptions(msg, opts)
			if err != nil {
				t.Fatalf("SignDeterministic tcId=%d: %v", sg.TCID, err)
			}
			sum := sha256.Sum256(sig)
			if got := hex.EncodeToString(sum[:]); got != sg.SignatureSHA256 {
				t.Fatalf("ACVP SigGen %s tcId=%d sig sha256 = %s, want %s", sg.ParameterSet, sg.TCID, got, sg.SignatureSHA256)
			}
			if err := sk.PublicKey().VerifyContext(msg, sig, opts.Context); err != nil {
				t.Fatalf("ACVP SigGen %s tcId=%d Verify failed: %v", sg.ParameterSet, sg.TCID, err)
			}
		})
	}
}

func TestSLHDSAAll12ParameterSetsSignVerify(t *testing.T) {
	t.Parallel()
	allParams := []slhdsa.Parameters{
		slhdsa.SLHDSASHA2_128f(), slhdsa.SLHDSASHA2_192f(), slhdsa.SLHDSASHA2_256f(),
		slhdsa.SLHDSASHAKE_128f(), slhdsa.SLHDSASHAKE_192f(), slhdsa.SLHDSASHAKE_256f(),
		slhdsa.SLHDSASHA2_128s(), slhdsa.SLHDSASHA2_192s(), slhdsa.SLHDSASHA2_256s(),
		slhdsa.SLHDSASHAKE_128s(), slhdsa.SLHDSASHAKE_192s(), slhdsa.SLHDSASHAKE_256s(),
	}
	msg := []byte("fips205-all-12-parameter-sets")
	for _, p := range allParams {
		t.Run(p.String(), func(t *testing.T) {
			t.Parallel()
			sk, err := slhdsa.GenerateKey(p)
			if err != nil {
				t.Fatalf("GenerateKey: %v", err)
			}
			defer sk.Destroy()
			checkExportedKeySizes(t, sk)
			const ctx = "slh-ctx"
			sig, err := sk.SignDeterministicWithOptions(msg, slhdsa.Options{Context: ctx})
			if err != nil {
				t.Fatalf("SignDeterministic: %v", err)
			}
			if len(sig) != p.SignatureSize() {
				t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
			}
			if err := sk.PublicKey().VerifyContext(msg, sig, ctx); err != nil {
				t.Fatalf("Verify failed: %v", err)
			}
			badSig := append([]byte(nil), sig...)
			badSig[len(badSig)-1] ^= 0x01
			if err := sk.PublicKey().VerifyContext(msg, badSig, ctx); !errors.Is(err, pqc.ErrInvalidSignature) {
				t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
			}
		})
	}
}

func checkExportedKeySizes(t *testing.T, sk *slhdsa.PrivateKey) {
	t.Helper()
	p := sk.Parameters()
	exp, err := sk.ExportExpanded()
	if err != nil {
		t.Fatalf("ExportExpanded: %v", err)
	}
	defer clear(exp)
	pub, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatalf("ExportRaw: %v", err)
	}
	if len(pub) != p.PublicKeySize() || len(exp) != p.ExpandedPrivateKeySize() {
		t.Fatal("unexpected key sizes")
	}
}

func TestSLHDSAHashModeAndZeroAllocVerify(t *testing.T) {
	msg := []byte("hash-slh-dsa-test")
	sum := sha256.Sum256(msg)
	digest, err := pqc.NewDigest(pqc.PreHashSHA256, sum[:])
	if err != nil {
		t.Fatal(err)
	}
	const ctx = "ph"
	p, err := slhdsa.SLHDSASHAKE_128f().WithPreHash(pqc.PreHashSHA256)
	if err != nil {
		t.Fatal(err)
	}
	sk, err := slhdsa.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	sig, err := sk.SignDigestWithOptions(digest, slhdsa.Options{Context: ctx})
	if err != nil {
		t.Fatalf("SignDigestWithOptions: %v", err)
	}
	if err := sk.PublicKey().VerifyDigestContext(digest, sig, ctx); err != nil {
		t.Fatalf("VerifyDigestContext: %v", err)
	}
	if err := sk.PublicKey().VerifyContext(msg, sig, ctx); err != nil {
		t.Fatalf("VerifyContext: %v", err)
	}

	for _, p := range []slhdsa.Parameters{slhdsa.SLHDSASHAKE_128f(), slhdsa.SLHDSASHA2_128f(), slhdsa.SLHDSASHA2_256f()} {
		t.Run("zero-alloc/"+p.String(), func(t *testing.T) {
			k, err := slhdsa.GenerateKey(p)
			if err != nil {
				t.Fatal(err)
			}
			defer k.Destroy()
			sigPure, err := k.SignDeterministic(msg)
			if err != nil {
				t.Fatal(err)
			}
			if allocs := testing.AllocsPerRun(5, func() {
				if err := k.PublicKey().Verify(msg, sigPure); err != nil {
					t.Fatal(err)
				}
			}); allocs != 0 {
				t.Fatalf("%s Verify allocs = %v, want 0", p, allocs)
			}
		})
	}
}

func TestSLHDSAZeroKeyAndConcurrentDestroyEqual(t *testing.T) {
	verifySLHDSAZeroKey(t)
	sk1, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(seed1)
	sk2, err := sk1.Parameters().ImportSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	if !sk1.Equal(sk2) {
		t.Fatal("identical SLH-DSA keys not equal")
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

func verifySLHDSAZeroKey(t *testing.T) {
	t.Helper()
	var nilSK *slhdsa.PrivateKey
	var zeroSK slhdsa.PrivateKey
	if nilSK.Public() != nil || zeroSK.Public() != nil {
		t.Fatal("nil or zero PrivateKey.Public() returned non-nil interface")
	}
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportSeed err = %v", err)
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
}

type badSignerOpts struct{}

func (badSignerOpts) HashFunc() crypto.Hash { return 0 }

func TestZeroValueAndNilSafety(t *testing.T) {
	verifySLHDSAZeroKey(t)
	sk, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var typedNilOpts *pqc.SignOptions
	adapter := sk.AsSigner()
	sig, err := adapter.Sign(rand.Reader, []byte("typed-nil"), typedNilOpts)
	if err != nil {
		t.Fatalf("Sign with typed-nil *pqc.SignOptions failed: %v", err)
	}
	if err := sk.PublicKey().Verify([]byte("typed-nil"), sig); err != nil {
		t.Fatalf("Verify with typed-nil *pqc.SignOptions failed: %v", err)
	}
	if _, err := adapter.Sign(rand.Reader, []byte("msg"), badSignerOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown SignerOpts err = %v, want ErrInvalidInput", err)
	}
}

func TestSLHDSAMetaDigest(t *testing.T) {
	t.Parallel()
	runDigest := func(p slhdsa.Parameters) ([32]byte, error) {
		return kemtest.ComputeSigTestVectorsSHA256(p.String(), p.SeedSize(), 32, func(seed, msg []byte) ([]byte, []byte, error) {
			sk, err := p.ImportSeed(seed)
			if err != nil {
				return nil, nil, err
			}
			defer sk.Destroy()
			sig, err := sk.SignDeterministic(msg)
			if err != nil {
				return nil, nil, err
			}
			pk := sk.PublicKey()
			if err := pk.Verify(msg, sig); err != nil {
				return nil, nil, err
			}
			raw, err := pk.ExportRaw()
			return raw, sig, err
		})
	}
	pMain := slhdsa.SLHDSASHAKE_128f()
	got, err := runDigest(pMain)
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
	fastSets := []slhdsa.Parameters{
		slhdsa.SLHDSASHA2_128f(), slhdsa.SLHDSASHA2_192f(), slhdsa.SLHDSASHA2_256f(),
		slhdsa.SLHDSASHAKE_128f(), slhdsa.SLHDSASHAKE_192f(), slhdsa.SLHDSASHAKE_256f(),
	}
	for _, p := range fastSets {
		t.Run(p.String(), func(t *testing.T) {
			t.Parallel()
			d, err := runDigest(p)
			if err != nil {
				t.Fatalf("ComputeSigTestVectorsSHA256(%s): %v", p, err)
			}
			if err := kemtest.VerifyMetaParamDigest("META.yml", p.String(), d); err != nil {
				t.Fatal(err)
			}
		})
	}
	if testing.Short() {
		return
	}
	smallSets := []slhdsa.Parameters{
		slhdsa.SLHDSASHA2_128s(), slhdsa.SLHDSASHA2_192s(), slhdsa.SLHDSASHA2_256s(),
		slhdsa.SLHDSASHAKE_128s(), slhdsa.SLHDSASHAKE_192s(), slhdsa.SLHDSASHAKE_256s(),
	}
	for _, p := range smallSets {
		t.Run(p.String(), func(t *testing.T) {
			t.Parallel()
			d, err := runDigest(p)
			if err != nil {
				t.Fatalf("ComputeSigTestVectorsSHA256(%s): %v", p, err)
			}
			if err := kemtest.VerifyMetaParamDigest("META.yml", p.String(), d); err != nil {
				t.Fatal(err)
			}
		})
	}
}
