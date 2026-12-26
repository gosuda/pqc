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
			sk, err := slhdsa.NewPrivateKey(p, mustHex(t, kg.Seed))
			if err != nil {
				t.Fatalf("NewPrivateKey tcId=%d: %v", kg.TCID, err)
			}
			defer sk.Destroy()
			exp, err := sk.ExpandedBytes()
			if err != nil || !bytes.Equal(exp, mustHex(t, kg.SK)) {
				t.Fatalf("SK mismatch for %s tcId=%d: %v", kg.ParameterSet, kg.TCID, err)
			}
			if !bytes.Equal(sk.PublicKey().Bytes(), mustHex(t, kg.PK)) {
				t.Fatalf("PK mismatch for %s tcId=%d", kg.ParameterSet, kg.TCID)
			}
		})
	}
	for _, sg := range tv.SigGen {
		t.Run("SigGen/"+sg.ParameterSet+"/"+sg.PreHash, func(t *testing.T) {
			t.Parallel()
			p := slhParamByName(t, sg.ParameterSet)
			sk, err := slhdsa.NewPrivateKeyFromExpanded(p, mustHex(t, sg.SK))
			if err != nil {
				t.Fatalf("NewPrivateKeyFromExpanded tcId=%d: %v", sg.TCID, err)
			}
			defer sk.Destroy()
			opts := &pqc.SignOptions{Context: string(mustHex(t, sg.Context))}
			if sg.PreHash == "preHash" {
				opts.PreHash = acvpSLHPreHash(t, sg.HashAlg)
			}
			msg := mustHex(t, sg.Message)
			sig, err := sk.SignDeterministic(msg, opts)
			if err != nil {
				t.Fatalf("SignDeterministic tcId=%d: %v", sg.TCID, err)
			}
			sum := sha256.Sum256(sig)
			if got := hex.EncodeToString(sum[:]); got != sg.SignatureSHA256 {
				t.Fatalf("ACVP SigGen %s tcId=%d sig sha256 = %s, want %s", sg.ParameterSet, sg.TCID, got, sg.SignatureSHA256)
			}
			if err := slhdsa.Verify(sk.PublicKey(), msg, sig, opts); err != nil {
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
			var _ crypto.Signer = sk
			var _ crypto.MessageSigner = sk

			exp, err := sk.ExpandedBytes()
			if err != nil {
				t.Fatalf("ExpandedBytes: %v", err)
			}
			if len(sk.PublicKey().Bytes()) != p.PublicKeySize() || len(exp) != p.PrivateKeySize() {
				t.Fatalf("unexpected key sizes")
			}
			sig, err := sk.SignDeterministic(msg, &pqc.SignOptions{Context: "slh-ctx"})
			if err != nil {
				t.Fatalf("SignDeterministic: %v", err)
			}
			if len(sig) != p.SignatureSize() {
				t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
			}
			if err := slhdsa.Verify(sk.PublicKey(), msg, sig, &pqc.SignOptions{Context: "slh-ctx"}); err != nil {
				t.Fatalf("Verify failed: %v", err)
			}
			badSig := append([]byte(nil), sig...)
			badSig[len(badSig)-1] ^= 0x01
			if err := slhdsa.Verify(sk.PublicKey(), msg, badSig, &pqc.SignOptions{Context: "slh-ctx"}); !errors.Is(err, pqc.ErrInvalidSignature) {
				t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
			}
		})
	}
}

func TestSLHDSAHashModeAndZeroAllocVerify(t *testing.T) {
	msg := []byte("hash-slh-dsa-test")
	digest := sha256.Sum256(msg)
	opts := &pqc.SignOptions{Context: "ph", Hash: crypto.SHA256}

	sk, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	sig, err := sk.Sign(rand.Reader, digest[:], opts)
	if err != nil {
		t.Fatalf("Sign(digest): %v", err)
	}
	if err := slhdsa.VerifyDigest(sk.PublicKey(), digest[:], sig, opts); err != nil {
		t.Fatalf("VerifyDigest: %v", err)
	}
	if err := slhdsa.Verify(sk.PublicKey(), msg, sig, opts); err != nil {
		t.Fatalf("Verify: %v", err)
	}

	for _, p := range []slhdsa.Parameters{slhdsa.SLHDSASHAKE_128f(), slhdsa.SLHDSASHA2_128f(), slhdsa.SLHDSASHA2_256f()} {
		t.Run("zero-alloc/"+p.String(), func(t *testing.T) {
			k, err := slhdsa.GenerateKey(p)
			if err != nil {
				t.Fatal(err)
			}
			defer k.Destroy()
			sigPure, err := k.SignDeterministic(msg, nil)
			if err != nil {
				t.Fatal(err)
			}
			if allocs := testing.AllocsPerRun(5, func() {
				if err := slhdsa.Verify(k.PublicKey(), msg, sigPure, nil); err != nil {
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
	seed1, err := sk1.Seed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := slhdsa.NewPrivateKey(slhdsa.SLHDSASHAKE_128f(), seed1)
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
	if _, err := sk1.SignDeterministic([]byte("msg"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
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
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Seed err = %v", err)
	}
	if _, err := zeroSK.ExpandedBytes(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExpandedBytes err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.SignDeterministic([]byte("msg"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.SignDeterministic err = %v, want ErrInvalidKey", err)
	}
	sk, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var typedNilOpts *pqc.SignOptions
	sig, err := sk.Sign(rand.Reader, []byte("typed-nil"), typedNilOpts)
	if err != nil {
		t.Fatalf("Sign with typed-nil *pqc.SignOptions failed: %v", err)
	}
	if err := slhdsa.Verify(sk.PublicKey(), []byte("typed-nil"), sig, typedNilOpts); err != nil {
		t.Fatalf("Verify with typed-nil *pqc.SignOptions failed: %v", err)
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
	if _, err := sk.Sign(rand.Reader, []byte("msg"), badSignerOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown SignerOpts err = %v, want ErrInvalidInput", err)
	}
}

func TestSLHDSAMetaDigest(t *testing.T) {
	t.Parallel()
	runDigest := func(p slhdsa.Parameters) ([32]byte, error) {
		return kemtest.ComputeSigTestVectorsSHA256(p.String(), p.SeedSize(), 32, func(seed, msg []byte) ([]byte, []byte, error) {
			sk, err := slhdsa.NewPrivateKey(p, seed)
			if err != nil {
				return nil, nil, err
			}
			defer sk.Destroy()
			sig, err := sk.SignDeterministic(msg, nil)
			if err != nil {
				return nil, nil, err
			}
			if err := slhdsa.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
				return nil, nil, err
			}
			return sk.PublicKey().Bytes(), sig, nil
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
