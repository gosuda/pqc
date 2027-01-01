//go:build pqckat

package mlkem_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/mlkem"
)

type acvpMLKEM512Fixture struct {
	Encap struct {
		EK      string `json:"ek"`
		M       string `json:"m"`
		CSHA256 string `json:"c_sha256"`
		K       string `json:"k"`
	} `json:"encap"`
	DecapReject struct {
		DK string `json:"dk"`
		C  string `json:"c"`
		K  string `json:"k"`
	} `json:"decap_reject"`
}

func TestMLKEM512NISTACVPEncapDecap(t *testing.T) {
	raw, err := os.ReadFile("testdata/acvp_mlkem512.json")
	if err != nil {
		t.Fatal(err)
	}
	var tv acvpMLKEM512Fixture
	if err := json.Unmarshal(raw, &tv); err != nil {
		t.Fatal(err)
	}
	verifyMLKEM512ACVPEncap(t, &tv)
	verifyMLKEM512ACVPDecapReject(t, &tv)
}

func verifyMLKEM512ACVPEncap(t *testing.T, tv *acvpMLKEM512Fixture) {
	t.Helper()
	ekBytes, _ := hex.DecodeString(tv.Encap.EK)
	mBytes, _ := hex.DecodeString(tv.Encap.M)
	wantK, _ := hex.DecodeString(tv.Encap.K)
	pk, err := mlkem.NewPublicKey(mlkem.MLKEM512(), ekBytes)
	if err != nil {
		t.Fatalf("NewPublicKey: %v", err)
	}
	ss, ct, err := kemtest.EncapsulateDeterministic(pk, mBytes)
	if err != nil {
		t.Fatalf("EncapsulateDeterministic: %v", err)
	}
	ctSum := sha256.Sum256(ct)
	if got := hex.EncodeToString(ctSum[:]); got != tv.Encap.CSHA256 {
		t.Fatalf("ML-KEM-512 ACVP encaps ct sha256 = %s, want %s", got, tv.Encap.CSHA256)
	}
	if !bytes.Equal(ss, wantK) {
		t.Fatalf("ML-KEM-512 ACVP encaps K = %x, want %x", ss, wantK)
	}
}

func verifyMLKEM512ACVPDecapReject(t *testing.T, tv *acvpMLKEM512Fixture) {
	t.Helper()
	dkBytes, _ := hex.DecodeString(tv.DecapReject.DK)
	cBytes, _ := hex.DecodeString(tv.DecapReject.C)
	wantRejK, _ := hex.DecodeString(tv.DecapReject.K)
	sk, err := mlkem.NewPrivateKeyFromExpanded(mlkem.MLKEM512(), dkBytes)
	if err != nil {
		t.Fatalf("NewPrivateKeyFromExpanded: %v", err)
	}
	defer sk.Destroy()
	rejSS, err := sk.Decapsulate(cBytes)
	if err != nil || !bytes.Equal(rejSS, wantRejK) {
		t.Fatalf("ML-KEM-512 ACVP implicit reject K = %x (err=%v), want %x", rejSS, err, wantRejK)
	}
}

func TestMLKEM768Accumulated10k(t *testing.T) {
	if got := runAccumulated10k(t, mlkem.MLKEM768()); got != "8a518cc63da366322a8e7a818c7a0d63483cb3528d34a4cf42f35d5ad73f22fc" {
		t.Fatalf("ML-KEM-768 10k accumulated hash = %s", got)
	}
}

func runAccumulated10k(t *testing.T, p mlkem.Parameters) string {
	t.Helper()
	rng := sha3.NewSHAKE128()
	acc := sha3.NewSHAKE128()
	var seed [mlkem.SeedSize]byte
	var encSeed [mlkem.EncapsulationSeedSize]byte
	badCT := make([]byte, p.CiphertextSize())

	for range 10000 {
		_, _ = rng.Read(seed[:])
		sk, err := mlkem.NewPrivateKey(p, seed[:])
		if err != nil {
			t.Fatalf("NewPrivateKey: %v", err)
		}
		_, _ = acc.Write(sk.PublicKey().Bytes())

		_, _ = rng.Read(encSeed[:])
		ss, ct, err := kemtest.EncapsulateDeterministic(sk.PublicKey(), encSeed[:])
		if err != nil {
			t.Fatalf("EncapsulateDeterministic: %v", err)
		}
		_, _ = acc.Write(ct)
		_, _ = acc.Write(ss)

		ss2, err := sk.Decapsulate(ct)
		if err != nil || !bytes.Equal(ss, ss2) {
			t.Fatalf("Decapsulate mismatch: %v", err)
		}
		_, _ = rng.Read(badCT)
		rej, err := sk.Decapsulate(badCT)
		if err != nil {
			t.Fatalf("Decapsulate(badCT): %v", err)
		}
		_, _ = acc.Write(rej)
		sk.Destroy()
	}
	var out [32]byte
	_, _ = acc.Read(out[:])
	return hex.EncodeToString(out[:])
}

func TestMLKEMStdlibParity768And1024(t *testing.T) {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.mlkem.stdlib.parity.v1"))
	var seed [mlkem.SeedSize]byte
	var encSeed [mlkem.EncapsulationSeedSize]byte

	const rounds = 250
	for range rounds {
		_, _ = xof.Read(seed[:])
		_, _ = xof.Read(encSeed[:])

		verifyStdlib768Round(t, seed[:], encSeed[:])
		verifyStdlib1024Round(t, seed[:], encSeed[:])
	}
}

func verifyStdlib768Round(t *testing.T, seed, encSeed []byte) {
	t.Helper()
	stdDK, err := stdmlkem.NewDecapsulationKey768(seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := mlkem.NewPrivateKey(mlkem.MLKEM768(), seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	if !bytes.Equal(stdDK.EncapsulationKey().Bytes(), ourSK.PublicKey().Bytes()) {
		t.Fatal("ML-KEM-768 PK mismatch vs stdlib")
	}
	stdSS, stdCT, err := mlkemtest.Encapsulate768(stdDK.EncapsulationKey(), encSeed)
	if err != nil {
		t.Fatal(err)
	}
	verifyStdlibEncapDecap(t, mlkem.MLKEM768(), ourSK, stdlibEncapSample{encSeed: encSeed, stdSS: stdSS, stdCT: stdCT})
}

func verifyStdlib1024Round(t *testing.T, seed, encSeed []byte) {
	t.Helper()
	stdDK, err := stdmlkem.NewDecapsulationKey1024(seed)
	if err != nil {
		t.Fatal(err)
	}
	ourSK, err := mlkem.NewPrivateKey(mlkem.MLKEM1024(), seed)
	if err != nil {
		t.Fatal(err)
	}
	defer ourSK.Destroy()
	if !bytes.Equal(stdDK.EncapsulationKey().Bytes(), ourSK.PublicKey().Bytes()) {
		t.Fatal("ML-KEM-1024 PK mismatch vs stdlib")
	}
	stdSS, stdCT, err := mlkemtest.Encapsulate1024(stdDK.EncapsulationKey(), encSeed)
	if err != nil {
		t.Fatal(err)
	}
	verifyStdlibEncapDecap(t, mlkem.MLKEM1024(), ourSK, stdlibEncapSample{encSeed: encSeed, stdSS: stdSS, stdCT: stdCT})
}

type stdlibEncapSample struct {
	encSeed []byte
	stdSS   []byte
	stdCT   []byte
}

func verifyStdlibEncapDecap(t *testing.T, p mlkem.Parameters, ourSK *mlkem.PrivateKey, s stdlibEncapSample) {
	t.Helper()
	ourSS, ourCT, err := kemtest.EncapsulateDeterministic(ourSK.PublicKey(), s.encSeed)
	if err != nil || !bytes.Equal(s.stdSS, ourSS) || !bytes.Equal(s.stdCT, ourCT) {
		t.Fatalf("%s EncapsulateDeterministic mismatch vs stdlib: %v", p, err)
	}
	exp, err := ourSK.ExpandedBytes()
	if fips140.Enabled() {
		if !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("%s FIPS ExpandedBytes err = %v, want ErrUnsupportedSuite", p, err)
		}
		verifyStdlibDecap(t, ourSK, s, "FIPS")
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	cleanSK, err := mlkem.NewPrivateKeyFromExpanded(p, exp)
	if err != nil {
		t.Fatal(err)
	}
	defer cleanSK.Destroy()
	verifyStdlibDecap(t, cleanSK, s, "cleanroom")
}

func verifyStdlibDecap(t *testing.T, sk *mlkem.PrivateKey, s stdlibEncapSample, backend string) {
	t.Helper()
	if ss, err := sk.Decapsulate(s.stdCT); err != nil || !bytes.Equal(ss, s.stdSS) {
		t.Fatalf("%s %s Decapsulate mismatch vs stdlib: %v", sk.Parameters(), backend, err)
	}
}

func TestMLKEMMetaDigest(t *testing.T) {
	got512, err := kemtest.ComputeKEMTestVectorsSHA256("ML-KEM-512", func(seed []byte) (crypto.Decapsulator, error) {
		return mlkem.NewPrivateKey(mlkem.MLKEM512(), seed)
	}, mlkem.SeedSize, mlkem.EncapsulationSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256(512): %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got512); err != nil {
		t.Fatal(err)
	}
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		got, err := kemtest.ComputeKEMTestVectorsSHA256(p.String(), func(seed []byte) (crypto.Decapsulator, error) {
			return mlkem.NewPrivateKey(p, seed)
		}, mlkem.SeedSize, mlkem.EncapsulationSeedSize)
		if err != nil {
			t.Fatalf("ComputeKEMTestVectorsSHA256(%s): %v", p, err)
		}
		if err := kemtest.VerifyMetaParamDigest("META.yml", p.String(), got); err != nil {
			t.Fatal(err)
		}
	}
}
