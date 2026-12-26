package mlkem_test

import (
	"bytes"
	"crypto"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/kemtest"
	"gosuda.org/pqc/kem/mlkem"
)

func TestMLKEMAllParamsRoundTripAndReject(t *testing.T) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyMLKEMRoundTrip(t, p)
		})
	}
}

func verifyMLKEMRoundTrip(t *testing.T, p mlkem.Parameters) {
	t.Helper()
	sk, err := mlkem.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	pk2, err := mlkem.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	ss1, ct := pk2.Encapsulate()
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate mismatch: err=%v", err)
	}
	sample := mlkemSample{params: p, sk: sk, ss: ss1, ct: ct}
	skExp := verifyMLKEMExpanded(t, sample)
	defer skExp.Destroy()
	verifyMLKEMReject(t, sample, skExp)
}

type mlkemSample struct {
	params mlkem.Parameters
	sk     *mlkem.PrivateKey
	ss     []byte
	ct     []byte
}

func verifyMLKEMExpanded(t *testing.T, s mlkemSample) *mlkem.PrivateKey {
	t.Helper()
	skExp, err := mlkem.NewPrivateKeyFromExpanded(s.params, s.sk.ExpandedBytes())
	if err != nil {
		t.Fatalf("NewPrivateKeyFromExpanded: %v", err)
	}
	if !s.sk.Equal(skExp) || !skExp.Equal(s.sk) {
		t.Fatal("seed key != expanded key")
	}
	var ss3 [mlkem.SharedKeySize]byte
	if err := skExp.DecapsulateTo(ss3[:], s.ct); err != nil || !bytes.Equal(s.ss, ss3[:]) {
		t.Fatalf("expanded DecapsulateTo mismatch: err=%v", err)
	}
	return skExp
}

func verifyMLKEMReject(t *testing.T, s mlkemSample, skExp *mlkem.PrivateKey) {
	t.Helper()
	badCT := append([]byte(nil), s.ct...)
	badCT[0] ^= 0x01
	rej1, err := s.sk.Decapsulate(badCT)
	rej2, err2 := skExp.Decapsulate(badCT)
	if err != nil || err2 != nil || !bytes.Equal(rej1, rej2) || bytes.Equal(rej1, s.ss) {
		t.Fatal("implicit rejection mismatch between stdlib and cleanroom expanded key")
	}
	if _, err := s.sk.Decapsulate(s.ct[:len(s.ct)-1]); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("short ct err = %v, want ErrInvalidCiphertext", err)
	}
}

// TestMLKEMNISTACVPFIPS203KeyGenVectors verifies ML-KEM-512, ML-KEM-768, and ML-KEM-1024
// against official NIST ACVP FIPS 203 final keyGen vectors (tcId=1, 26, 51) and verifies
// ML-KEM-768 against the 10,000-round FIPS 203 accumulated SHAKE128 test hash.
func TestMLKEMNISTACVPFIPS203KeyGenVectors(t *testing.T) {
	cases := []struct {
		params   mlkem.Parameters
		seedHex  string
		ekSHA256 string
		dkSHA256 string
	}{
		{
			params:   mlkem.MLKEM512(),
			seedHex:  "65C47C5081A788044013AEBD3F969BB255F31333E028C5EA76AEB049BA086A67F79E9F443EA5C7A8E687AB79CF36AC521F40B777BB09730508BAF649506E8CEC",
			ekSHA256: "0111e18260fb793ecf34f8475acc1d27bdb25a2efe48f1ef560f3b219b4de3f1",
			dkSHA256: "94a66988c8ccb82231df74585e06bd4de7af04f7f220fb23a45fe7d6e1c019b1",
		},
		{
			params:   mlkem.MLKEM768(),
			seedHex:  "662F991D44C84D2580DD89393968EC2DDD33B905195C3596EC5293CD714F78CBC843F5583D31B7593C28859DA3A127764D124352B6A7CC5B87D74FFC22894E05",
			ekSHA256: "1d36fae0368a910719b0a7f18524d0c4d4bad9f531a6b83d1b61ad2c37e1b165",
			dkSHA256: "c9080ab64d442e821563837d4212f611ee0f7cdeca271e7f9623a4c7dd2c5a6a",
		},
		{
			params:   mlkem.MLKEM1024(),
			seedHex:  "7C8871D318C2C067887104C7E51C86D10F91CE1EBBFDC1C05584468E878D1114EF0634E59C78932B723A17FD4053A08B61CEAA9ABEF3B2B16E0D4BABEE33A2A0",
			ekSHA256: "0dd1df69dfe2385da4c63d10126fac981f52e36658bdc95e1c718c6a34294fc7",
			dkSHA256: "f0b9dd13cd09c85eccf703eb9df8f5e9576d21a8c6e30225e18c0021384d043f",
		},
	}
	for _, tc := range cases {
		t.Run(tc.params.String(), func(t *testing.T) {
			seed, err := hex.DecodeString(tc.seedHex)
			if err != nil {
				t.Fatal(err)
			}
			sk, err := mlkem.NewPrivateKey(tc.params, seed)
			if err != nil {
				t.Fatalf("NewPrivateKey: %v", err)
			}
			defer sk.Destroy()
			ekSum := sha256.Sum256(sk.PublicKey().Bytes())
			if got := hex.EncodeToString(ekSum[:]); got != tc.ekSHA256 {
				t.Fatalf("%s ACVP ek sha256 = %s, want %s", tc.params, got, tc.ekSHA256)
			}
			dkSum := sha256.Sum256(sk.ExpandedBytes())
			if got := hex.EncodeToString(dkSum[:]); got != tc.dkSHA256 {
				t.Fatalf("%s ACVP dk sha256 = %s, want %s", tc.params, got, tc.dkSHA256)
			}
		})
	}
	if got := runAccumulated10k(t, mlkem.MLKEM768()); got != "8a518cc63da366322a8e7a818c7a0d63483cb3528d34a4cf42f35d5ad73f22fc" {
		t.Fatalf("ML-KEM-768 10k accumulated hash = %s", got)
	}
}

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
	cleanSK, err := mlkem.NewPrivateKeyFromExpanded(p, ourSK.ExpandedBytes())
	if err != nil {
		t.Fatal(err)
	}
	defer cleanSK.Destroy()
	ourSS, ourCT, err := kemtest.EncapsulateDeterministic(ourSK.PublicKey(), s.encSeed)
	if err != nil || !bytes.Equal(s.stdSS, ourSS) || !bytes.Equal(s.stdCT, ourCT) {
		t.Fatalf("%s EncapsulateDeterministic mismatch vs stdlib: %v", p, err)
	}
	if cleanSS, err := cleanSK.Decapsulate(s.stdCT); err != nil || !bytes.Equal(cleanSS, s.stdSS) {
		t.Fatalf("%s cleanroom Decapsulate mismatch vs stdlib: %v", p, err)
	}
}

func TestMLKEMNonCanonicalChecksAndEdgeCases(t *testing.T) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		sk, err := mlkem.GenerateKey(p)
		if err != nil {
			t.Fatal(err)
		}
		badPK := sk.PublicKey().Bytes()
		badPK[0] = 0x01
		badPK[1] = (badPK[1] & 0xF0) | 0x0D
		if _, err := mlkem.NewPublicKey(p, badPK); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("%s accepted non-canonical PK coeff 3329: %v", p, err)
		}

		badDK := sk.ExpandedBytes()
		badDK[len(badDK)-40] ^= 0x01
		if _, err := mlkem.NewPrivateKeyFromExpanded(p, badDK); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("%s accepted corrupted H(ek) expanded DK: %v", p, err)
		}

		badDKPKE := sk.ExpandedBytes()
		badDKPKE[0] = 0x01
		badDKPKE[1] = (badDKPKE[1] & 0xF0) | 0x0D
		if _, err := mlkem.NewPrivateKeyFromExpanded(p, badDKPKE); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("%s accepted non-canonical dkPKE coeff 3329: %v", p, err)
		}
		sk.Destroy()
	}

	verifyMLKEMZeroAndNilKeys(t)
	defer func() {
		if recover() == nil {
			t.Fatal("zero PublicKey.Encapsulate did not panic")
		}
	}()
	var zeroPK mlkem.PublicKey
	_, _ = zeroPK.Encapsulate()
}

func verifyMLKEMZeroAndNilKeys(t *testing.T) {
	t.Helper()
	var nilSK *mlkem.PrivateKey
	var zeroSK mlkem.PrivateKey
	if nilSK.Encapsulator() != nil || zeroSK.Encapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.Encapsulator() returned non-nil interface")
	}
	if zeroSK.Bytes() != nil || zeroSK.ExpandedBytes() != nil || zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected bytes or equality")
	}
	if _, err := zeroSK.Decapsulate(make([]byte, mlkem.MLKEM512CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Decapsulate err = %v, want ErrInvalidKey", err)
	}
}

func TestMLKEMConcurrentDestroyEqualAndZeroAlloc(t *testing.T) {
	sk1, err := mlkem.GenerateKey(mlkem.MLKEM512())
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mlkem.NewPrivateKey(mlkem.MLKEM512(), sk1.Bytes())
	if err != nil {
		t.Fatal(err)
	}

	var ssBuf [mlkem.SharedKeySize]byte
	var ctBuf [mlkem.MLKEM512CiphertextSize]byte
	if allocs := testing.AllocsPerRun(50, func() {
		_ = sk1.PublicKey().EncapsulateTo(ssBuf[:], ctBuf[:])
		_ = sk1.DecapsulateTo(ssBuf[:], ctBuf[:])
	}); !raceEnabled && allocs != 0 {
		t.Fatalf("ML-KEM-512 EncapsulateTo/DecapsulateTo allocs = %v, want 0", allocs)
	}
	var aliasBuf [mlkem.MLKEM512CiphertextSize]byte
	copy(aliasBuf[:], ctBuf[:])
	if err := sk1.DecapsulateTo(aliasBuf[:mlkem.SharedKeySize], aliasBuf[:]); err != nil {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
	if !bytes.Equal(aliasBuf[:mlkem.SharedKeySize], ssBuf[:]) {
		t.Fatal("aliased DecapsulateTo produced wrong shared key")
	}

	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { _, _ = sk1.Decapsulate(ctBuf[:]) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.Decapsulate(ctBuf[:]); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate err = %v, want ErrKeyDestroyed", err)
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
