package mlkem_test

import (
	"bytes"
	"crypto/fips140"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"sync"
	"testing"

	"gosuda.org/pqc"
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
	if verifyMLKEMStrictLocalDenied(t, p, sk, err) {
		return
	}
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	pk2, err := p.ImportPublicKey(exportMLKEMPublic(t, sk.PublicKey()))
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("ImportPublicKey round-trip failed: %v", err)
	}
	ss1, ct := encapsulateMLKEM(t, pk2)
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate mismatch: err=%v", err)
	}
	sample := mlkemSample{params: p, sk: sk, ss: ss1, ct: ct}
	skExp := verifyMLKEMExpanded(t, sample)
	if skExp != nil {
		defer skExp.Destroy()
	}
	verifyMLKEMReject(t, sample, skExp)
}

func verifyMLKEMStrictLocalDenied(t *testing.T, p mlkem.Parameters, sk *mlkem.PrivateKey, err error) bool {
	t.Helper()
	if p != mlkem.MLKEM512() || !fips140.Enforced() {
		return false
	}
	if sk != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("strict ML-KEM-512 key creation incorrectly permitted: %v", err)
	}
	return true
}

func exportMLKEMPublic(t testing.TB, pk *mlkem.PublicKey) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return raw
}

func encapsulateMLKEM(t testing.TB, pk *mlkem.PublicKey) ([]byte, []byte) {
	t.Helper()
	ss, ct, err := pk.Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	return ss, ct
}

type mlkemSample struct {
	params mlkem.Parameters
	sk     *mlkem.PrivateKey
	ss     []byte
	ct     []byte
}

func verifyMLKEMExpanded(t *testing.T, s mlkemSample) *mlkem.PrivateKey {
	t.Helper()
	exp, err := s.sk.ExportExpanded()
	if fips140.Enabled() && s.params != mlkem.MLKEM512() {
		if !errors.Is(err, pqc.ErrKeyNotExportable) {
			t.Fatalf("%s FIPS ExportExpanded err = %v, want ErrKeyNotExportable", s.params, err)
		}
		return nil
	}
	if err != nil {
		t.Fatalf("ExportExpanded: %v", err)
	}
	return loadAndCheckExpanded(t, s, exp)
}

func loadAndCheckExpanded(t *testing.T, s mlkemSample, exp []byte) *mlkem.PrivateKey {
	t.Helper()
	skExp, err := s.params.ImportExpandedKey(exp)
	if err != nil {
		t.Fatalf("ImportExpandedKey: %v", err)
	}
	if _, err := skExp.ExportSeed(); !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("expanded key ExportSeed() err = %v, want ErrNoSeed", err)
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
	if err != nil || bytes.Equal(rej1, s.ss) {
		t.Fatalf("implicit rejection failed: err=%v", err)
	}
	if skExp != nil {
		rej2, err2 := skExp.Decapsulate(badCT)
		if err2 != nil || !bytes.Equal(rej1, rej2) {
			t.Fatal("implicit rejection mismatch between seed and expanded key")
		}
	}
	if _, err := s.sk.Decapsulate(s.ct[:len(s.ct)-1]); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("short ct err = %v, want ErrInvalidCiphertext", err)
	}
}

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
			sk, err := tc.params.ImportSeed(seed)
			if verifyMLKEMStrictLocalDenied(t, tc.params, sk, err) {
				return
			}
			if err != nil {
				t.Fatalf("ImportSeed: %v", err)
			}
			defer sk.Destroy()
			ekSum := sha256.Sum256(exportMLKEMPublic(t, sk.PublicKey()))
			if got := hex.EncodeToString(ekSum[:]); got != tc.ekSHA256 {
				t.Fatalf("%s ACVP ek sha256 = %s, want %s", tc.params, got, tc.ekSHA256)
			}
			verifyMLKEMACVPExpanded(t, sk, tc.dkSHA256)
		})
	}
}

func verifyMLKEMACVPExpanded(t *testing.T, sk *mlkem.PrivateKey, want string) {
	t.Helper()
	params := sk.Parameters()
	exp, err := sk.ExportExpanded()
	if fips140.Enabled() && params != mlkem.MLKEM512() {
		if !errors.Is(err, pqc.ErrKeyNotExportable) {
			t.Fatalf("%s FIPS ExportExpanded err = %v, want ErrKeyNotExportable", params, err)
		}
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	dkSum := sha256.Sum256(exp)
	if got := hex.EncodeToString(dkSum[:]); got != want {
		t.Fatalf("%s ACVP dk sha256 = %s, want %s", params, got, want)
	}
}

func verifyNonCanonicalExpandedDK(t *testing.T, p mlkem.Parameters, sk *mlkem.PrivateKey) {
	t.Helper()
	badDK, err := sk.ExportExpanded()
	if fips140.Enabled() && p != mlkem.MLKEM512() {
		if !errors.Is(err, pqc.ErrKeyNotExportable) {
			t.Fatalf("%s FIPS ExportExpanded err = %v, want ErrKeyNotExportable", p, err)
		}
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	badDK[len(badDK)-40] ^= 0x01
	if _, err := p.ImportExpandedKey(badDK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s accepted corrupted H(ek) expanded DK: %v", p, err)
	}

	badDKPKE, _ := sk.ExportExpanded()
	badDKPKE[0] = 0x01
	badDKPKE[1] = (badDKPKE[1] & 0xF0) | 0x0D
	if _, err := p.ImportExpandedKey(badDKPKE); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s accepted non-canonical dkPKE coeff 3329: %v", p, err)
	}
}

func TestMLKEMNonCanonicalChecksAndEdgeCases(t *testing.T) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		sk, err := mlkem.GenerateKey(p)
		if verifyMLKEMStrictLocalDenied(t, p, sk, err) {
			verifyNonCanonicalMLKEMPublic(t, p, make([]byte, p.PublicKeySize()))
			continue
		}
		if err != nil {
			t.Fatal(err)
		}
		verifyNonCanonicalMLKEMPublic(t, p, exportMLKEMPublic(t, sk.PublicKey()))
		verifyNonCanonicalExpandedDK(t, p, sk)

		// EncapsulateTo must reject overlapping sharedKey and ciphertext slices.
		overlap := make([]byte, p.CiphertextSize())
		if err := sk.PublicKey().EncapsulateTo(overlap[:mlkem.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("%s EncapsulateTo overlap err = %v, want ErrInvalidInput", p, err)
		}
		sk.Destroy()
	}
}

func verifyNonCanonicalMLKEMPublic(t *testing.T, p mlkem.Parameters, badPK []byte) {
	t.Helper()
	badPK[0] = 0x01
	badPK[1] = (badPK[1] & 0xF0) | 0x0D
	if _, err := p.ImportPublicKey(badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s accepted non-canonical PK coeff 3329: %v", p, err)
	}
}

func verifyZeroMLKEMPrivateKey(t *testing.T) {
	t.Helper()
	var nilSK *mlkem.PrivateKey
	var zeroSK mlkem.PrivateKey
	if nilSK.AsDecapsulator() != nil || zeroSK.AsDecapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.AsDecapsulator() returned non-nil interface")
	}
	if _, err := nilSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil ExportSeed err = %v", err)
	}
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportSeed err = %v", err)
	}
	if _, err := zeroSK.ExportExpanded(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportExpanded err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey.Equal returned true")
	}
	if _, err := zeroSK.Decapsulate(make([]byte, mlkem.MLKEM512CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Decapsulate err = %v, want ErrInvalidKey", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroP mlkem.Parameters
	if zeroP.String() != "ML-KEM-invalid" || zeroP.PublicKeySize() != 0 || zeroP.SeedSize() != 0 || zeroP.CiphertextSize() != 0 || zeroP.SharedKeySize() != 0 {
		t.Fatalf("zero Parameters returned unexpected metadata: %+v", zeroP)
	}
	verifyZeroMLKEMPrivateKey(t)
	verifyZeroMLKEMPublicKey(t)
}

func verifyZeroMLKEMPublicKey(t *testing.T) {
	t.Helper()
	var zeroPK mlkem.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, mlkem.SharedKeySize), make([]byte, mlkem.MLKEM512CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
	if ss, ct, err := zeroPK.Encapsulate(); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.Encapsulate returned %v", err)
	}
	if pk, err := zeroPK.AsEncapsulator(); pk != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.AsEncapsulator returned %v", err)
	}
}

func verifyMLKEMZeroAllocAndAlias(t *testing.T, sk1 *mlkem.PrivateKey) [mlkem.MLKEM512CiphertextSize]byte {
	t.Helper()
	checkMLKEMSeedExportAllocs(t, sk1)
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
	return ctBuf
}

type acvpExpandedFixture struct {
	Name   string `json:"name"`
	Seed   string `json:"seed"`
	DK     string `json:"dk"`
	DKHash string `json:"dk_sha256"`
}

func mlkemParamsByName(name string) (mlkem.Parameters, bool) {
	switch name {
	case "ML-KEM-768":
		return mlkem.MLKEM768(), true
	case "ML-KEM-1024":
		return mlkem.MLKEM1024(), true
	default:
		return mlkem.Parameters{}, false
	}
}

func verifyExpandedDecapBehavior(t *testing.T, skExp *mlkem.PrivateKey) {
	t.Helper()
	ss1, ct := encapsulateMLKEM(t, skExp.PublicKey())
	var ssBuf [mlkem.SharedKeySize]byte
	if ssExp, err := skExp.Decapsulate(ct); err != nil || !bytes.Equal(ssExp, ss1) {
		t.Fatalf("expanded Decapsulate mismatch: err=%v", err)
	}
	if err := skExp.DecapsulateTo(ssBuf[:], ct); err != nil || !bytes.Equal(ssBuf[:], ss1) {
		t.Fatalf("expanded DecapsulateTo mismatch: err=%v", err)
	}
}

func verifyExpandedOnlyFIPSBehavior(t *testing.T, p mlkem.Parameters, seed, dk []byte) {
	t.Helper()
	skSeed, err := p.ImportSeed(seed)
	if err != nil {
		t.Fatalf("ImportSeed(%s): %v", p, err)
	}
	defer skSeed.Destroy()
	skExp, err := p.ImportExpandedKey(dk)
	if fips140.Enabled() {
		if skExp != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("FIPS ImportExpandedKey(%s): %v, want ErrUnsupportedSuite", p, err)
		}
		verifyExpandedDecapBehavior(t, skSeed)
		return
	}
	if err != nil {
		t.Fatalf("ImportExpandedKey(%s): %v", p, err)
	}
	defer skExp.Destroy()
	if !skSeed.Equal(skExp) || !skExp.Equal(skSeed) {
		t.Fatalf("%s Equal(seed, expanded) returned false", p)
	}
	verifyExpandedDecapBehavior(t, skExp)
}

func TestMLKEMExpandedOnlyFIPSRejection(t *testing.T) {
	raw, err := os.ReadFile("testdata/acvp_mlkem_expanded.json")
	if err != nil {
		t.Fatalf("read fixture: %v", err)
	}
	var fixtures []acvpExpandedFixture
	if err := json.Unmarshal(raw, &fixtures); err != nil {
		t.Fatalf("unmarshal fixture: %v", err)
	}
	for _, f := range fixtures {
		p, ok := mlkemParamsByName(f.Name)
		if !ok {
			t.Fatalf("unknown fixture %q", f.Name)
		}
		seed, err := hex.DecodeString(f.Seed)
		if err != nil {
			t.Fatalf("%s decode seed: %v", f.Name, err)
		}
		dk, err := hex.DecodeString(f.DK)
		if err != nil {
			t.Fatalf("%s decode dk: %v", f.Name, err)
		}
		dkSum := sha256.Sum256(dk)
		if got := hex.EncodeToString(dkSum[:]); got != f.DKHash {
			t.Fatalf("%s fixture dk sha256 = %s, want %s", f.Name, got, f.DKHash)
		}
		t.Run(f.Name, func(t *testing.T) {
			verifyExpandedOnlyFIPSBehavior(t, p, seed, dk)
		})
	}
}

func TestMLKEMConcurrentDestroyEqualAndZeroAlloc(t *testing.T) {
	p := mlkem.MLKEM512()
	sk1, err := mlkem.GenerateKey(p)
	if verifyMLKEMStrictLocalDenied(t, p, sk1, err) {
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mlkem.MLKEM512().ImportSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	ctBuf := verifyMLKEMZeroAllocAndAlias(t, sk1)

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
	if _, err := sk1.ExportSeed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ExportSeed err = %v, want ErrKeyDestroyed", err)
	}
}
