package mldsaed448_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"strings"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
)

func TestCompositeMLDSA87Ed448RoundTripAndTamper(t *testing.T) {
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Signer = sk
	var _ crypto.MessageSigner = sk

	pkBytes := sk.PublicKey().Bytes()
	if len(pkBytes) != mldsaed448.PublicKeySize {
		t.Fatalf("pk len = %d, want %d", len(pkBytes), mldsaed448.PublicKeySize)
	}
	pk2, err := mldsaed448.NewPublicKey(pkBytes)
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}

	msg := []byte("lamps-composite-mldsa87-ed448")
	opts := &pqc.SignOptions{Context: "comp-ctx-448"}
	sig, err := sk.SignMessage(rand.Reader, msg, opts)
	if err != nil {
		t.Fatalf("SignMessage: %v", err)
	}
	if len(sig) != mldsaed448.SignatureSize {
		t.Fatalf("sig len = %d, want %d", len(sig), mldsaed448.SignatureSize)
	}
	if err := mldsaed448.Verify(pk2, msg, sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	verifyComposite448TamperCases(t, composite448TamperCtx{sk: sk, pk: pk2, msg: msg, sig: sig, opts: opts})
}

type composite448TamperCtx struct {
	sk   *mldsaed448.PrivateKey
	pk   *mldsaed448.PublicKey
	msg  []byte
	sig  []byte
	opts *pqc.SignOptions
}

func verifyComposite448TamperCases(t *testing.T, tc composite448TamperCtx) {
	t.Helper()
	badPQ := append([]byte(nil), tc.sig...)
	badPQ[0] ^= 0x01
	if err := mldsaed448.Verify(tc.pk, tc.msg, badPQ, tc.opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered ML-DSA half err = %v", err)
	}
	badEd := append([]byte(nil), tc.sig...)
	badEd[len(badEd)-1] ^= 0x01
	if err := mldsaed448.Verify(tc.pk, tc.msg, badEd, tc.opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered Ed448 half err = %v", err)
	}
	if err := mldsaed448.Verify(tc.pk, tc.msg, tc.sig, &pqc.SignOptions{Context: "other"}); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong ctx err = %v", err)
	}
	if _, err := tc.sk.Sign(rand.Reader, tc.msg, &pqc.SignOptions{ExternalMu: true}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("ExternalMu err = %v, want ErrInvalidInput", err)
	}
	if _, err := tc.sk.Sign(rand.Reader, tc.msg, &pqc.SignOptions{PreHash: pqc.PreHashSHA256}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("PreHash err = %v, want ErrInvalidInput", err)
	}
	if _, err := tc.sk.Sign(rand.Reader, tc.msg, &pqc.SignOptions{Context: strings.Repeat("x", 256)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("long ctx err = %v, want ErrContextTooLong", err)
	}
}

func checkZeroPrivateKey(t *testing.T) {
	t.Helper()
	var nilSK *mldsaed448.PrivateKey
	var zeroSK mldsaed448.PrivateKey
	if nilSK.Public() != nil || zeroSK.Public() != nil {
		t.Fatal("nil or zero PrivateKey.Public() returned non-nil interface")
	}
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Seed err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.SignDeterministic([]byte("msg"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.SignDeterministic err = %v, want ErrInvalidKey", err)
	}
}

type badSignerOpts struct{}

func (badSignerOpts) HashFunc() crypto.Hash { return 0 }

func TestZeroValueAndNilSafety(t *testing.T) {
	checkZeroPrivateKey(t)
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if _, err := sk.Sign(rand.Reader, []byte("msg"), badSignerOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown SignerOpts err = %v, want ErrInvalidInput", err)
	}
}

func TestComposite448ZeroKeyAndConcurrentDestroyEqual(t *testing.T) {
	checkZeroPrivateKey(t)
	sk1, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.Seed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mldsaed448.NewPrivateKey(seed1)
	if err != nil {
		t.Fatal(err)
	}
	if !sk1.Equal(sk2) {
		t.Fatal("identical composite seed keys not equal")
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

func TestComposite448TestVectorsDigest(t *testing.T) {
	got, err := kemtest.ComputeSigTestVectorsSHA256("COMPSIG-MLDSA87-Ed448-SHAKE256", mldsaed448.SeedSize, 32, func(seed, msg []byte) ([]byte, []byte, error) {
		sk, err := mldsaed448.NewPrivateKey(seed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := mldsaed448.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
			return nil, nil, err
		}
		return sk.PublicKey().Bytes(), sig, nil
	})
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}

func badEd448PublicKeyCases(validEd []byte) []struct {
	name string
	raw  [ed448.PublicKeySize]byte
} {
	var idPt, order2Pt, order4PosPt, order4NegPt [ed448.PublicKeySize]byte
	idPt[0] = 0x01
	for i := range 56 {
		order2Pt[i] = 0xFF
	}
	order2Pt[0] = 0xFE
	order2Pt[28] = 0xFE
	order4PosPt[56] = 0x80

	var yEqP, yEqPPlus1, x0Sign1, badHighBits [ed448.PublicKeySize]byte
	for i := range 56 {
		yEqP[i] = 0xFF
	}
	yEqP[28] = 0xFE
	for i := 28; i < 56; i++ {
		yEqPPlus1[i] = 0xFF
	}
	x0Sign1[0] = 0x01
	x0Sign1[56] = 0x80
	copy(badHighBits[:], validEd)
	badHighBits[56] |= 0x01

	return []struct {
		name string
		raw  [ed448.PublicKeySize]byte
	}{
		{"torsion_identity_0_1", idPt},
		{"torsion_order2_0_p_minus_1", order2Pt},
		{"torsion_order4_plus1_0", order4PosPt},
		{"torsion_order4_minus1_0", order4NegPt},
		{"non_canonical_y_eq_p", yEqP},
		{"non_canonical_y_eq_p_plus_1", yEqPPlus1},
		{"non_canonical_x0_sign1", x0Sign1},
		{"non_canonical_byte56_low_bits", badHighBits},
	}
}

func TestComposite448InvalidEd448PublicKeyRejected(t *testing.T) {
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	basePK := sk.PublicKey().Bytes()
	validEd := basePK[mldsa.MLDSA87PublicKeySize:]

	for _, tc := range badEd448PublicKeyCases(validEd) {
		bad := append([]byte(nil), basePK...)
		copy(bad[mldsa.MLDSA87PublicKeySize:], tc.raw[:])
		if _, err := mldsaed448.NewPublicKey(bad); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("NewPublicKey accepted %s: err = %v, want ErrInvalidKey", tc.name, err)
		}
	}
}
