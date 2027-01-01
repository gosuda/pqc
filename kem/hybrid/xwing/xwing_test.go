package xwing_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/xwing"
)

func TestXWingRejectLowOrderPublicKeysAndCiphertexts(t *testing.T) {
	sk, err := xwing.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	lowOrder := [][32]byte{
		{},
		{1},
		{0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00},
		{0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef, 0x5b, 0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f, 0x11, 0x57},
		{0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f},
		{0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f},
		{0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f},
	}
	basePK, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	ss, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	checkLowOrderInputs(t, sk, encapFixture{basePK, ss, ct}, lowOrder)
}

type encapFixture struct{ pk, ss, ct []byte }

func checkLowOrderInputs(t *testing.T, sk *xwing.PrivateKey, v encapFixture, lowOrder [][32]byte) {
	t.Helper()
	for i, pt := range lowOrder {
		for _, hiBit := range []byte{0x00, 0x80} {
			mod := pt
			mod[31] ^= hiBit
			badPK := append([]byte(nil), v.pk...)
			copy(badPK[len(badPK)-32:], mod[:])
			if _, err := xwing.ImportPublicKey(badPK); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("low-order PK[%d] hi=0x%x accepted: %v", i, hiBit, err)
			}
			badCT := append([]byte(nil), v.ct...)
			copy(badCT[len(badCT)-32:], mod[:])
			if _, err := sk.Decapsulate(badCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
				t.Fatalf("low-order CT[%d] hi=0x%x err = %v, want ErrInvalidCiphertext", i, hiBit, err)
			}
		}
	}

	badCT := append([]byte(nil), v.ct...)
	badCT[0] ^= 0x01
	ssBad, err := sk.Decapsulate(badCT)
	if err != nil || bytes.Equal(ssBad, v.ss) {
		t.Fatalf("tampered ML-KEM ct: err=%v equal=%v", err, bytes.Equal(ssBad, v.ss))
	}

	overlap := make([]byte, xwing.CiphertextSize)
	if err := sk.PublicKey().EncapsulateTo(overlap[:xwing.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("EncapsulateTo overlap err = %v, want ErrInvalidInput", err)
	}
}

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	checkFIPS140OnlyXWingConstructors(t)
	checkFIPS140OnlyXWingInvalidKeys(t)
}

func checkFIPS140OnlyXWingConstructors(t *testing.T) {
	t.Helper()
	if sk, err := xwing.GenerateKey(); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("GenerateKey: err = %v, want ErrUnsupportedSuite and no key", err)
	}
	for _, seed := range [][]byte{nil, make([]byte, xwing.SeedSize)} {
		if sk, err := xwing.ImportSeed(seed); sk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Errorf("ImportSeed(%d bytes): err = %v, want ErrUnsupportedSuite and no key", len(seed), err)
		}
	}
	for _, raw := range [][]byte{nil, make([]byte, xwing.PublicKeySize)} {
		if pk, err := xwing.ImportPublicKey(raw); pk != nil || !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Errorf("ImportPublicKey(%d bytes): err = %v, want ErrUnsupportedSuite and no key", len(raw), err)
		}
	}
}

func checkFIPS140OnlyXWingInvalidKeys(t *testing.T) {
	t.Helper()
	var ss [xwing.SharedKeySize]byte
	var ct [xwing.CiphertextSize]byte
	for _, pk := range []*xwing.PublicKey{nil, {}} {
		if err := pk.EncapsulateTo(ss[:], ct[:]); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("EncapsulateTo (nil key: %t): err = %v, want ErrInvalidKey", pk == nil, err)
		}
	}
	for _, sk := range []*xwing.PrivateKey{nil, {}} {
		if err := sk.DecapsulateTo(ss[:], ct[:]); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("DecapsulateTo (nil key: %t): err = %v, want ErrInvalidKey", sk == nil, err)
		}
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var nilSK *xwing.PrivateKey
	var zeroSK xwing.PrivateKey
	if nilSK.AsDecapsulator() != nil || zeroSK.AsDecapsulator() != nil {
		t.Fatal("nil or zero PrivateKey.AsDecapsulator() returned non-nil interface")
	}
	if _, err := nilSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil ExportSeed err = %v", err)
	}
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportSeed err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey.Equal returned true")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.Decapsulate(make([]byte, xwing.CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.Decapsulate err = %v, want ErrInvalidKey", err)
	}
}

func TestZeroPublicKeySafety(t *testing.T) {
	var zeroPK xwing.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, xwing.SharedKeySize), make([]byte, xwing.CiphertextSize)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.EncapsulateTo err = %v, want ErrInvalidKey", err)
	}
	if ss, ct, err := zeroPK.Encapsulate(); ss != nil || ct != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey.Encapsulate error = %v, want ErrInvalidKey and no output", err)
	}
}

func TestXWingConcurrentDestroyEqual(t *testing.T) {
	sk1, err := xwing.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := xwing.ImportSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	ss, ct, err := sk1.PublicKey().Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	aliasBuf := append([]byte(nil), ct...)
	if err := sk1.DecapsulateTo(aliasBuf[:xwing.SharedKeySize], aliasBuf); err != nil || !bytes.Equal(aliasBuf[:xwing.SharedKeySize], ss) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { _, _ = sk1.Decapsulate(ct) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk1.ExportSeed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ExportSeed = %v, want ErrKeyDestroyed", err)
	}
}
