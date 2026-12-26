package frodo_test

import (
	"bytes"
	"crypto"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/frodo"
)

type frodoTestCase struct {
	p     frodo.Parameters
	pkLen int
	ctLen int
	skLen int
}

func TestFrodoAllSixISOSetsRoundTrip(t *testing.T) {
	sets := []frodoTestCase{
		{frodo.FrodoKEM640AES(), 9616, 9752, 19888},
		{frodo.FrodoKEM640SHAKE(), 9616, 9752, 19888},
		{frodo.FrodoKEM976AES(), 15632, 15792, 31296},
		{frodo.FrodoKEM976SHAKE(), 15632, 15792, 31296},
		{frodo.FrodoKEM1344AES(), 21520, 21696, 43088},
		{frodo.FrodoKEM1344SHAKE(), 21520, 21696, 43088},
	}
	for _, tc := range sets {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkFrodoSetRoundTrip(t, tc)
		})
	}
}

func checkFrodoSetRoundTrip(t *testing.T, tc frodoTestCase) {
	t.Helper()
	p := tc.p
	if p.PublicKeySize() != tc.pkLen || p.CiphertextSize() != tc.ctLen || p.PrivateKeySize() != tc.skLen {
		t.Fatalf("size mismatch for %s", p)
	}
	sk, err := frodo.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	pk2, err := frodo.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	sk2 := checkFrodoSeedAndExpanded(t, p, sk)
	defer sk2.Destroy()

	checkFrodoEncapDecap(t, pk2, sk2, tc.ctLen)
}

func checkFrodoSeedAndExpanded(t *testing.T, p frodo.Parameters, sk *frodo.PrivateKey) *frodo.PrivateKey {
	t.Helper()
	seed, err := sk.Seed()
	if err != nil || len(seed) != p.SeedSize() {
		t.Fatalf("Seed failed: err=%v", err)
	}
	skSeed, err := frodo.NewPrivateKey(p, seed)
	if err != nil || !skSeed.Equal(sk) {
		t.Fatalf("NewPrivateKey(seed) round-trip failed: %v", err)
	}
	defer skSeed.Destroy()

	exp, err := sk.ExpandedBytes()
	if err != nil {
		t.Fatalf("ExpandedBytes: %v", err)
	}
	sk2, err := frodo.NewPrivateKeyFromExpanded(p, exp)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKeyFromExpanded round-trip failed: %v", err)
	}
	if _, err := sk2.Seed(); !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("expanded key Seed() err = %v, want ErrNoSeed", err)
	}
	return sk2
}

func checkFrodoEncapDecap(t *testing.T, pk *frodo.PublicKey, sk *frodo.PrivateKey, ctLen int) {
	t.Helper()
	p := pk.Parameters()
	overlap := make([]byte, ctLen)
	if err := pk.EncapsulateTo(overlap[:p.SharedKeySize()], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("EncapsulateTo overlap err = %v, want ErrInvalidInput", err)
	}
	ss1, ct := pk.Encapsulate()
	if len(ss1) != p.SharedKeySize() || len(ct) != ctLen {
		t.Fatalf("ss/ct len mismatch: %d/%d", len(ss1), len(ct))
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate mismatch: %v", err)
	}
	checkFrodoRejectAndAlias(t, sk, ss1, ct)
}

func checkFrodoRejectAndAlias(t *testing.T, sk *frodo.PrivateKey, ss1, ct []byte) {
	t.Helper()
	p := sk.Parameters()
	badCT := append([]byte(nil), ct...)
	badCT[0] ^= 0x01
	ssBad1, err := sk.Decapsulate(badCT)
	ssBad2, err2 := sk.Decapsulate(badCT)
	if err != nil || err2 != nil || !bytes.Equal(ssBad1, ssBad2) || bytes.Equal(ssBad1, ss1) {
		t.Fatal("implicit reject invariant failed")
	}
	buf := append([]byte(nil), ct...)
	if err := sk.DecapsulateTo(buf[:p.SharedKeySize()], buf); err != nil || !bytes.Equal(buf[:p.SharedKeySize()], ss1) {
		t.Fatalf("aliased DecapsulateTo failed: %v", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroPK frodo.PublicKey
	var nilPK *frodo.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, 16), make([]byte, 9752)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.EncapsulateTo err = %v", err)
	}
	if err := nilPK.EncapsulateTo(make([]byte, 16), make([]byte, 9752)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilPK.EncapsulateTo err = %v", err)
	}
	var zeroSK frodo.PrivateKey
	var nilSK *frodo.PrivateKey
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Seed err = %v", err)
	}
	if _, err := nilSK.ExpandedBytes(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.ExpandedBytes err = %v", err)
	}
	if _, err := zeroSK.Decapsulate(make([]byte, 9752)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Decapsulate err = %v", err)
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}

func TestFrodoConcurrencyAndErrors(t *testing.T) {
	p := frodo.FrodoKEM640SHAKE()
	sk1, err := frodo.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	exp, err := sk1.ExpandedBytes()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := frodo.NewPrivateKeyFromExpanded(p, exp)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := sk1.Decapsulate(make([]byte, p.CiphertextSize()-1)); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("short ct err = %v", err)
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.Decapsulate(make([]byte, p.CiphertextSize())); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate err = %v", err)
	}
}

func checkFrodoZeroAlloc(t *testing.T, p frodo.Parameters) {
	t.Helper()
	sk, err := frodo.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, p.SharedKeySize())
	ct := make([]byte, p.CiphertextSize())
	if allocs := testing.AllocsPerRun(2, func() {
		if err := pk.EncapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); !raceEnabled && allocs != 0 {
		t.Fatalf("%s EncapsulateTo allocs = %v, want 0", p, allocs)
	}
	if allocs := testing.AllocsPerRun(2, func() {
		if err := sk.DecapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); !raceEnabled && allocs != 0 {
		t.Fatalf("%s DecapsulateTo allocs = %v, want 0", p, allocs)
	}
}

func TestFrodoZeroAllocSHAKE(t *testing.T) {
	for _, p := range []frodo.Parameters{frodo.FrodoKEM640SHAKE(), frodo.FrodoKEM976SHAKE()} {
		checkFrodoZeroAlloc(t, p)
	}
}
