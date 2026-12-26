package mceliece_test

import (
	"bytes"
	"crypto"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/mceliece"
)

type mcTestCase struct {
	p     mceliece.Parameters
	pkLen int
	ctLen int
	skLen int
}

func TestMcEliece348864AndSemiSysAnd460896RoundTrip(t *testing.T) {
	sets := []mcTestCase{
		{mceliece.McEliece348864(), 261120, 96, 6492},
		{mceliece.McEliece348864f(), 261120, 96, 6492},
		{mceliece.McEliece460896f(), 524160, 156, 13608},
	}
	for _, tc := range sets {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkMcElieceSetRoundTrip(t, tc)
		})
	}
}

func checkMcElieceSetRoundTrip(t *testing.T, tc mcTestCase) {
	t.Helper()
	p := tc.p
	if p.PublicKeySize() != tc.pkLen || p.CiphertextSize() != tc.ctLen || p.PrivateKeySize() != tc.skLen {
		t.Fatalf("size mismatch for %s", p)
	}
	ws, err := mceliece.NewWorkspace(p)
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	defer ws.Destroy()

	sk, err := mceliece.GenerateKeyWithWorkspace(ws)
	if err != nil {
		t.Fatalf("GenerateKeyWithWorkspace: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Decapsulator = sk
	var _ crypto.Encapsulator = sk.PublicKey()

	checkMcElieceSeedRoundTrip(t, ws, sk)
	checkMcElieceKeysAndEncap(t, p, sk)
}

func checkMcElieceSeedRoundTrip(t *testing.T, ws *mceliece.Workspace, sk *mceliece.PrivateKey) {
	t.Helper()
	seed, err := sk.Seed()
	if err != nil || len(seed) != mceliece.SeedSize {
		t.Fatalf("Seed failed: err=%v", err)
	}
	skSeed, err := mceliece.NewPrivateKeyWithWorkspace(ws, seed)
	if err != nil || !skSeed.Equal(sk) {
		t.Fatalf("NewPrivateKeyWithWorkspace(seed) mismatch: %v", err)
	}
	defer skSeed.Destroy()
}

func checkMcElieceKeysAndEncap(t *testing.T, p mceliece.Parameters, sk *mceliece.PrivateKey) {
	t.Helper()
	pk2, err := mceliece.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	exp, err := sk.ExpandedBytes()
	if err != nil {
		t.Fatalf("ExpandedBytes: %v", err)
	}
	sk2, err := mceliece.NewPrivateKeyFromExpanded(p, exp, pk2.Bytes())
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKeyFromExpanded round-trip failed: %v", err)
	}
	defer sk2.Destroy()
	if _, err := sk2.Seed(); !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("expanded key Seed() err = %v, want ErrNoSeed", err)
	}
	// Freivalds check must reject any tampered PK bit or tampered Goppa polynomial byte.
	badPK := pk2.Bytes()
	badPK[len(badPK)/2] ^= 0x01
	if _, err := mceliece.NewPrivateKeyFromExpanded(p, exp, badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("tampered PK in NewPrivateKeyFromExpanded err = %v, want ErrInvalidKey", err)
	}
	badSK := append([]byte(nil), exp...)
	badSK[42] ^= 0x01
	if _, err := mceliece.NewPrivateKeyFromExpanded(p, badSK, pk2.Bytes()); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("tampered SK in NewPrivateKeyFromExpanded err = %v, want ErrInvalidKey", err)
	}
	checkMcElieceEncapDecap(t, pk2, sk2)
}

func checkMcElieceEncapDecap(t *testing.T, pk *mceliece.PublicKey, sk *mceliece.PrivateKey) {
	t.Helper()
	overlap := make([]byte, pk.Parameters().CiphertextSize())
	if err := pk.EncapsulateTo(overlap[:mceliece.SharedKeySize], overlap); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("EncapsulateTo overlap err = %v, want ErrInvalidInput", err)
	}
	ss1, ct := pk.Encapsulate()
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("encaps/decaps mismatch: err=%v", err)
	}
	badCT := append([]byte(nil), ct...)
	badCT[0] ^= 0x01
	ssBad1, err1 := sk.Decapsulate(badCT)
	ssBad2, err2 := sk.Decapsulate(badCT)
	if err1 != nil || err2 != nil || !bytes.Equal(ssBad1, ssBad2) || bytes.Equal(ssBad1, ss1) {
		t.Fatal("implicit reject invariant failed")
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroPK mceliece.PublicKey
	var nilPK *mceliece.PublicKey
	if err := zeroPK.EncapsulateTo(make([]byte, 32), make([]byte, 96)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.EncapsulateTo err = %v", err)
	}
	if err := nilPK.EncapsulateTo(make([]byte, 32), make([]byte, 96)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilPK.EncapsulateTo err = %v", err)
	}
	var zeroSK mceliece.PrivateKey
	var nilSK *mceliece.PrivateKey
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Seed err = %v", err)
	}
	if _, err := nilSK.ExpandedBytes(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.ExpandedBytes err = %v", err)
	}
	if _, err := zeroSK.Decapsulate(make([]byte, 96)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Decapsulate err = %v", err)
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}

func TestMcElieceParameterMetadataAll10Sets(t *testing.T) {
	all := []struct {
		p     mceliece.Parameters
		pkLen int
		ctLen int
		skLen int
	}{
		{mceliece.McEliece348864(), 261120, 96, 6492},
		{mceliece.McEliece348864f(), 261120, 96, 6492},
		{mceliece.McEliece460896(), 524160, 156, 13608},
		{mceliece.McEliece460896f(), 524160, 156, 13608},
		{mceliece.McEliece6688128(), 1044992, 208, 13932},
		{mceliece.McEliece6688128f(), 1044992, 208, 13932},
		{mceliece.McEliece6960119(), 1047319, 194, 13948},
		{mceliece.McEliece6960119f(), 1047319, 194, 13948},
		{mceliece.McEliece8192128(), 1357824, 208, 14120},
		{mceliece.McEliece8192128f(), 1357824, 208, 14120},
	}
	for _, tc := range all {
		if tc.p.PublicKeySize() != tc.pkLen || tc.p.CiphertextSize() != tc.ctLen || tc.p.PrivateKeySize() != tc.skLen {
			t.Fatalf("%s sizes mismatch", tc.p)
		}
	}
}

func TestMcElieceWorkspaceZeroAllocReuse(t *testing.T) {
	p := mceliece.McEliece348864f()
	ws, err := mceliece.NewWorkspace(p)
	if err != nil {
		t.Fatal(err)
	}
	defer ws.Destroy()

	seed := make([]byte, mceliece.SeedSize)
	seed[0] = 0x5A
	pkBuf := make([]byte, p.PublicKeySize())
	skBuf := make([]byte, p.PrivateKeySize())

	allocs := testing.AllocsPerRun(2, func() {
		if err := mceliece.GenerateKeyBytesWithWorkspace(ws, seed, pkBuf, skBuf); err != nil {
			t.Fatal(err)
		}
	})
	if allocs != 0 {
		t.Fatalf("GenerateKeyBytesWithWorkspace allocs = %v, want 0", allocs)
	}
	ws.Destroy()
	if err := mceliece.GenerateKeyBytesWithWorkspace(ws, seed, pkBuf, skBuf); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed workspace err = %v, want ErrKeyDestroyed", err)
	}
}
