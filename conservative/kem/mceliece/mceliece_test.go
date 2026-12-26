package mceliece_test

import (
	"bytes"
	"crypto"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/kem/kemtest"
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

	checkMcElieceKeysAndEncap(t, p, sk)
}

func checkMcElieceKeysAndEncap(t *testing.T, p mceliece.Parameters, sk *mceliece.PrivateKey) {
	t.Helper()
	pk2, err := mceliece.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}
	sk2, err := mceliece.NewPrivateKey(p, sk.Bytes(), pk2.Bytes())
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip failed: %v", err)
	}
	defer sk2.Destroy()
	checkMcElieceEncapDecap(t, pk2, sk2)
}

func checkMcElieceEncapDecap(t *testing.T, pk *mceliece.PublicKey, sk *mceliece.PrivateKey) {
	t.Helper()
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

func TestMcElieceHybrid460896X448(t *testing.T) {
	ws, err := mceliece.NewWorkspace(mceliece.McEliece460896())
	if err != nil {
		t.Fatal(err)
	}
	defer ws.Destroy()

	sk, err := mceliece.GenerateHybrid460896X448Key(ws)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkMcElieceHybridRoundTrip(t, sk)
}

func checkMcElieceHybridRoundTrip(t *testing.T, sk *mceliece.Hybrid460896X448PrivateKey) {
	t.Helper()
	pkBytes := sk.PublicKey().Bytes()
	if len(pkBytes) != mceliece.Hybrid460896X448PublicKeySize {
		t.Fatalf("hybrid pk len = %d, want %d", len(pkBytes), mceliece.Hybrid460896X448PublicKeySize)
	}
	pk2, err := mceliece.NewHybrid460896X448PublicKey(pkBytes)
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewHybrid460896X448PublicKey failed: %v", err)
	}
	ss1, ct := pk2.Encapsulate()
	if len(ct) != mceliece.Hybrid460896X448CiphertextSize {
		t.Fatalf("hybrid ct len = %d, want %d", len(ct), mceliece.Hybrid460896X448CiphertextSize)
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("hybrid decaps failed: err=%v", err)
	}
	lowCT := append([]byte(nil), ct...)
	clear(lowCT[156:])
	ssLow, err := sk.Decapsulate(lowCT)
	if err != nil || bytes.Equal(ssLow, ss1) {
		t.Fatalf("hybrid low-order X448 implicit reject failed: err=%v", err)
	}
	checkMcElieceHybridToAndMeta(t, pk2, sk)
}

func checkMcElieceHybridToAndMeta(t *testing.T, pk2 *mceliece.Hybrid460896X448PublicKey, sk *mceliece.Hybrid460896X448PrivateKey) {
	t.Helper()
	var ssTo [mceliece.SharedKeySize]byte
	var ctTo [mceliece.Hybrid460896X448CiphertextSize]byte
	if err := pk2.EncapsulateTo(ssTo[:], ctTo[:]); err != nil {
		t.Fatalf("EncapsulateTo: %v", err)
	}
	var ssDec [mceliece.SharedKeySize]byte
	if err := sk.DecapsulateTo(ssDec[:], ctTo[:]); err != nil || !bytes.Equal(ssTo[:], ssDec[:]) {
		t.Fatalf("DecapsulateTo: %v", err)
	}
	if !sk.Equal(sk) || len(sk.Bytes()) != mceliece.SeedSize {
		t.Fatal("Hybrid460896X448 Equal/Bytes failed")
	}
}

func TestMcElieceHybrid348864X25519AndLowOrderReject(t *testing.T) {
	ws, err := mceliece.NewWorkspace(mceliece.McEliece348864())
	if err != nil {
		t.Fatal(err)
	}
	defer ws.Destroy()

	sk, err := mceliece.GenerateHybrid348864X25519Key(ws)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	pk2, err := mceliece.NewHybrid348864X25519PublicKey(sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewHybrid348864X25519PublicKey failed: %v", err)
	}
	var ss1 [mceliece.SharedKeySize]byte
	var ct [mceliece.Hybrid348864X25519CiphertextSize]byte
	if err := pk2.EncapsulateTo(ss1[:], ct[:]); err != nil {
		t.Fatalf("EncapsulateTo: %v", err)
	}
	var ss2 [mceliece.SharedKeySize]byte
	if err := sk.DecapsulateTo(ss2[:], ct[:]); err != nil || !bytes.Equal(ss1[:], ss2[:]) {
		t.Fatalf("DecapsulateTo: %v", err)
	}
	badPK := sk.PublicKey().Bytes()
	clear(badPK[len(badPK)-32:])
	if _, err := mceliece.NewHybrid348864X25519PublicKey(badPK); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("all-zero X25519 hybrid pk err = %v, want ErrInvalidKey", err)
	}
}

func TestMcElieceMetaDigest(t *testing.T) {
	p := mceliece.McEliece348864f()
	ws, err := mceliece.NewWorkspace(p)
	if err != nil {
		t.Fatal(err)
	}
	defer ws.Destroy()
	spec := kemtest.KEMVectorSpec{
		Scheme:        p.String(),
		Rounds:        kemtest.TestVectorIterations,
		KeySeedLen:    mceliece.SeedSize,
		EncapsSeedLen: mceliece.EncapsSeedSize,
	}
	keygen := func(seed []byte) (crypto.Decapsulator, error) {
		return mceliece.NewPrivateKeyFromSeedWithWorkspace(ws, seed)
	}
	if testing.Short() {
		spec.Rounds = 2
		got, err := kemtest.ComputeKEMTestVectorsSHA256N(spec, keygen)
		if err != nil || got == ([32]byte{}) {
			t.Fatalf("short sanity failed: %v", err)
		}
		return
	}
	got, err := kemtest.ComputeKEMTestVectorsSHA256N(spec, keygen)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256N: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
