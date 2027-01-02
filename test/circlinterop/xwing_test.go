package circlinterop_test

import (
	"bytes"
	"errors"
	"testing"

	"github.com/cloudflare/circl/kem"
	circlxwing "github.com/cloudflare/circl/kem/xwing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/mlkem"
)

type xwingKeyBundle struct {
	pqcSK     *xwing.PrivateKey
	cSK       *circlxwing.PrivateKey
	cPK       *circlxwing.PublicKey
	cPKPacked [circlxwing.PublicKeySize]byte
}

func deriveXWingBundle(t *testing.T, idx uint64) xwingKeyBundle {
	t.Helper()
	seed := deterministicBytes("xwing-seed", idx, xwing.SeedSize)

	pqcSK, err := xwing.ImportSeed(seed)
	mustOK(t, err, "pqc ImportSeed")

	cSK, cPK := circlxwing.DeriveKeyPair(seed)
	var kb xwingKeyBundle
	kb.pqcSK = pqcSK
	kb.cSK = cSK
	kb.cPK = cPK
	cPK.Pack(kb.cPKPacked[:])

	cSKRaw, cPKRaw := circlxwing.DeriveKeyPairPacked(seed)
	if !bytes.Equal(cSKRaw, seed) || !bytes.Equal(cPKRaw, kb.cPKPacked[:]) {
		pqcSK.Destroy()
		t.Fatalf("iter %d circl DeriveKeyPairPacked mismatch", idx)
	}
	if !bytes.Equal(exportPublic(t, pqcSK.PublicKey()), kb.cPKPacked[:]) {
		pqcSK.Destroy()
		t.Fatalf("iter %d public key mismatch", idx)
	}
	return kb
}

func verifyXWingCrossEncap(t *testing.T, kb xwingKeyBundle, idx uint64) (ct, ss []byte) {
	t.Helper()
	encSeed := deterministicBytes("xwing-enc", idx, xwing.EncapsulationSeedSize)

	// Direction 1: CIRCL EncapsulateTo -> PQC Decapsulate.
	var ctFromCircl [circlxwing.CiphertextSize]byte
	var ssFromCircl [circlxwing.SharedKeySize]byte
	kb.cPK.EncapsulateTo(ctFromCircl[:], ssFromCircl[:], encSeed)

	ssDecapPQC, err := kb.pqcSK.Decapsulate(ctFromCircl[:])
	mustOK(t, err, "pqc Decapsulate")
	if !bytes.Equal(ssDecapPQC, ssFromCircl[:]) {
		t.Fatalf("iter %d CIRCL->PQC shared secret mismatch", idx)
	}

	// Direction 2: PQC Encapsulate -> CIRCL DecapsulateTo.
	pqcPKFromCircl, err := xwing.ImportPublicKey(kb.cPKPacked[:])
	mustOK(t, err, "pqc ImportPublicKey from circl")
	ssFromPQC, ctFromPQC, err := pqcPKFromCircl.Encapsulate()
	mustOK(t, err, "pqc Encapsulate")

	var ssDecapCircl [circlxwing.SharedKeySize]byte
	kb.cSK.DecapsulateTo(ssDecapCircl[:], ctFromPQC)
	if !bytes.Equal(ssDecapCircl[:], ssFromPQC) {
		t.Fatalf("iter %d PQC->CIRCL shared secret mismatch", idx)
	}
	return ctFromCircl[:], ssFromCircl[:]
}

func assertXWingImplicitRejectParity(t *testing.T, kb xwingKeyBundle, badCT, validSS []byte) {
	t.Helper()
	ssPQC, err := kb.pqcSK.Decapsulate(badCT)
	mustOK(t, err, "pqc Decapsulate(corrupt)")
	var ssCircl [circlxwing.SharedKeySize]byte
	kb.cSK.DecapsulateTo(ssCircl[:], badCT)
	if !bytes.Equal(ssPQC, ssCircl[:]) {
		t.Fatalf("corrupted ciphertext shared secret mismatch\npqc:   %x\ncircl: %x", ssPQC, ssCircl[:])
	}
	if bytes.Equal(ssPQC, validSS) {
		t.Fatal("corrupted ciphertext unexpectedly matched valid shared secret")
	}
}

func verifyXWingCorruptedCiphertextParity(t *testing.T, kb xwingKeyBundle, validCT, validSS []byte) {
	t.Helper()
	// Corrupted ML-KEM-768 portion: both PQC and CIRCL perform ML-KEM implicit rejection
	// and combine with the same X25519 share, yielding bit-identical implicit-rejection secrets.
	for _, pos := range []int{0, mlkem.MLKEM768CiphertextSize / 2, mlkem.MLKEM768CiphertextSize - 1} {
		badCT := bytes.Clone(validCT)
		badCT[pos] ^= 0x80
		assertXWingImplicitRejectParity(t, kb, badCT, validSS)
	}

	// Corrupted non-low-order X25519 ciphertext portion: both yield identical divergent secrets.
	badXCT := bytes.Clone(validCT)
	badXCT[mlkem.MLKEM768CiphertextSize] ^= 0x01
	assertXWingImplicitRejectParity(t, kb, badXCT, validSS)

	// Low-order X25519 ciphertext point: PQC explicitly rejects per draft-11 mixed rejection.
	lowOrderCT := bytes.Clone(validCT)
	clear(lowOrderCT[mlkem.MLKEM768CiphertextSize:])
	if _, err := kb.pqcSK.Decapsulate(lowOrderCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("pqc Decapsulate(low-order X25519) err = %v, want ErrInvalidCiphertext", err)
	}

	// Truncated ciphertext rejected by both PQC and CIRCL Scheme().
	shortCT := validCT[:len(validCT)-1]
	if _, err := kb.pqcSK.Decapsulate(shortCT); !errors.Is(err, pqc.ErrInvalidCiphertext) {
		t.Fatalf("pqc Decapsulate(short) err = %v, want ErrInvalidCiphertext", err)
	}
	if _, err := circlxwing.Scheme().Decapsulate(kb.cSK, shortCT); !errors.Is(err, kem.ErrCiphertextSize) {
		t.Fatalf("circl Scheme.Decapsulate(short) err = %v, want ErrCiphertextSize", err)
	}
}

func TestXWingInterop(t *testing.T) {
	t.Parallel()
	for i := range uint64(16) {
		kb := deriveXWingBundle(t, i)
		ct, ss := verifyXWingCrossEncap(t, kb, i)
		if i == 0 {
			verifyXWingCorruptedCiphertextParity(t, kb, ct, ss)
		}
		kb.pqcSK.Destroy()
	}
}
