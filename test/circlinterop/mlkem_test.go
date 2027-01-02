package circlinterop_test

import (
	"bytes"
	"testing"

	"github.com/cloudflare/circl/kem/mlkem/mlkem1024"
	"github.com/cloudflare/circl/kem/mlkem/mlkem512"
	"github.com/cloudflare/circl/kem/mlkem/mlkem768"

	"gosuda.org/pqc/kem/mlkem"
)

type circlMLKEMPub[T any] interface {
	*T
	Pack(buf []byte)
	Unpack(buf []byte) error
	EncapsulateTo(ct, ss, seed []byte)
}

type circlMLKEMPriv[T any] interface {
	*T
	Pack(buf []byte)
	Unpack(buf []byte) error
	DecapsulateTo(ss, ct []byte)
}

type mlkemInteropSuite struct {
	name        string
	params      mlkem.Parameters
	newFromSeed func(seed []byte) (pkBytes, skBytes []byte)
	encapsTo    func(pkBytes, encSeed []byte) (ct, ss []byte, err error)
	decapsTo    func(skBytes, ct []byte) ([]byte, error)
	unpackPK    func(pkBytes []byte) error
}

type mlkemKeyBundle struct {
	suite   mlkemInteropSuite
	pqcSK   *mlkem.PrivateKey
	circlPK []byte
	circlSK []byte
}

func makeMLKEMSuite[PK, SK any, PPK circlMLKEMPub[PK], PSK circlMLKEMPriv[SK]](
	params mlkem.Parameters,
	newFromSeed func([]byte) (PPK, PSK),
) mlkemInteropSuite {
	pkSize := params.PublicKeySize()
	skSize := params.ExpandedPrivateKeySize()
	ctSize := params.CiphertextSize()
	ssSize := params.SharedKeySize()
	return mlkemInteropSuite{
		name:   params.String(),
		params: params,
		newFromSeed: func(seed []byte) ([]byte, []byte) {
			pk, sk := newFromSeed(seed)
			pkBuf := make([]byte, pkSize)
			skBuf := make([]byte, skSize)
			pk.Pack(pkBuf)
			sk.Pack(skBuf)
			return pkBuf, skBuf
		},
		encapsTo: func(pkBytes, encSeed []byte) ([]byte, []byte, error) {
			pk := PPK(new(PK))
			if err := pk.Unpack(pkBytes); err != nil {
				return nil, nil, err
			}
			ct := make([]byte, ctSize)
			ss := make([]byte, ssSize)
			pk.EncapsulateTo(ct, ss, encSeed)
			return ct, ss, nil
		},
		decapsTo: func(skBytes, ct []byte) ([]byte, error) {
			sk := PSK(new(SK))
			if err := sk.Unpack(skBytes); err != nil {
				return nil, err
			}
			ss := make([]byte, ssSize)
			sk.DecapsulateTo(ss, ct)
			return ss, nil
		},
		unpackPK: func(pkBytes []byte) error {
			pk := PPK(new(PK))
			return pk.Unpack(pkBytes)
		},
	}
}

func mlkemSuites() []mlkemInteropSuite {
	return []mlkemInteropSuite{
		makeMLKEMSuite[mlkem512.PublicKey, mlkem512.PrivateKey](mlkem.MLKEM512(), mlkem512.NewKeyFromSeed),
		makeMLKEMSuite[mlkem768.PublicKey, mlkem768.PrivateKey](mlkem.MLKEM768(), mlkem768.NewKeyFromSeed),
		makeMLKEMSuite[mlkem1024.PublicKey, mlkem1024.PrivateKey](mlkem.MLKEM1024(), mlkem1024.NewKeyFromSeed),
	}
}

func deriveMLKEMBundle(t *testing.T, suite mlkemInteropSuite, idx uint64) mlkemKeyBundle {
	t.Helper()
	seed := deterministicBytes("mlkem-seed-"+suite.name, idx, mlkem.SeedSize)

	pqcSK, err := suite.params.ImportSeed(seed)
	mustOK(t, err, "pqc ImportSeed")

	circlPK, circlSK := suite.newFromSeed(seed)
	if !bytes.Equal(exportPublic(t, pqcSK.PublicKey()), circlPK) {
		pqcSK.Destroy()
		t.Fatalf("iter %d public key mismatch", idx)
	}
	pqcExpanded, err := pqcSK.ExportExpanded()
	mustOK(t, err, "pqc ExpandedBytes")
	if !bytes.Equal(pqcExpanded, circlSK) {
		pqcSK.Destroy()
		t.Fatalf("iter %d expanded decapsulation key mismatch", idx)
	}

	return mlkemKeyBundle{suite: suite, pqcSK: pqcSK, circlPK: circlPK, circlSK: circlSK}
}

func verifyMLKEMCrossEncap(t *testing.T, kb mlkemKeyBundle, idx uint64) (ctFromCircl, ssFromCircl []byte) {
	t.Helper()
	encSeed := deterministicBytes("mlkem-enc-"+kb.suite.name, idx, mlkem.EncapsulationSeedSize)

	// Direction 1: CIRCL EncapsulateTo -> PQC Decapsulate (seed-backed and expanded-key-backed).
	var err error
	ctFromCircl, ssFromCircl, err = kb.suite.encapsTo(exportPublic(t, kb.pqcSK.PublicKey()), encSeed)
	mustOK(t, err, "circl EncapsulateTo")

	ssDecapPQC, err := kb.pqcSK.Decapsulate(ctFromCircl)
	mustOK(t, err, "pqc Decapsulate")
	if !bytes.Equal(ssDecapPQC, ssFromCircl) {
		t.Fatalf("iter %d CIRCL->PQC shared secret mismatch", idx)
	}

	pqcExpandedSK, err := kb.suite.params.ImportExpandedKey(kb.circlSK)
	mustOK(t, err, "pqc ImportSeedFromExpanded")
	defer pqcExpandedSK.Destroy()
	ssDecapExpanded, err := pqcExpandedSK.Decapsulate(ctFromCircl)
	mustOK(t, err, "pqc expanded Decapsulate")
	if !bytes.Equal(ssDecapExpanded, ssFromCircl) {
		t.Fatalf("iter %d CIRCL->PQC(expanded) shared secret mismatch", idx)
	}

	// Direction 2: PQC Encapsulate -> CIRCL DecapsulateTo.
	pqcPKFromCircl, err := kb.suite.params.ImportPublicKey(kb.circlPK)
	mustOK(t, err, "pqc ImportPublicKey")
	ssFromPQC, ctFromPQC, err := pqcPKFromCircl.Encapsulate()
	mustOK(t, err, "pqc Encapsulate")
	ssDecapCircl, err := kb.suite.decapsTo(kb.circlSK, ctFromPQC)
	mustOK(t, err, "circl DecapsulateTo")
	if !bytes.Equal(ssDecapCircl, ssFromPQC) {
		t.Fatalf("iter %d PQC->CIRCL shared secret mismatch", idx)
	}
	return ctFromCircl, ssFromCircl
}

func assertMLKEMImplicitRejectMatch(t *testing.T, kb mlkemKeyBundle, badCT, validSS []byte) {
	t.Helper()
	ssPQC, err := kb.pqcSK.Decapsulate(badCT)
	mustOK(t, err, "pqc implicit rejection")
	ssCircl, err := kb.suite.decapsTo(kb.circlSK, badCT)
	mustOK(t, err, "circl implicit rejection")

	if !bytes.Equal(ssPQC, ssCircl) {
		t.Fatalf("implicit rejection shared secret mismatch\npqc:   %x\ncircl: %x", ssPQC, ssCircl)
	}
	if bytes.Equal(ssPQC, validSS) {
		t.Fatal("corrupted ciphertext unexpectedly produced valid shared secret")
	}
}

func verifyMLKEMImplicitRejection(t *testing.T, kb mlkemKeyBundle, validCT, validSS []byte) {
	t.Helper()
	for _, pos := range []int{0, len(validCT) / 2, len(validCT) - 1} {
		badCT := bytes.Clone(validCT)
		badCT[pos] ^= 0x80
		assertMLKEMImplicitRejectMatch(t, kb, badCT, validSS)
	}
	assertMLKEMImplicitRejectMatch(t, kb, make([]byte, len(validCT)), validSS)
	assertMLKEMImplicitRejectMatch(t, kb, bytes.Repeat([]byte{0xFF}, len(validCT)), validSS)
}

func TestMLKEMInterop(t *testing.T) {
	t.Parallel()
	for _, suite := range mlkemSuites() {
		t.Run(suite.name, func(t *testing.T) {
			t.Parallel()
			for i := range uint64(16) {
				kb := deriveMLKEMBundle(t, suite, i)
				ct, ss := verifyMLKEMCrossEncap(t, kb, i)
				if i == 0 {
					verifyMLKEMImplicitRejection(t, kb, ct, ss)
				}
				kb.pqcSK.Destroy()
			}

			// Verify FIPS 203 Section 7.2 non-canonical public key modulus rejection parity.
			seed := deterministicBytes("mlkem-modcheck-"+suite.name, 0, mlkem.SeedSize)
			badPK, _ := suite.newFromSeed(seed)
			badPK[0] = 0xFF
			badPK[1] |= 0x0F // first 12-bit coefficient = 4095 >= 3329
			if _, err := suite.params.ImportPublicKey(badPK); err == nil {
				t.Fatal("pqc accepted non-canonical ML-KEM public key")
			}
			if err := suite.unpackPK(badPK); err == nil {
				t.Fatal("circl accepted non-canonical ML-KEM public key")
			}
		})
	}
}

func exportPublic(t testing.TB, pk interface{ ExportRaw() ([]byte, error) }) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return raw
}
