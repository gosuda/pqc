package circlinterop_test

import (
	"bytes"
	"crypto/rand"
	"strings"
	"testing"

	"github.com/cloudflare/circl/sign/mldsa/mldsa44"
	"github.com/cloudflare/circl/sign/mldsa/mldsa65"
	"github.com/cloudflare/circl/sign/mldsa/mldsa87"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

type zeroReader struct{}

func (zeroReader) Read(p []byte) (int, error) {
	clear(p)
	return len(p), nil
}

type circlMLDSAKey[T any] interface {
	*T
	Bytes() []byte
	UnmarshalBinary(data []byte) error
}

type mldsaInteropSuite struct {
	name        string
	params      mldsa.Parameters
	newFromSeed func(seed *[mldsa.SeedSize]byte) (pkBytes, skBytes []byte)
	signTo      func(skBytes, msg, ctx []byte, randomized bool) ([]byte, error)
	verify      func(pkBytes, msg, ctx, sig []byte) (bool, error)
}

type mldsaKeyBundle struct {
	suite          mldsaInteropSuite
	pqcSK          *mldsa.PrivateKey
	pqcPKFromCircl *mldsa.PublicKey
	pqcPKRaw       []byte
	circlSK        []byte
}

func makeMLDSASuite[PK, SK any, PPK circlMLDSAKey[PK], PSK circlMLDSAKey[SK]](
	params mldsa.Parameters,
	newFromSeed func(*[mldsa.SeedSize]byte) (PPK, PSK),
	signTo func(PSK, []byte, []byte, bool, []byte) error,
	verify func(PPK, []byte, []byte, []byte) bool,
) mldsaInteropSuite {
	sigSize := params.SignatureSize()
	return mldsaInteropSuite{
		name:   params.String(),
		params: params,
		newFromSeed: func(seed *[mldsa.SeedSize]byte) ([]byte, []byte) {
			pk, sk := newFromSeed(seed)
			return pk.Bytes(), sk.Bytes()
		},
		signTo: func(skBytes, msg, ctx []byte, randomized bool) ([]byte, error) {
			sk := PSK(new(SK))
			if err := sk.UnmarshalBinary(skBytes); err != nil {
				return nil, err
			}
			sig := make([]byte, sigSize)
			if err := signTo(sk, msg, ctx, randomized, sig); err != nil {
				return nil, err
			}
			return sig, nil
		},
		verify: func(pkBytes, msg, ctx, sig []byte) (bool, error) {
			pk := PPK(new(PK))
			if err := pk.UnmarshalBinary(pkBytes); err != nil {
				return false, err
			}
			return verify(pk, msg, ctx, sig), nil
		},
	}
}

func mldsaSuites() []mldsaInteropSuite {
	return []mldsaInteropSuite{
		makeMLDSASuite[mldsa44.PublicKey, mldsa44.PrivateKey](mldsa.MLDSA44(), mldsa44.NewKeyFromSeed, mldsa44.SignTo, mldsa44.Verify),
		makeMLDSASuite[mldsa65.PublicKey, mldsa65.PrivateKey](mldsa.MLDSA65(), mldsa65.NewKeyFromSeed, mldsa65.SignTo, mldsa65.Verify),
		makeMLDSASuite[mldsa87.PublicKey, mldsa87.PrivateKey](mldsa.MLDSA87(), mldsa87.NewKeyFromSeed, mldsa87.SignTo, mldsa87.Verify),
	}
}

func mldsaSignOpts(ctxStr string) *pqc.SignOptions {
	if ctxStr == "" {
		return nil
	}
	return &pqc.SignOptions{Context: ctxStr}
}

func deriveMLDSABundle(t *testing.T, suite mldsaInteropSuite, idx uint64) mldsaKeyBundle {
	t.Helper()
	var seed [mldsa.SeedSize]byte
	copy(seed[:], deterministicBytes("mldsa-seed-"+suite.name, idx, mldsa.SeedSize))

	pqcSK, err := mldsa.NewPrivateKey(suite.params, seed[:])
	mustOK(t, err, "pqc NewPrivateKey")

	circlPK, circlSK := suite.newFromSeed(&seed)
	pqcPKRaw := pqcSK.PublicKey().Bytes()
	if !bytes.Equal(pqcPKRaw, circlPK) {
		pqcSK.Destroy()
		t.Fatalf("iter %d public key mismatch", idx)
	}
	pqcExpanded, err := pqcSK.ExpandedBytes()
	mustOK(t, err, "pqc ExpandedBytes")
	if !bytes.Equal(pqcExpanded, circlSK) {
		pqcSK.Destroy()
		t.Fatalf("iter %d expanded private key mismatch", idx)
	}

	pqcPKFromCircl, err := mldsa.NewPublicKey(suite.params, circlPK)
	mustOK(t, err, "pqc NewPublicKey from circl")

	return mldsaKeyBundle{
		suite:          suite,
		pqcSK:          pqcSK,
		pqcPKFromCircl: pqcPKFromCircl,
		pqcPKRaw:       pqcPKRaw,
		circlSK:        circlSK,
	}
}

func verifyMLDSAContextCase(t *testing.T, kb mldsaKeyBundle, msg []byte, ctxStr string) {
	t.Helper()
	opts := mldsaSignOpts(ctxStr)
	ctxBytes := []byte(ctxStr)

	// Deterministic signature byte-for-byte identity.
	sigPQCDeter, err := kb.pqcSK.SignDeterministic(msg, opts)
	mustOK(t, err, "pqc SignDeterministic")
	sigPQCZeroRand, err := kb.pqcSK.Sign(zeroReader{}, msg, opts)
	mustOK(t, err, "pqc Sign(zeroReader)")
	sigCirclDeter, err := kb.suite.signTo(kb.circlSK, msg, ctxBytes, false)
	mustOK(t, err, "circl SignTo(deterministic)")

	if !bytes.Equal(sigPQCDeter, sigCirclDeter) || !bytes.Equal(sigPQCZeroRand, sigCirclDeter) {
		t.Fatalf("deterministic signature mismatch (ctx len=%d, msg len=%d)", len(ctxStr), len(msg))
	}

	// Randomized signing and bidirectional cross-verification.
	sigPQCRand, err := kb.pqcSK.Sign(rand.Reader, msg, opts)
	mustOK(t, err, "pqc Sign(rand)")
	sigCirclRand, err := kb.suite.signTo(kb.circlSK, msg, ctxBytes, true)
	mustOK(t, err, "circl SignTo(randomized)")

	kb.verifyBidirectional(t, msg, ctxStr, [][]byte{sigPQCDeter, sigPQCRand, sigCirclDeter, sigCirclRand})
	kb.verifyTamperRejection(t, msg, ctxStr, sigPQCDeter)
}

func (kb mldsaKeyBundle) verifyBidirectional(t *testing.T, msg []byte, ctxStr string, sigs [][]byte) {
	t.Helper()
	opts := mldsaSignOpts(ctxStr)
	ctxBytes := []byte(ctxStr)
	for _, sig := range sigs {
		mustOK(t, mldsa.Verify(kb.pqcPKFromCircl, msg, sig, opts), "pqc Verify valid sig")
		ok, err := kb.suite.verify(kb.pqcPKRaw, msg, ctxBytes, sig)
		if err != nil || !ok {
			t.Fatalf("circl Verify rejected valid sig: ok=%v err=%v", ok, err)
		}
	}
}

func (kb mldsaKeyBundle) assertRejects(t *testing.T, msg []byte, ctxStr string, sig []byte) {
	t.Helper()
	if err := mldsa.Verify(kb.pqcPKFromCircl, msg, sig, mldsaSignOpts(ctxStr)); err == nil {
		t.Fatal("pqc Verify accepted tampered input")
	}
	if ok, err := kb.suite.verify(kb.pqcPKRaw, msg, []byte(ctxStr), sig); err != nil || ok {
		t.Fatalf("circl Verify accepted tampered input: ok=%v err=%v", ok, err)
	}
}

func (kb mldsaKeyBundle) verifyTamperRejection(t *testing.T, msg []byte, ctxStr string, validSig []byte) {
	t.Helper()
	kb.assertRejects(t, append(bytes.Clone(msg), 0x01), ctxStr, validSig)

	wrongCtx := ctxStr + "x"
	if len(wrongCtx) > pqc.MaxContextLength {
		wrongCtx = ctxStr[:len(ctxStr)-1]
	}
	kb.assertRejects(t, msg, wrongCtx, validSig)

	for _, pos := range []int{0, len(validSig) / 2, len(validSig) - 1} {
		badSig := bytes.Clone(validSig)
		badSig[pos] ^= 0x01
		kb.assertRejects(t, msg, ctxStr, badSig)
	}
}

func TestMLDSAInterop(t *testing.T) {
	t.Parallel()
	maxCtx := strings.Repeat("C", pqc.MaxContextLength)
	contexts := []string{"", "circl-mldsa-interop", "\x00\x01\xff", maxCtx}
	messages := [][]byte{
		{},
		[]byte("FIPS 204 ML-DSA bit-level interoperability"),
		deterministicBytes("mldsa-msg", 42, 512),
	}

	for _, suite := range mldsaSuites() {
		t.Run(suite.name, func(t *testing.T) {
			t.Parallel()
			for i := range uint64(8) {
				kb := deriveMLDSABundle(t, suite, i)
				if i < 2 {
					for _, ctx := range contexts {
						verifyMLDSAContextCase(t, kb, messages[int(i)%len(messages)], ctx)
					}
					verifyMLDSAContextCase(t, kb, messages[2], "long-msg-ctx")
				}
				kb.pqcSK.Destroy()
			}
		})
	}
}
