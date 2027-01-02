package circlinterop_test

import (
	"bytes"
	"crypto/rand"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"math/bits"
	"testing"

	circed448 "github.com/cloudflare/circl/sign/ed448"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/x509key"
)

type ed448DualKey struct {
	sk  *ed448.PrivateKey
	pk  *ed448.PublicKey
	cSK circed448.PrivateKey
	cPK circed448.PublicKey
}

func newEd448DualKey(t *testing.T, seed []byte) ed448DualKey {
	t.Helper()
	sk, err := ed448.ImportSeed(seed)
	mustOK(t, err, "pqc ImportSeed")
	cSK := circed448.NewKeyFromSeed(seed)
	cPK, ok := cSK.Public().(circed448.PublicKey)
	if !ok {
		sk.Destroy()
		t.Fatal("unexpected circl public key type")
	}
	return ed448DualKey{sk: sk, pk: sk.PublicKey(), cSK: cSK, cPK: cPK}
}

func mustHexEd448(t *testing.T, s string, wantLen int) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil || len(b) != wantLen {
		t.Fatalf("invalid %d-byte hex: err=%v len=%d", wantLen, err, len(b))
	}
	return b
}

func mustEd448Raw(t *testing.T, pk *ed448.PublicKey) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	mustOK(t, err, "Ed448 ExportRaw")
	return raw
}

func verifyEd448Mode(pk *ed448.PublicKey, tc ed448SigCase) error {
	if tc.isPreHash {
		return pk.VerifyPreHash(tc.msg, tc.sig, []byte(tc.ctx))
	}
	return pk.VerifyContext(tc.msg, tc.sig, tc.ctx)
}

func assertEd448KeyGenParity(t *testing.T, label string, seed []byte) {
	t.Helper()
	dk := newEd448DualKey(t, seed)
	defer dk.sk.Destroy()

	if !bytes.Equal(mustEd448Raw(t, dk.pk), dk.cPK) {
		t.Fatalf("%s: public key mismatch\npqc:   %x\ncircl: %x", label, mustEd448Raw(t, dk.pk), dk.cPK)
	}

	derPK, err := x509key.Ed448().MarshalSPKI(dk.pk)
	mustOK(t, err, label+" x509key MarshalPKIXPublicKey")
	edPK, err := x509key.Ed448().ParseSPKI(derPK)
	mustOK(t, err, label+" x509key ParsePKIXPublicKey")
	if !bytes.Equal(mustEd448Raw(t, edPK), dk.cPK) {
		t.Fatalf("%s: x509key SPKI round-trip mismatch", label)
	}

	derSK, err := x509key.Ed448().MarshalPKCS8(dk.sk)
	mustOK(t, err, label+" x509key MarshalPKCS8PrivateKey")
	edSK, err := x509key.Ed448().ParsePKCS8(derSK)
	mustOK(t, err, label+" x509key ParsePKCS8PrivateKey")
	defer edSK.Destroy()
	gotSeed, err := edSK.ExportSeed()
	mustOK(t, err, label+" parsed Ed448 Seed")
	if !bytes.Equal(gotSeed, dk.cSK.Seed()) || !edSK.Equal(dk.sk) {
		t.Fatalf("%s: x509key PKCS#8 private key round-trip mismatch with circl seed", label)
	}
}

func TestEd448KeyGenParity(t *testing.T) {
	t.Parallel()

	for i := range uint64(32) {
		seed := deterministicBytes("ed448-keygen", i, ed448.SeedSize)
		assertEd448KeyGenParity(t, "seed", seed)
	}

	edgeSeeds := [][]byte{
		bytes.Repeat([]byte{0x00}, ed448.SeedSize),
		bytes.Repeat([]byte{0xFF}, ed448.SeedSize),
		bytes.Repeat([]byte{0x55}, ed448.SeedSize),
		bytes.Repeat([]byte{0xAA}, ed448.SeedSize),
	}
	for _, seed := range edgeSeeds {
		assertEd448KeyGenParity(t, "edge", seed)
	}
}

func assertEd448NegativeChecks(t *testing.T, dk ed448DualKey, msg, sig []byte) {
	t.Helper()
	badSig := append([]byte(nil), sig...)
	badSig[len(badSig)-1] ^= 0x01
	if dk.pk.Verify(msg, badSig) == nil || circed448.Verify(dk.cPK, msg, badSig, "") {
		t.Fatal("tampered Ed448 signature accepted")
	}
}

func assertEd448PureTamper(t *testing.T, dk ed448DualKey, msg []byte, ctx string) {
	t.Helper()
	pqcSig, err := dk.sk.SignWithOptions(msg, ed448.Options{Context: ctx})
	mustOK(t, err, "pqc SignWithContext")
	cSig := circed448.Sign(dk.cSK, msg, ctx)
	if !bytes.Equal(pqcSig, cSig) {
		t.Fatalf("Ed448 signature mismatch (ctxLen=%d msgLen=%d)", len(ctx), len(msg))
	}

	opts := &ed448.SignerOptions{Context: ctx}
	signerSig, err := dk.sk.AsSigner().Sign(rand.Reader, msg, opts)
	mustOK(t, err, "pqc crypto.Signer Sign")
	if !bytes.Equal(signerSig, cSig) {
		t.Fatal("Ed448 crypto.Signer signature mismatch with circl")
	}
	msgSignerSig, err := dk.sk.AsSigner().SignMessage(rand.Reader, msg, opts)
	mustOK(t, err, "pqc crypto.MessageSigner SignMessage")
	if !bytes.Equal(msgSignerSig, cSig) {
		t.Fatal("Ed448 crypto.MessageSigner signature mismatch with circl")
	}
	if !circed448.Verify(dk.cPK, msg, pqcSig, ctx) {
		t.Fatal("circl Verify rejected pqc Ed448 signature")
	}
	if err := dk.pk.VerifyContext(msg, cSig, ctx); err != nil {
		t.Fatalf("pqc VerifyContext rejected circl Ed448 signature: %v", err)
	}
	if ctx == "" {
		if dk.pk.Verify(msg, cSig) != nil {
			t.Fatal("pqc Verify rejected circl Ed448 signature with empty context")
		}
		assertEd448NegativeChecks(t, dk, msg, pqcSig)
	}
	assertEd448CrossModeRejected(t, dk, ed448SigCase{msg: msg, sig: pqcSig, ctx: ctx})
}

func assertEd448PreHashParity(t *testing.T, dk ed448DualKey, msg []byte, ctx string) {
	t.Helper()
	pqcSig, err := dk.sk.SignPreHash(msg, []byte(ctx))
	mustOK(t, err, "pqc SignPreHash")
	cSig := circed448.SignPh(dk.cSK, msg, ctx)
	if !bytes.Equal(pqcSig, cSig) {
		t.Fatalf("Ed448ph signature mismatch (ctxLen=%d msgLen=%d)", len(ctx), len(msg))
	}

	opts := &ed448.SignerOptions{PreHash: true, Context: ctx}
	signerSig, err := dk.sk.AsSigner().Sign(rand.Reader, sha3.SumSHAKE256(msg, 64), opts)
	mustOK(t, err, "pqc crypto.Signer Sign(PreHash)")
	if !bytes.Equal(signerSig, cSig) {
		t.Fatal("Ed448ph crypto.Signer signature mismatch with circl")
	}
	msgSignerSig, err := dk.sk.AsSigner().SignMessage(rand.Reader, msg, opts)
	mustOK(t, err, "pqc crypto.MessageSigner SignMessage(PreHash)")
	if !bytes.Equal(msgSignerSig, cSig) {
		t.Fatal("Ed448ph crypto.MessageSigner signature mismatch with circl")
	}
	if !circed448.VerifyPh(dk.cPK, msg, pqcSig, ctx) {
		t.Fatal("circl VerifyPh rejected pqc Ed448ph signature")
	}
	if err := dk.pk.VerifyPreHash(msg, cSig, []byte(ctx)); err != nil {
		t.Fatalf("pqc VerifyPreHash rejected circl Ed448ph signature: %v", err)
	}
	assertEd448CrossModeRejected(t, dk, ed448SigCase{msg: msg, sig: pqcSig, ctx: ctx, isPreHash: true})
}

type ed448SigCase struct {
	msg       []byte
	sig       []byte
	ctx       string
	isPreHash bool
}

func assertEd448CrossModeRejected(t *testing.T, dk ed448DualKey, tc ed448SigCase) {
	t.Helper()
	otherMode := tc
	otherMode.isPreHash = !tc.isPreHash
	if verifyEd448Mode(dk.pk, otherMode) == nil {
		t.Fatal("pqc accepted cross-mode Ed448 signature")
	}
	if tc.isPreHash {
		if circed448.Verify(dk.cPK, tc.msg, tc.sig, tc.ctx) {
			t.Fatal("circl Verify accepted Ed448ph signature")
		}
	} else if circed448.VerifyPh(dk.cPK, tc.msg, tc.sig, tc.ctx) {
		t.Fatal("circl VerifyPh accepted pure Ed448 signature")
	}

	wrongCtx := tc.ctx + "x"
	if len(wrongCtx) > ed448.ContextMaxSize {
		wrongCtx = tc.ctx[:len(tc.ctx)-1]
	}
	otherContext := tc
	otherContext.ctx = wrongCtx
	if verifyEd448Mode(dk.pk, otherContext) == nil {
		t.Fatal("pqc accepted wrong-context Ed448 signature")
	}
	tampered := tc
	tampered.sig = append([]byte(nil), tc.sig...)
	tampered.sig[0] ^= 0x80
	if verifyEd448Mode(dk.pk, tampered) == nil {
		t.Fatal("pqc accepted tampered Ed448 signature")
	}
}

func TestEd448SignAndVerifyParity(t *testing.T) {
	t.Parallel()

	contexts := []string{
		"",
		"foo",
		string([]byte{0x00, 0x01, 0xFE, 0xFF}),
		string(bytes.Repeat([]byte{'k'}, ed448.ContextMaxSize)),
	}
	messages := [][]byte{
		{},
		{0x03},
		[]byte("rfc8032-ed448-interop-vector"),
		deterministicBytes("ed448-msg-512", 1, 512),
	}

	for i := range uint64(8) {
		seed := deterministicBytes("ed448-sign", i, ed448.SeedSize)
		dk := newEd448DualKey(t, seed)
		for _, ctx := range contexts {
			for _, msg := range messages {
				assertEd448PureTamper(t, dk, msg, ctx)
				assertEd448PreHashParity(t, dk, msg, ctx)
			}
		}
		dk.sk.Destroy()
	}
}

func assertRFC8032Ed448PhVector(t *testing.T, dk ed448DualKey, ctx string, wantHex string) {
	t.Helper()
	want := mustHexEd448(t, wantHex, ed448.SignatureSize)
	gotPQC, err := dk.sk.SignPreHash([]byte("abc"), []byte(ctx))
	mustOK(t, err, "ph SignPreHash")
	gotCircl := circed448.SignPh(dk.cSK, []byte("abc"), ctx)
	if !bytes.Equal(gotPQC, want) || !bytes.Equal(gotCircl, want) {
		t.Fatalf("RFC 8032 Section 7.5 Ed448ph vector mismatch (ctx=%q)", ctx)
	}
}

func TestEd448RFC8032VectorsParity(t *testing.T) {
	t.Parallel()

	// RFC 8032 Section 7.4: pure Ed448 empty message, empty context.
	seedPure := mustHexEd448(t,
		"6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
		ed448.SeedSize)
	wantPKPure := mustHexEd448(t,
		"5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
		ed448.PublicKeySize)
	wantSigPure := mustHexEd448(t,
		"533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600",
		ed448.SignatureSize)

	dkPure := newEd448DualKey(t, seedPure)
	defer dkPure.sk.Destroy()

	gotSigPure, err := dkPure.sk.Sign(nil)
	mustOK(t, err, "pure SignWithContext")
	cSigPure := circed448.Sign(dkPure.cSK, nil, "")
	if !bytes.Equal(mustEd448Raw(t, dkPure.pk), wantPKPure) ||
		!bytes.Equal(gotSigPure, wantSigPure) ||
		!bytes.Equal(cSigPure, wantSigPure) {
		t.Fatal("RFC 8032 Section 7.4 pure Ed448 vector mismatch")
	}

	// RFC 8032 Section 7.5: Ed448ph message "abc", empty context and context "foo".
	seedPh := mustHexEd448(t,
		"833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42ef7822e0d5104127dc05d6dbefde69e3ab2cec7c867c6e2c49",
		ed448.SeedSize)
	dkPh := newEd448DualKey(t, seedPh)
	defer dkPh.sk.Destroy()
	assertRFC8032Ed448PhVector(t, dkPh, "",
		"822f6901f7480f3d5f562c592994d9693602875614483256505600bbc281ae381f54d6bce2ea911574932f52a4e6cadd78769375ec3ffd1b801a0d9b3f4030cd433964b6457ea39476511214f97469b57dd32dbc560a9a94d00bff07620464a3ad203df7dc7ce360c3cd3696d9d9fab90f00")
	assertRFC8032Ed448PhVector(t, dkPh, "foo",
		"c32299d46ec8ff02b54540982814dce9a05812f81962b649d528095916a2aa481065b1580423ef927ecf0af5888f90da0f6a9a85ad5dc3f280d91224ba9911a3653d00e484e2ce232521481c8658df304bb7745a73514cdb9bf3e15784ab71284f8d0704a608c54a6b62d97beb511d132100")
}

func TestEd448SmallOrderRejectionHardening(t *testing.T) {
	t.Parallel()

	seed := deterministicBytes("ed448-neg-check", 0, ed448.SeedSize)
	dk := newEd448DualKey(t, seed)
	defer dk.sk.Destroy()
	msg := []byte("ed448-negative-verification-parity")
	validSig, err := dk.sk.Sign(msg)
	mustOK(t, err, "SignWithContext")

	assertEd448SmallOrderRAndPKRejected(t, dk, msg, validSig)
	assertEd448NonCanonicalSRejected(t, dk, msg, validSig)
	assertEd448ZeroXSignBitOneRejected(t, dk, msg, validSig)
}

func assertEd448SmallOrderRAndPKRejected(t *testing.T, dk ed448DualKey, msg, validSig []byte) {
	t.Helper()
	// All four 4-torsion points on Edwards448: (0, 1), (0, p-1), (1, 0), (p-1, 0).
	smallOrderHexes := []string{
		"010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
		"fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff00",
		"000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
		"000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080",
	}
	for _, hx := range smallOrderHexes {
		raw := mustHexEd448(t, hx, ed448.PublicKeySize)
		if _, err := ed448.ImportPublicKey(raw); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("ed448.ImportPublicKey accepted small-order point %s: err=%v", hx, err)
		}
		badSigR := append([]byte(nil), validSig...)
		copy(badSigR[:57], raw)
		if dk.pk.Verify(msg, badSigR) == nil {
			t.Fatalf("pqc Verify accepted small-order R %s", hx)
		}
		var zeroS [ed448.SignatureSize]byte
		copy(zeroS[:57], raw)
		if dk.pk.Verify(msg, zeroS[:]) == nil {
			t.Fatalf("pqc Verify accepted small-order R %s with S=0", hx)
		}
	}
}

func assertEd448NonCanonicalSRejected(t *testing.T, dk ed448DualKey, msg, validSig []byte) {
	t.Helper()
	orderL := [7]uint64{
		0x2378c292ab5844f3, 0x216cc2728dc58f55, 0xc44edb49aed63690,
		0xffffffff7cca23e9, 0xffffffffffffffff, 0xffffffffffffffff, 0x3fffffffffffffff,
	}
	var sEqL, sPlusL [57]byte
	var carry uint64
	for i := range 7 {
		binary.LittleEndian.PutUint64(sEqL[i*8:(i+1)*8], orderL[i])
		sLimb := binary.LittleEndian.Uint64(validSig[57+i*8 : 57+(i+1)*8])
		sum, c := bits.Add64(sLimb, orderL[i], carry)
		binary.LittleEndian.PutUint64(sPlusL[i*8:(i+1)*8], sum)
		carry = c
	}
	sPlusL[56] = byte(carry)

	sTopByte := append([]byte(nil), validSig[57:]...)
	sTopByte[56] = 0x01

	for name, badS := range map[string][]byte{
		"S_eq_L":       sEqL[:],
		"S_valid_addL": sPlusL[:],
		"S_top_byte":   sTopByte,
	} {
		badSig := append([]byte(nil), validSig...)
		copy(badSig[57:], badS)
		if dk.pk.Verify(msg, badSig) == nil {
			t.Fatalf("pqc Verify accepted non-canonical %s", name)
		}
		if circed448.Verify(dk.cPK, msg, badSig, "") {
			t.Fatalf("circl Verify accepted non-canonical %s", name)
		}
	}
}

func assertEd448ZeroXSignBitOneRejected(t *testing.T, dk ed448DualKey, msg, validSig []byte) {
	t.Helper()
	// RFC 8032 Section 5.2.3: x == 0 with sign bit 1 is non-canonical for both (0, 1) and (0, p-1).
	badZeroXHexes := []string{
		"010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080",
		"fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff80",
	}
	for _, hx := range badZeroXHexes {
		raw := mustHexEd448(t, hx, ed448.PublicKeySize)
		if _, err := ed448.ImportPublicKey(raw); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("pqc ImportPublicKey accepted x=0 sign=1 point %s: err=%v", hx, err)
		}
		if circed448.Verify(circed448.PublicKey(raw), msg, validSig, "") {
			t.Fatalf("circl Verify accepted x=0 sign=1 public key %s", hx)
		}
		badSig := append([]byte(nil), validSig...)
		copy(badSig[:57], raw)
		if dk.pk.Verify(msg, badSig) == nil || circed448.Verify(dk.cPK, msg, badSig, "") {
			t.Fatalf("Verify accepted x=0 sign=1 R %s", hx)
		}
	}
}
