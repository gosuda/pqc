package ed448_test

import (
	"bytes"
	"crypto"
	"crypto/rand"
	"crypto/sha3"
	"encoding/hex"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
)

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("hex decode: %v", err)
	}
	return b
}

type rfc8032Vec struct {
	name    string
	preHash bool
	seed    string
	pub     string
	ctx     string
	msg     string
	sig     string
}

func checkRFC8032Keys(t *testing.T, seed, wantPub []byte) (*ed448.PrivateKey, *ed448.PublicKey) {
	t.Helper()
	sk, err := ed448.ImportSeed(seed)
	if err != nil {
		t.Fatalf("ImportSeed: %v", err)
	}
	gotPub, err := sk.PublicKey().ExportRaw()
	if err != nil || !bytes.Equal(gotPub, wantPub) {
		sk.Destroy()
		t.Fatalf("pub mismatch:\ngot:  %x\nwant: %x", gotPub, wantPub)
	}
	gotSeed, err := sk.ExportSeed()
	if err != nil || !bytes.Equal(gotSeed, seed) {
		sk.Destroy()
		t.Fatalf("Seed mismatch: err=%v", err)
	}
	pk, err := ed448.ImportPublicKey(wantPub)
	if err != nil {
		sk.Destroy()
		t.Fatalf("ImportPublicKey: %v", err)
	}
	if !pk.Equal(sk.PublicKey()) {
		sk.Destroy()
		t.Fatal("parsed PublicKey not Equal to derived PublicKey")
	}
	return sk, pk
}

type vecCheckInput struct {
	pk      *ed448.PublicKey
	msg     []byte
	wantSig []byte
	preHash bool
	ctxStr  string
}

func verifyMode(pk *ed448.PublicKey, msg, sig []byte, opts *ed448.SignerOptions) error {
	if opts.PreHash {
		return pk.VerifyPreHash(msg, sig, []byte(opts.Context))
	}
	return pk.VerifyContext(msg, sig, opts.Context)
}

func checkRFC8032Rejections(t *testing.T, in vecCheckInput) {
	t.Helper()
	if err := verifyMode(in.pk, in.msg, in.wantSig, &ed448.SignerOptions{PreHash: !in.preHash, Context: in.ctxStr}); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("cross-mode verify err = %v, want ErrInvalidSignature", err)
	}
	badCtxOpts := &ed448.SignerOptions{PreHash: in.preHash, Context: in.ctxStr + "x"}
	if err := verifyMode(in.pk, in.msg, in.wantSig, badCtxOpts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong-context verify err = %v, want ErrInvalidSignature", err)
	}
	badSig := append([]byte(nil), in.wantSig...)
	badSig[0] ^= 0x01
	opts := &ed448.SignerOptions{PreHash: in.preHash, Context: in.ctxStr}
	if err := verifyMode(in.pk, in.msg, badSig, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("1-bit flipped sig err = %v, want ErrInvalidSignature", err)
	}
}

func checkRFC8032DirectSign(t *testing.T, sk *ed448.PrivateKey, tc rfc8032Vec) []byte {
	t.Helper()
	msg := mustHex(t, tc.msg)
	ctx := mustHex(t, tc.ctx)
	if tc.preHash {
		sig, err := sk.SignPreHash(msg, ctx)
		if err != nil {
			t.Fatalf("SignPreHash: %v", err)
		}
		return sig
	}
	sig, err := sk.SignWithOptions(msg, ed448.Options{Context: string(ctx)})
	if err != nil {
		t.Fatalf("SignWithOptions: %v", err)
	}
	return sig
}

func checkRFC8032SignersMatch(t *testing.T, sk *ed448.PrivateKey, tc rfc8032Vec, opts *ed448.SignerOptions) {
	t.Helper()
	msg := mustHex(t, tc.msg)
	wantSig := mustHex(t, tc.sig)
	signer := sk.AsSigner()
	input := msg
	if opts.PreHash {
		digest := sha3.SumSHAKE256(msg, 64)
		input = digest
	}
	sigFromSigner, err := signer.Sign(rand.Reader, input, opts)
	if err != nil || !bytes.Equal(sigFromSigner, wantSig) {
		t.Fatalf("Sign mismatch: err=%v\ngot:  %x\nwant: %x", err, sigFromSigner, wantSig)
	}
	sigFromMsgSigner, err := signer.SignMessage(rand.Reader, msg, opts)
	if err != nil || !bytes.Equal(sigFromMsgSigner, wantSig) {
		t.Fatalf("SignMessage mismatch: err=%v\ngot:  %x\nwant: %x", err, sigFromMsgSigner, wantSig)
	}
}

func verifyRFC8032Vector(t *testing.T, tc rfc8032Vec) {
	t.Helper()
	msg := mustHex(t, tc.msg)
	ctx := mustHex(t, tc.ctx)
	wantSig := mustHex(t, tc.sig)
	sk, pk := checkRFC8032Keys(t, mustHex(t, tc.seed), mustHex(t, tc.pub))
	defer sk.Destroy()

	opts := &ed448.SignerOptions{PreHash: tc.preHash, Context: string(ctx)}
	checkRFC8032SignersMatch(t, sk, tc, opts)
	sigDirect := checkRFC8032DirectSign(t, sk, tc)
	if !bytes.Equal(sigDirect, wantSig) {
		t.Fatalf("direct sign mismatch")
	}
	if err := verifyMode(pk, msg, wantSig, opts); err != nil {
		t.Fatalf("VerifyContext failed: %v", err)
	}
	if !tc.preHash && len(ctx) == 0 && pk.Verify(msg, wantSig) != nil {
		t.Fatal("Verify failed on pure Ed448 vector")
	}
	checkRFC8032Rejections(t, vecCheckInput{pk: pk, msg: msg, wantSig: wantSig, preHash: tc.preHash, ctxStr: string(ctx)})
}

func TestOfficialRFC8032Ed448(t *testing.T) {
	// Official RFC 8032 Section 7.4 (Ed448) and Section 7.5 (Ed448ph) test vectors.
	vectors := []rfc8032Vec{
		{
			name: "ed448_empty",
			seed: "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
			pub:  "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
			ctx:  "",
			msg:  "",
			sig:  "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600",
		},
		{
			name: "ed448_one_byte_03",
			seed: "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
			pub:  "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
			ctx:  "",
			msg:  "03",
			sig:  "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00",
		},
		{
			name: "ed448_context_foo",
			seed: "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
			pub:  "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
			ctx:  "666f6f",
			msg:  "03",
			sig:  "d4f8f6131770dd46f40867d6fd5d5055de43541f8c5e35abbcd001b32a89f7d2151f7647f11d8ca2ae279fb842d607217fce6e042f6815ea000c85741de5c8da1144a6a1aba7f96de42505d7a7298524fda538fccbbb754f578c1cad10d54d0d5428407e85dcbc98a49155c13764e66c3c00",
		},
		{
			name:    "ed448ph_abc",
			preHash: true,
			seed:    "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42ef7822e0d5104127dc05d6dbefde69e3ab2cec7c867c6e2c49",
			pub:     "259b71c19f83ef77a7abd26524cbdb3161b590a48f7d17de3ee0ba9c52beb743c09428a131d6b1b57303d90d8132c276d5ed3d5d01c0f53880",
			ctx:     "",
			msg:     "616263",
			sig:     "822f6901f7480f3d5f562c592994d9693602875614483256505600bbc281ae381f54d6bce2ea911574932f52a4e6cadd78769375ec3ffd1b801a0d9b3f4030cd433964b6457ea39476511214f97469b57dd32dbc560a9a94d00bff07620464a3ad203df7dc7ce360c3cd3696d9d9fab90f00",
		},
		{
			name:    "ed448ph_abc_context_foo",
			preHash: true,
			seed:    "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42ef7822e0d5104127dc05d6dbefde69e3ab2cec7c867c6e2c49",
			pub:     "259b71c19f83ef77a7abd26524cbdb3161b590a48f7d17de3ee0ba9c52beb743c09428a131d6b1b57303d90d8132c276d5ed3d5d01c0f53880",
			ctx:     "666f6f",
			msg:     "616263",
			sig:     "c32299d46ec8ff02b54540982814dce9a05812f81962b649d528095916a2aa481065b1580423ef927ecf0af5888f90da0f6a9a85ad5dc3f280d91224ba9911a3653d00e484e2ce232521481c8658df304bb7745a73514cdb9bf3e15784ab71284f8d0704a608c54a6b62d97beb511d132100",
		},
	}
	for _, tc := range vectors {
		t.Run(tc.name, func(t *testing.T) {
			verifyRFC8032Vector(t, tc)
		})
	}
	checkRFC8032LongerMessages(t)
	t.Log("RFC 8032: 9 Ed448 and 2 Ed448ph cases")
}

func smallSubgroupPoints() [4][ed448.PublicKeySize]byte {
	var pts [4][ed448.PublicKeySize]byte
	// (0, 1)
	pts[0][0] = 0x01
	// (0, p - 1)
	for i := range 56 {
		pts[1][i] = 0xFF
	}
	pts[1][0] = 0xFE
	pts[1][28] = 0xFE
	// (+1, 0)
	pts[2][56] = 0x80
	// (-1, 0): all zeros in pts[3]
	return pts
}

func checkTorsionRejections(t *testing.T, pk *ed448.PublicKey, msg, sig []byte) {
	t.Helper()
	for i, pt := range smallSubgroupPoints() {
		if _, err := ed448.ImportPublicKey(pt[:]); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("ImportPublicKey accepted torsion point %d: err=%v", i, err)
		}
		badSig := append([]byte(nil), sig...)
		copy(badSig[:57], pt[:])
		if pk.Verify(msg, badSig) == nil {
			t.Fatalf("Verify accepted torsion point %d as R", i)
		}
		var zeroS [ed448.SignatureSize]byte
		copy(zeroS[:57], pt[:])
		if pk.Verify(msg, zeroS[:]) == nil {
			t.Fatalf("Verify accepted S=0 with torsion R %d", i)
		}
	}
}

func checkNonCanonicalPKRejections(t *testing.T, validPKBytes []byte) {
	t.Helper()
	var yEqP, x0Sign1, badHigh [ed448.PublicKeySize]byte
	for i := range 56 {
		yEqP[i] = 0xFF
	}
	yEqP[28] = 0xFE
	x0Sign1[0] = 0x01
	x0Sign1[56] = 0x80
	copy(badHigh[:], validPKBytes)
	badHigh[56] |= 0x01
	for i, bad := range [][]byte{yEqP[:], x0Sign1[:], badHigh[:], make([]byte, 56), make([]byte, 58)} {
		if _, err := ed448.ImportPublicKey(bad); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("bad public key %d err = %v, want ErrInvalidKey", i, err)
		}
	}
}

func checkNonCanonicalSigRejections(t *testing.T, pk *ed448.PublicKey, msg, sig []byte) {
	t.Helper()
	badSigL := append([]byte(nil), sig...)
	lBytes := mustHex(t, "f34458ab92c27823558fc58d72c26c219036d6ae49db4ec4e923ca7cffffffffffffffffffffffffffffffffffffffffffffffffffffff3f")
	copy(badSigL[57:113], lBytes)
	badSigL[113] = 0
	if pk.Verify(msg, badSigL) == nil {
		t.Fatal("Verify accepted S == L")
	}
	badSigTop := append([]byte(nil), sig...)
	badSigTop[113] = 1
	if pk.Verify(msg, badSigTop) == nil {
		t.Fatal("Verify accepted non-zero S[56]")
	}
	if pk.Verify(msg, sig[:ed448.SignatureSize-1]) == nil {
		t.Fatal("Verify accepted truncated signature")
	}
}

func TestSmallSubgroupAndNonCanonicalRejections(t *testing.T) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	msg := []byte("small-subgroup-and-canonical-check")
	sig, err := sk.Sign(msg)
	if err != nil {
		t.Fatal(err)
	}
	checkTorsionRejections(t, pk, msg, sig)
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	checkNonCanonicalPKRejections(t, raw)
	checkNonCanonicalSigRejections(t, pk, msg, sig)
}

type customZeroHashOpts struct{}

func (customZeroHashOpts) HashFunc() crypto.Hash { return 0 }

type signerOptFixture struct {
	sk  *ed448.PrivateKey
	pub *ed448.PublicKey
	msg []byte
	sig []byte
}

func checkInvalidHashAndOpts(t *testing.T, f signerOptFixture) {
	t.Helper()
	signer := f.sk.AsSigner()
	if _, err := signer.Sign(nil, f.msg, crypto.SHA256); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("Sign(SHA256) err = %v, want ErrUnsupportedHash", err)
	}
	if _, err := signer.SignMessage(nil, f.msg, crypto.SHA256); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("SignMessage(SHA256) err = %v, want ErrUnsupportedHash", err)
	}
	if _, err := signer.Sign(nil, f.msg, &ed448.SignerOptions{Hash: crypto.SHA512}); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("Sign(Options{Hash:SHA512}) err = %v, want ErrUnsupportedHash", err)
	}
	if _, err := signer.SignMessage(nil, f.msg, &ed448.SignerOptions{Hash: crypto.SHA256}); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("SignMessage(Hash:SHA256) err = %v, want ErrUnsupportedHash", err)
	}
	if _, err := signer.Sign(nil, f.msg, customZeroHashOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Sign(customZeroHashOpts) err = %v, want ErrInvalidInput", err)
	}
	if _, err := signer.SignMessage(nil, f.msg, customZeroHashOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SignMessage(customZeroHashOpts) err = %v, want ErrInvalidInput", err)
	}
}

func checkLongContextRejected(t *testing.T, f signerOptFixture) {
	t.Helper()
	longCtx := make([]byte, ed448.ContextMaxSize+1)
	if _, err := f.sk.SignWithOptions(f.msg, ed448.Options{Context: string(longCtx)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("SignWithContext(longCtx) err = %v, want ErrContextTooLong", err)
	}
	if _, err := f.sk.SignPreHash(f.msg, longCtx); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("SignPreHash(longCtx) err = %v, want ErrContextTooLong", err)
	}
	if _, err := f.sk.AsSigner().Sign(nil, f.msg, &ed448.SignerOptions{Context: string(longCtx)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("Sign(longCtx) err = %v, want ErrContextTooLong", err)
	}
	if _, err := f.sk.AsSigner().SignMessage(nil, f.msg, &ed448.SignerOptions{Context: string(longCtx)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("SignMessage(longCtx) err = %v, want ErrContextTooLong", err)
	}
	if err := f.pub.VerifyContext(f.msg, f.sig, string(longCtx)); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("VerifyContext(longCtx) err = %v, want ErrContextTooLong", err)
	}
}

func checkMessageSignerEquivalence(t *testing.T, sk *ed448.PrivateKey, msg, wantSig []byte) {
	t.Helper()
	signer := sk.AsSigner()
	s4, err := signer.SignMessage(rand.Reader, msg, nil)
	if err != nil || !bytes.Equal(wantSig, s4) {
		t.Fatalf("SignMessage(nil) mismatch: err=%v", err)
	}
	s5, err := signer.SignMessage(nil, msg, crypto.Hash(0))
	if err != nil || !bytes.Equal(wantSig, s5) {
		t.Fatalf("SignMessage(Hash(0)) mismatch: err=%v", err)
	}
	phOpts := &ed448.SignerOptions{PreHash: true, Context: "msg-signer-ph"}
	sPh, err := signer.SignMessage(rand.Reader, msg, phOpts)
	if err != nil {
		t.Fatalf("SignMessage(PreHash): %v", err)
	}
	if err := sk.PublicKey().VerifyPreHash(msg, sPh, []byte(phOpts.Context)); err != nil {
		t.Fatalf("VerifyContext(SignMessage PreHash): %v", err)
	}
}

func TestCryptoSignerAndOptionsValidation(t *testing.T) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()

	signer := sk.AsSigner()
	msg := []byte("standard crypto.Signer check")
	var nilOpts *ed448.SignerOptions

	s1, err := signer.Sign(rand.Reader, msg, nil)
	if err != nil {
		t.Fatalf("Sign(nil): %v", err)
	}
	s2, err := signer.Sign(nil, msg, crypto.Hash(0))
	if err != nil {
		t.Fatalf("Sign(Hash(0)): %v", err)
	}
	s3, err := signer.Sign(nil, msg, nilOpts)
	if err != nil {
		t.Fatalf("Sign((*Options)(nil)): %v", err)
	}
	if !bytes.Equal(s1, s2) || !bytes.Equal(s1, s3) {
		t.Fatal("deterministic pure Ed448 signatures differed across equivalent opts")
	}
	checkMessageSignerEquivalence(t, sk, msg, s1)
	pub, ok := signer.Public().(*ed448.PublicKey)
	if !ok || pub.Verify(msg, s1) != nil {
		t.Fatal("signer.Public() failed to verify signature")
	}
	fix := signerOptFixture{sk: sk, pub: pub, msg: msg, sig: s1}
	checkInvalidHashAndOpts(t, fix)
	checkLongContextRejected(t, fix)
}

func checkUninitPublicKeyEd448(t *testing.T) {
	t.Helper()
	var zeroPK ed448.PublicKey
	var nilPK *ed448.PublicKey
	for _, pk := range []*ed448.PublicKey{&zeroPK, nilPK} {
		if raw, err := pk.ExportRaw(); raw != nil || !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("uninitialized ExportRaw = (%x, %v)", raw, err)
		}
	}
	if zeroPK.Equal(&zeroPK) || nilPK.Equal(nilPK) {
		t.Fatal("uninit PublicKey.Equal should be false")
	}
	dummySig := make([]byte, ed448.SignatureSize)
	if !errors.Is(zeroPK.Verify([]byte("m"), dummySig), pqc.ErrInvalidKey) || !errors.Is(nilPK.Verify([]byte("m"), dummySig), pqc.ErrInvalidKey) {
		t.Fatal("uninit PublicKey.Verify should be false")
	}
	if err := zeroPK.VerifyContext([]byte("m"), dummySig, ""); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroPK.VerifyContext err = %v, want ErrInvalidKey", err)
	}
}

func checkUninitPrivateKeyEd448(t *testing.T) {
	t.Helper()
	var zeroSK ed448.PrivateKey
	var nilSK *ed448.PrivateKey
	if zeroSK.PublicKey() != nil || nilSK.PublicKey() != nil {
		t.Fatal("uninit PrivateKey.PublicKey should be nil")
	}
	if zeroSK.Public() != nil || nilSK.Public() != nil {
		t.Fatal("uninit PrivateKey.Public should be untyped nil")
	}
	if zeroSK.Equal(&zeroSK) || nilSK.Equal(nilSK) {
		t.Fatal("uninit PrivateKey.Equal should be false")
	}
	zeroSK.Destroy()
	nilSK.Destroy()
}

func checkUninitPrivateKeyOpsEd448(t *testing.T) {
	t.Helper()
	var zeroSK ed448.PrivateKey
	var nilSK *ed448.PrivateKey
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Seed err = %v, want ErrInvalidKey", err)
	}
	if _, err := nilSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.Seed err = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroSK.Sign([]byte("m")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.Sign err = %v, want ErrInvalidKey", err)
	}
	if _, err := nilSK.Sign([]byte("m")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.Sign err = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroSK.AsSigner().SignMessage(nil, []byte("m"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zeroSK.SignMessage err = %v, want ErrInvalidKey", err)
	}
	if _, err := nilSK.AsSigner().SignMessage(nil, []byte("m"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nilSK.SignMessage err = %v, want ErrInvalidKey", err)
	}
}

func checkEqualAndLongContext(t *testing.T, sk1 *ed448.PrivateKey) *ed448.PrivateKey {
	t.Helper()
	sk2, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk2.Destroy()

	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	sk1Clone, err := ed448.ImportSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	if !sk1.Equal(sk1) || !sk1.Equal(sk1Clone) || sk1.Equal(sk2) {
		sk1Clone.Destroy()
		t.Fatal("PrivateKey.Equal returned unexpected result")
	}
	if _, err := sk1.SignWithOptions([]byte("m"), ed448.Options{Context: string(make([]byte, ed448.ContextMaxSize+1))}); !errors.Is(err, pqc.ErrContextTooLong) {
		sk1Clone.Destroy()
		t.Fatalf("SignWithOptions long context err = %v, want ErrContextTooLong", err)
	}
	return sk1Clone
}

func checkDestroyedKeyEd448(t *testing.T) {
	t.Helper()
	sk1, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	sk1Clone := checkEqualAndLongContext(t, sk1)
	defer sk1Clone.Destroy()

	sk1.Destroy()
	sk1.Destroy()
	if _, err := sk1.ExportSeed(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Seed err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk1.Sign([]byte("m")); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk1.AsSigner().SignMessage(nil, []byte("m"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed SignMessage err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sk1.SignPreHash([]byte("m"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed SignPreHash err = %v, want ErrKeyDestroyed", err)
	}
	if sk1.Equal(sk1) || sk1.Equal(sk1Clone) {
		t.Fatal("destroyed PrivateKey.Equal should be false")
	}
}

func TestZeroValueNilDestroyedAndConcurrency(t *testing.T) {
	checkUninitPublicKeyEd448(t)
	checkUninitPrivateKeyEd448(t)
	checkUninitPrivateKeyOpsEd448(t)
	checkDestroyedKeyEd448(t)

	if _, err := ed448.ImportSeed(make([]byte, ed448.SeedSize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("ImportSeed short seed err = %v, want ErrInvalidKey", err)
	}

	sk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	worker := func() {
		for range 8 {
			_, _ = sk.Sign([]byte("race"))
		}
	}
	var wg sync.WaitGroup
	wg.Go(worker)
	wg.Go(worker)
	wg.Go(worker)
	wg.Go(worker)
	sk.Destroy()
	wg.Wait()
}
