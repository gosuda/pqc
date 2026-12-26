package ed448

import (
	"bytes"
	"encoding/hex"
	"testing"
)

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("hex decode: %v", err)
	}
	return b
}

func TestOpenSSLCrossCheck(t *testing.T) {
	seedBytes := mustHex(t,
		"e8d46c74c2f55c5c2bcfac97faeb78312a7df6a94c8beeb5ffdd2c69f15a3932"+
			"955feeafa0259e937a20b6cf3860556aec7fc656e021c321ba")
	wantPub := mustHex(t,
		"e789190b555286e6d97f35da160fe86bf1630da06a0fa6684fa0f96686c4d790"+
			"de97932177fd5ada5c26700605ee3d383e00348722e5fc6900")
	wantSig := mustHex(t,
		"634c3e49582b00faa44301b0851b581507b749a0086df950ec790327bab4e86e"+
			"11516c1944e0b250528f8a1830dd1ceb028359e39bfb44dd80b606b53d79a281"+
			"864105702ddb350886c03a531eabc4ff7bcc17e6732b03e0e4d597574d15f6c8"+
			"db4fc65f9ae2b05f032660de360f5d6b0400")

	var seed [SeedSize]byte
	copy(seed[:], seedBytes)
	var sk [PrivateKeySize]byte
	NewKeyFromSeed(&seed, &sk)
	if !bytes.Equal(sk[SeedSize:], wantPub) {
		t.Fatalf("public key mismatch:\ngot:  %x\nwant: %x", sk[SeedSize:], wantPub)
	}

	var sig [SignatureSize]byte
	msg := []byte("gosuda-pqc-ed448-verify")
	Sign(&sk, msg, nil, &sig)
	if !bytes.Equal(sig[:], wantSig) {
		t.Fatalf("signature mismatch:\ngot:  %x\nwant: %x", sig[:], wantSig)
	}

	var pk [PublicKeySize]byte
	copy(pk[:], wantPub)
	if !Verify(&pk, msg, nil, &sig) {
		t.Fatal("Verify failed on OpenSSL-compatible signature")
	}
}

func TestRFC8032Section74Vectors(t *testing.T) {
	// RFC 8032 Section 7.4 official test vectors (empty message, 1-byte message, and "foo" context).
	cases := []struct {
		name string
		seed string
		pub  string
		ctx  string
		msg  string
		sig  string
	}{
		{
			name: "empty_msg",
			seed: "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
			pub:  "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
			ctx:  "",
			msg:  "",
			sig:  "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600",
		},
		{
			name: "one_byte_03",
			seed: "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
			pub:  "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
			ctx:  "",
			msg:  "03",
			sig:  "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00",
		},
		{
			name: "context_foo",
			seed: "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
			pub:  "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
			ctx:  "666f6f",
			msg:  "03",
			sig:  "d4f8f6131770dd46f40867d6fd5d5055de43541f8c5e35abbcd001b32a89f7d2151f7647f11d8ca2ae279fb842d607217fce6e042f6815ea000c85741de5c8da1144a6a1aba7f96de42505d7a7298524fda538fccbbb754f578c1cad10d54d0d5428407e85dcbc98a49155c13764e66c3c00",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var seed [SeedSize]byte
			copy(seed[:], mustHex(t, tc.seed))
			var sk [PrivateKeySize]byte
			NewKeyFromSeed(&seed, &sk)
			wantPub := mustHex(t, tc.pub)
			if !bytes.Equal(sk[SeedSize:], wantPub) {
				t.Fatalf("pub mismatch:\ngot:  %x\nwant: %x", sk[SeedSize:], wantPub)
			}
			var sig [SignatureSize]byte
			msg := mustHex(t, tc.msg)
			ctx := mustHex(t, tc.ctx)
			Sign(&sk, msg, ctx, &sig)
			wantSig := mustHex(t, tc.sig)
			if !bytes.Equal(sig[:], wantSig) {
				t.Fatalf("sig mismatch:\ngot:  %x\nwant: %x", sig[:], wantSig)
			}
			var pk [PublicKeySize]byte
			copy(pk[:], wantPub)
			if !Verify(&pk, msg, ctx, &sig) {
				t.Fatal("Verify failed")
			}
			// Flip 1 bit of signature and verify rejection.
			badSig := sig
			badSig[0] ^= 0x01
			if Verify(&pk, msg, ctx, &badSig) {
				t.Fatal("accepted 1-bit flipped signature")
			}
			// Context mismatch must reject.
			if Verify(&pk, msg, append(ctx, 0x00), &sig) {
				t.Fatal("accepted wrong context")
			}
		})
	}
}

func TestStrictNonCanonicalRejections(t *testing.T) {
	var seed [SeedSize]byte
	seed[0] = 7
	var sk [PrivateKeySize]byte
	NewKeyFromSeed(&seed, &sk)
	var pk [PublicKeySize]byte
	copy(pk[:], sk[SeedSize:])
	var sig [SignatureSize]byte
	Sign(&sk, []byte("test"), nil, &sig)

	// 1. Non-zero low bits in public key byte 56.
	badPK := pk
	badPK[56] |= 0x01
	if Verify(&badPK, []byte("test"), nil, &sig) {
		t.Fatal("accepted non-canonical pk[56]")
	}
	// 2. Non-canonical y == p in public key.
	var pPK [PublicKeySize]byte
	for i := range 56 {
		pPK[i] = 0xFF
	}
	pPK[28] = 0xFE
	if Verify(&pPK, []byte("test"), nil, &sig) {
		t.Fatal("accepted y == p in public key")
	}
	// 3. Non-canonical S == L in signature.
	badSig := sig
	lBytes := mustHex(t, "f34458ab92c27823558fc58d72c26c219036d6ae49db4ec4e923ca7cffffffffffffffffffffffffffffffffffffffffffffffffffffff3f")
	copy(badSig[57:113], lBytes)
	badSig[113] = 0
	if Verify(&pk, []byte("test"), nil, &badSig) {
		t.Fatal("accepted S == L")
	}
	// 4. Non-zero top byte of S.
	badSig2 := sig
	badSig2[113] = 1
	if Verify(&pk, []byte("test"), nil, &badSig2) {
		t.Fatal("accepted non-zero S[56]")
	}
	// 5. x == 0 with sign bit 1 (non-canonical identity encoding).
	var badId [PublicKeySize]byte
	badId[0] = 1
	badId[56] = 0x80
	var pt projPoint
	if pointDecode(&pt, &badId) {
		t.Fatal("accepted x=0 with sign bit 1")
	}
	// 6. Verify 0 allocs/op.
	allocs := testing.AllocsPerRun(20, func() {
		if !Verify(&pk, []byte("test"), nil, &sig) {
			t.Fatal("verify failed")
		}
	})
	if allocs != 0 {
		t.Fatalf("expected 0 allocs/op in ed448.Verify, got %v", allocs)
	}
}
