package xmss

import (
	"bytes"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
)

type xmssVector struct {
	key, sig, msg []byte
}

func TestReferenceXMSSVectors(t *testing.T) {
	t.Parallel()
	vectors := []struct {
		p    Parameters
		path string
	}{
		{XMSSSHA2_10_256(), "testdata/xmss-01.bin"},
		{XMSSSHAKE_10_256(), "testdata/xmss-07.bin"},
		{XMSSSHAKE256_10_256(), "testdata/xmss-10.bin"},
		{XMSSMTSHA2_20_4_256(), "testdata/xmssmt-02.bin"},
		{XMSSMTSHAKE256_20_4_256(), "testdata/xmssmt-2a.bin"},
	}
	for _, tc := range vectors {
		t.Run(tc.p.String(), func(t *testing.T) {
			t.Parallel()
			v := readXMSSVector(t, tc.p, tc.path)
			checkXMSSVector(t, tc.p, v)
			checkXMSSSigningVector(t, tc.p, v)
		})
	}
}

func readXMSSVector(t *testing.T, p Parameters, path string) xmssVector {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	keyEnd, sigEnd := p.PublicKeySize(), p.PublicKeySize()+p.SignatureSize()
	if len(raw) != sigEnd+1 {
		t.Fatalf("%s: got %d bytes, want %d", path, len(raw), sigEnd+1)
	}
	return xmssVector{key: raw[:keyEnd], sig: raw[keyEnd:sigEnd], msg: raw[sigEnd:]}
}

func checkXMSSVector(t *testing.T, p Parameters, v xmssVector) {
	t.Helper()
	pk, err := p.ImportPublicKey(v.key)
	if err != nil {
		t.Fatal(err)
	}
	if encoded, err := pk.ExportRaw(); err != nil || !bytes.Equal(encoded, v.key) {
		t.Fatal("public key changed on round trip")
	}
	badKey := bytes.Clone(v.key)
	badKey[3] ^= 0xff // OID.
	if _, err := p.ImportPublicKey(badKey); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("wrong public-key OID: got %v, want ErrInvalidKey", err)
	}
	if err := pk.Verify(v.msg, v.sig); err != nil {
		t.Fatal(err)
	}
	badSig := bytes.Clone(v.sig)
	badSig[len(badSig)-1] ^= 1 // Final authentication node.
	if err := pk.Verify(v.msg, badSig); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("modified signature: got %v, want ErrInvalidSignature", err)
	}
}

func checkXMSSSigningVector(t *testing.T, p Parameters, v xmssVector) {
	t.Helper()
	// Seed and signing index from xmss-reference/test/vectors.c.
	var skSeed, skPRF, pubSeed [32]byte
	for i := range skSeed {
		skSeed[i], skPRF[i], pubSeed[i] = byte(i), byte(i+32), byte(i+64)
	}
	topTree, pk := buildTopTreeAndPub(p, &skSeed, &pubSeed)
	if encoded, err := pk.ExportRaw(); err != nil || !bytes.Equal(encoded, v.key) {
		t.Fatal("generated public key does not match vector")
	}
	key := xmssSignKey{p: p, skSeed: &skSeed, skPRF: &skPRF, pub: pk, topTree: topTree}
	sig, err := signAtIndex(key, p.MaxSignatures()/2, v.msg)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(sig, v.sig) {
		t.Fatal("generated signature does not match vector")
	}
}
