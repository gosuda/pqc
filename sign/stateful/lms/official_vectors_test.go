package lms

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
)

type lmsVector struct {
	key, sig, msg []byte
}

func readLMSVector(t *testing.T, path string, sizes [3]int) lmsVector {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	keyEnd, sigEnd := sizes[0], sizes[0]+sizes[1]
	if len(raw) != sigEnd+sizes[2] {
		t.Fatalf("%s: got %d bytes, want %d", path, len(raw), sigEnd+sizes[2])
	}
	return lmsVector{key: raw[:keyEnd], sig: raw[keyEnd:sigEnd], msg: raw[sigEnd:]}
}

func checkLMSPublicKey(t *testing.T, p Parameters, raw []byte) *PublicKey {
	t.Helper()
	pk, err := p.ImportPublicKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	if encoded, err := pk.ExportRaw(); err != nil || !bytes.Equal(encoded, raw) {
		t.Fatal("public key changed on round trip")
	}
	badKey := bytes.Clone(raw)
	badKey[3] ^= 0xff // LMS type, or level count for HSS.
	if _, err := p.ImportPublicKey(badKey); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("wrong public-key header: got %v, want ErrInvalidKey", err)
	}
	return pk
}

func checkLMSVector(t *testing.T, p Parameters, v lmsVector) {
	t.Helper()
	pk := checkLMSPublicKey(t, p, v.key)
	if err := pk.Verify(v.msg, v.sig); err != nil {
		t.Fatal(err)
	}
	badSig := bytes.Clone(v.sig)
	badSig[len(badSig)-1] ^= 1 // Final LMS authentication node.
	if err := pk.Verify(v.msg, badSig); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("modified signature: got %v, want ErrInvalidSignature", err)
	}
}

func checkLMSKeyGeneration(t *testing.T, p Parameters, raw, seed []byte) treeMat {
	t.Helper()
	id := raw[8:24]
	tree, ok := buildMerkleTree(p, id, seed)
	if !ok {
		t.Fatal("LMS tree generation failed")
	}
	pk := buildPublicKey(p, id, tree)
	if encoded, err := pk.ExportRaw(); err != nil || !bytes.Equal(encoded, raw) {
		t.Fatal("generated public key does not match vector")
	}
	return treeMat{id: id, seed: seed, tree: tree}
}

func checkLMSSigningVector(t *testing.T, p Parameters, v lmsVector, seed []byte) {
	t.Helper()
	mat := checkLMSKeyGeneration(t, p, v.key, seed)
	q := binary.BigEndian.Uint32(v.sig[:4])
	sig, ok := signSingleTree(p, mat, q, [2][]byte{v.sig[8 : 8+p.m], v.msg})
	if !ok || !bytes.Equal(sig, v.sig) {
		t.Fatal("generated signature does not match vector")
	}
}

func TestOfficialLMSVectors(t *testing.T) {
	t.Parallel()
	t.Run("RFC8554/Case1", func(t *testing.T) {
		t.Parallel()
		v := readLMSVector(t, "testdata/rfc8554-case1.bin", [3]int{60, 2644, 162})
		checkLMSVector(t, HSS2LevelSHA256M32H5W8(), v)
		checkRFC8554LMSLevels(t, v, false)
	})
	t.Run("RFC8554/Case2", func(t *testing.T) {
		t.Parallel()
		v := readLMSVector(t, "testdata/rfc8554-case2.bin", [3]int{60, 3860, 131})
		// Full verification of a mixed-parameter HSS hierarchy is not supported.
		checkRFC8554LMSLevels(t, v, true)
	})
	t.Run("RFC9858/Case1", func(t *testing.T) {
		t.Parallel()
		p := LMSSHA256M24H5W8()
		v := readLMSVector(t, "testdata/rfc9858-case1.bin", [3]int{48, 780, 28})
		var seed [24]byte
		for i := range seed {
			seed[i] = byte(i)
		}
		checkLMSVector(t, p, v)
		checkLMSSigningVector(t, p, v, seed[:])
	})
}

func TestPublishedNISTLMSVector(t *testing.T) {
	t.Parallel()
	p := LMSSHA256M24H5W8()
	v := readLMSVector(t, "testdata/nist-lms-m24-h5-w8.bin", [3]int{48, 780, 32})
	checkLMSVector(t, p, v)
	checkLMSSigningVector(t, p, v, make([]byte, 24))
}

func checkRFC8554LMSLevels(t *testing.T, v lmsVector, mixed bool) {
	t.Helper()
	leaf := LMSSHA256M32H5W8()
	root := leaf
	if mixed {
		root = LMSSHA256M32H10W4()
	}
	// Strip Nspk; the root signature covers the serialized child public key.
	childStart := 4 + root.SignatureSize()
	childEnd := childStart + leaf.PublicKeySize()
	first := lmsVector{key: v.key[4:], sig: v.sig[4:childStart], msg: v.sig[childStart:childEnd]}
	second := lmsVector{key: first.msg, sig: v.sig[childEnd:], msg: v.msg}
	checkLMSVector(t, root, first)
	checkLMSVector(t, leaf, second)
	if mixed {
		checkLMSSigningVector(t, root, first, rfc8554Seed(t, "558b8966c48ae9cb898b423c83443aae014a72f1b1ab5cc85cf1d892903b5439"))
		checkLMSSigningVector(t, leaf, second, rfc8554Seed(t, "a1c4696e2608035a886100d05cd99945eb3370731884a8235e2fb3d4d71f2547"))
	}
}

func rfc8554Seed(t *testing.T, raw string) []byte {
	t.Helper()
	seed, err := hex.DecodeString(raw)
	if err != nil {
		t.Fatal(err)
	}
	return seed
}

func TestPublishedNISTLMSKeyVectors(t *testing.T) {
	t.Parallel()
	vectors := []struct {
		p    Parameters
		path string
	}{
		{LMSSHA256M32H5W8(), "testdata/nist-key-sha256-m32-h5-w8.bin"},
		{LMSSHA256M32H10W4(), "testdata/nist-key-sha256-m32-h10-w4.bin"},
		{LMSSHAKE256M32H5W4(), "testdata/nist-key-shake-m32-h5-w4.bin"},
	}
	for _, tc := range vectors {
		t.Run(tc.p.String(), func(t *testing.T) {
			t.Parallel()
			v := readLMSVector(t, tc.path, [3]int{56, 0, 0})
			checkLMSPublicKey(t, tc.p, v.key)
			checkLMSKeyGeneration(t, tc.p, v.key, make([]byte, 32))
		})
	}
}

func TestReferenceLMSVectors(t *testing.T) {
	t.Parallel()
	v := readLMSVector(t, "testdata/cisco-shake-h5-w4.bin", [3]int{56, 2348, 1})
	checkLMSVector(t, LMSSHAKE256M32H5W4(), v)
}
