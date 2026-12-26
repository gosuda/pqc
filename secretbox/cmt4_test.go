package secretbox_test

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

// gf128 represents a NIST SP 800-38D GHASH field element (bit-reflected GF(2^128)).
type gf128 struct {
	hi uint64
	lo uint64
}

func gf128FromBytes(b []byte) gf128 {
	return gf128{
		hi: binary.BigEndian.Uint64(b[0:8]),
		lo: binary.BigEndian.Uint64(b[8:16]),
	}
}

func (x gf128) bytes() [16]byte {
	var out [16]byte
	binary.BigEndian.PutUint64(out[0:8], x.hi)
	binary.BigEndian.PutUint64(out[8:16], x.lo)
	return out
}

func gf128Xor(a, b gf128) gf128 { return gf128{hi: a.hi ^ b.hi, lo: a.lo ^ b.lo} }

func gf128Mul(x, y gf128) gf128 {
	var z gf128
	v := y
	for i := range 128 {
		var bit uint64
		if i < 64 {
			bit = (x.hi >> (63 - i)) & 1
		} else {
			bit = (x.lo >> (127 - i)) & 1
		}
		if bit == 1 {
			z.hi ^= v.hi
			z.lo ^= v.lo
		}
		lsb := v.lo & 1
		v.lo = (v.lo >> 1) | (v.hi << 63)
		v.hi >>= 1
		if lsb == 1 {
			v.hi ^= 0xE100000000000000
		}
	}
	return z
}

func gf128Inv(x gf128) gf128 {
	res := gf128{hi: 1 << 63, lo: 0}
	sq := x
	for range 127 {
		sq = gf128Mul(sq, sq)
		res = gf128Mul(res, sq)
	}
	return res
}

func ghashBlocks(h gf128, aad, ct []byte) gf128 {
	var y gf128
	absorb := func(data []byte) {
		for off := 0; off < len(data); off += 16 {
			var blk [16]byte
			copy(blk[:], data[off:min(off+16, len(data))])
			y = gf128Mul(gf128Xor(y, gf128FromBytes(blk[:])), h)
		}
	}
	absorb(aad)
	absorb(ct)
	var lenBlk [16]byte
	binary.BigEndian.PutUint64(lenBlk[0:8], uint64(len(aad))*8)
	binary.BigEndian.PutUint64(lenBlk[8:16], uint64(len(ct))*8)
	return gf128Mul(gf128Xor(y, gf128FromBytes(lenBlk[:])), h)
}

func deriveAESGCMKeyNonceForTest(fixedHeader, rawKey, salt []byte) (key [32]byte, nonce [12]byte) {
	var buf [44]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.sb.aesgcm.v1"))
	_, _ = xof.Write(fixedHeader)
	_, _ = xof.Write(rawKey)
	_, _ = xof.Write(salt)
	_, _ = xof.Read(buf[:])
	copy(key[:], buf[:32])
	copy(nonce[:], buf[32:44])
	return key, nonce
}

func buildSingleAADForTest(header, aad []byte) []byte {
	out := make([]byte, 0, len(header)+8+len(aad))
	out = append(out, header...)
	out = binary.BigEndian.AppendUint64(out, uint64(len(aad)))
	return append(out, aad...)
}

func computeCTXTagForTest(key, nonce, aadIn, origTag []byte) [32]byte {
	h := sha3.New256()
	_, _ = h.Write([]byte("gosuda.pqc.sb.aesgcm.ctx.v1"))
	_, _ = h.Write(key)
	_, _ = h.Write(nonce)
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(aadIn)))
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(aadIn)
	_, _ = h.Write(origTag)
	var out [32]byte
	h.Sum(out[:0])
	return out
}

func gcmParams(t *testing.T, key [32]byte, nonce [12]byte) (cipher.AEAD, gf128, gf128) {
	t.Helper()
	blk, err := aes.NewCipher(key[:])
	if err != nil {
		t.Fatalf("aes.NewCipher: %v", err)
	}
	var zero, hBytes, j0, s0Bytes [16]byte
	blk.Encrypt(hBytes[:], zero[:])
	copy(j0[:12], nonce[:])
	j0[15] = 1
	blk.Encrypt(s0Bytes[:], j0[:])
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		t.Fatalf("cipher.NewGCM: %v", err)
	}
	return gcm, gf128FromBytes(hBytes[:]), gf128FromBytes(s0Bytes[:])
}

// TestCMT4RealTwoKeyAESGCMCollisionRejected constructs a real 32-byte ciphertext + 16-byte
// GCM tag that simultaneously opens cleanly under two distinct keys (k1, k2) in raw AES-256-GCM,
// then proves secretbox AES-256-GCM-CTX opens it under k1 and rejects it under k2.
func TestCMT4RealTwoKeyAESGCMCollisionRejected(t *testing.T) {
	k1, err := secretbox.GenerateKey(secretbox.SuiteAES256GCMCTX())
	if err != nil {
		t.Fatalf("GenerateKey k1: %v", err)
	}
	defer k1.Destroy()
	k2, err := secretbox.GenerateKey(secretbox.SuiteAES256GCMCTX())
	if err != nil {
		t.Fatalf("GenerateKey k2: %v", err)
	}
	defer k2.Destroy()

	hdr := buildAESGCMHeaderForTest()
	userAAD := []byte("cmt4-collision-aad")
	aadIn := buildSingleAADForTest(hdr, userAAD)
	k1Bytes, err := k1.Bytes()
	if err != nil {
		t.Fatalf("k1.Bytes: %v", err)
	}
	k2Bytes, err := k2.Bytes()
	if err != nil {
		t.Fatalf("k2.Bytes: %v", err)
	}
	ek1, n1 := deriveAESGCMKeyNonceForTest(hdr[:9], k1Bytes, hdr[9:])
	ek2, n2 := deriveAESGCMKeyNonceForTest(hdr[:9], k2Bytes, hdr[9:])
	collidingCT, tag1, pt1 := solveTwoKeyAESGCMCollision(t, [2][32]byte{ek1, ek2}, [2][12]byte{n1, n2}, aadIn)

	ctxTag := computeCTXTagForTest(ek1[:], n1[:], aadIn, tag1[:])
	env := concatBytes(hdr, collidingCT, tag1[:], ctxTag[:])
	gotPT, err := secretbox.Open(k1, env, userAAD)
	if err != nil || !bytes.Equal(gotPT, pt1) {
		t.Fatalf("secretbox.Open(k1) failed on valid CTX envelope: %v", err)
	}
	if _, err := secretbox.Open(k2, env, userAAD); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("secretbox.Open(k2) accepted colliding ciphertext: err=%v, want ErrOpenFailed", err)
	}
}

func buildAESGCMHeaderForTest() []byte {
	hdr := make([]byte, 41)
	copy(hdr[0:4], "GPQC")
	hdr[4] = byte(pqc.WireVersion)
	hdr[5] = byte(pqc.KindSecretBox)
	binary.BigEndian.PutUint16(hdr[6:8], uint16(pqc.SuiteSecretBoxAES256GCMCTX))
	for i := 9; i < 41; i++ {
		hdr[i] = byte(i)
	}
	return hdr
}

func solveTwoKeyAESGCMCollision(t *testing.T, keys [2][32]byte, nonces [2][12]byte, aadIn []byte) (ct []byte, tag [16]byte, pt1 []byte) {
	t.Helper()
	gcm1, h1, s01 := gcmParams(t, keys[0], nonces[0])
	gcm2, h2, s02 := gcmParams(t, keys[1], nonces[1])

	var zeroCT [32]byte
	t1Zero := gf128Xor(s01, ghashBlocks(h1, aadIn, zeroCT[:]))
	t2Zero := gf128Xor(s02, ghashBlocks(h2, aadIn, zeroCT[:]))
	coeff := gf128Xor(gf128Mul(h1, h1), gf128Mul(h2, h2))
	c1 := gf128Mul(gf128Xor(t1Zero, t2Zero), gf128Inv(coeff))

	ct = make([]byte, 32)
	c1Bytes := c1.bytes()
	copy(ct[16:], c1Bytes[:])
	tag = gf128Xor(s01, ghashBlocks(h1, aadIn, ct)).bytes()
	tag2 := gf128Xor(s02, ghashBlocks(h2, aadIn, ct)).bytes()
	if !bytes.Equal(tag[:], tag2[:]) {
		t.Fatalf("GF(2^128) solver did not produce colliding tags")
	}

	rawCipherAndTag := append(append([]byte(nil), ct...), tag[:]...)
	var err error
	pt1, err = gcm1.Open(nil, nonces[0][:], rawCipherAndTag, aadIn)
	if err != nil {
		t.Fatalf("raw AES-GCM failed under k1: %v", err)
	}
	if _, err := gcm2.Open(nil, nonces[1][:], rawCipherAndTag, aadIn); err != nil {
		t.Fatalf("raw AES-GCM failed under k2: %v", err)
	}
	return ct, tag, pt1
}

type failOnceWriter struct {
	err error
}

func (f failOnceWriter) Write([]byte) (int, error) { return 0, f.err }

func TestSecretBoxZeroValuesFailClosedAndCrossSuiteStream(t *testing.T) {
	verifySecretBoxZeroValues(t)
	verifySecretStreamCloseAndCrossSuite(t)
}

func verifySecretBoxZeroValues(t *testing.T) {
	t.Helper()
	var zeroKey secretbox.Key
	if zeroKey.Equal(&zeroKey) {
		t.Fatalf("zero-value Key.Equal(self) = true, want false")
	}
	if _, err := zeroKey.MarshalBinary(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Key.MarshalBinary err = %v, want ErrInvalidKey", err)
	}
	var zeroSW secretbox.StreamWriter
	if _, err := zeroSW.Write([]byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamWriter.Write err = %v, want ErrInvalidInput", err)
	}
	var zeroSR secretbox.StreamReader
	if _, err := zeroSR.Read(make([]byte, 8)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamReader.Read err = %v, want ErrInvalidInput", err)
	}
}

func verifySecretStreamCloseAndCrossSuite(t *testing.T) {
	t.Helper()
	k1, _ := secretbox.GenerateKey(secretbox.SuiteAEGIS256CMT())
	defer k1.Destroy()
	k2, _ := secretbox.GenerateKey(secretbox.SuiteAES256GCMCTX())
	defer k2.Destroy()

	var fullBuf bytes.Buffer
	swGood, _ := secretbox.NewStreamWriter(&fullBuf, k1, []byte("aad"), &secretbox.StreamOptions{ChunkSize: 1024})
	_, _ = swGood.Write([]byte("hello stream"))
	_ = swGood.Close()

	sr, err := secretbox.NewStreamReader(bytes.NewReader(fullBuf.Bytes()), k1, []byte("aad"))
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
	}
	if err := sr.Close(); err != nil {
		t.Fatalf("StreamReader.Close: %v", err)
	}
	if err := sr.Close(); err != nil {
		t.Fatalf("second StreamReader.Close: %v", err)
	}
	if _, err := sr.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Read after Close err = %v, want ErrInvalidInput", err)
	}
	if _, err := secretbox.NewStreamReader(bytes.NewReader(fullBuf.Bytes()), k2, []byte("aad")); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite NewStreamReader err = %v, want ErrSuiteMismatch", err)
	}
	wErr := errors.New("disk full")
	if _, err := secretbox.NewStreamWriter(failOnceWriter{err: wErr}, k1, nil, nil); !errors.Is(err, wErr) {
		t.Fatalf("failing header Write err = %v, want %v", err, wErr)
	}
}

type failAfterHeaderWriter struct {
	hdrBytes int
	written  int
	err      error
}

func (w *failAfterHeaderWriter) Write(p []byte) (int, error) {
	if w.written < w.hdrBytes {
		w.written += len(p)
		return len(p), nil
	}
	return 0, w.err
}

func TestSecretStreamWriterPoisonOnBodyIOError(t *testing.T) {
	k, _ := secretbox.GenerateKey(secretbox.SuiteAES256GCMCTX())
	defer k.Destroy()

	ioErr := errors.New("connection reset")
	fw := &failAfterHeaderWriter{hdrBytes: 45, err: ioErr}
	sw, err := secretbox.NewStreamWriter(fw, k, []byte("aad"), &secretbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewStreamWriter: %v", err)
	}
	if _, err := sw.Write([]byte("buffered")); err != nil {
		t.Fatalf("buffered Write: %v", err)
	}
	if err := sw.Rekey(); !errors.Is(err, ioErr) {
		t.Fatalf("Rekey err = %v, want %v", err, ioErr)
	}
	if _, err := sw.Write([]byte("retry-different-plaintext")); !errors.Is(err, ioErr) {
		t.Fatalf("poisoned Write err = %v, want %v", err, ioErr)
	}
	if err := sw.Close(); !errors.Is(err, ioErr) {
		t.Fatalf("poisoned Close err = %v, want %v", err, ioErr)
	}
	_ = io.EOF
}
