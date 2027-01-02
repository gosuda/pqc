package secretbox_test

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha512"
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

func deriveXAESSubKeyForTest(t *testing.T, rawKey, n1 []byte) [32]byte {
	t.Helper()
	blk, err := aes.NewCipher(rawKey)
	if err != nil {
		t.Fatalf("aes.NewCipher: %v", err)
	}
	var zero16, l, k1, m1, m2 [16]byte
	cipher.NewCBCEncrypter(blk, zero16[:]).CryptBlocks(l[:], zero16[:])
	msb := l[0] >> 7
	mask := uint8(0) - msb
	for i := range 15 {
		k1[i] = (l[i] << 1) | (l[i+1] >> 7)
	}
	k1[15] = (l[15] << 1) ^ (0x87 & mask)
	m1[0], m1[1], m1[2], m1[3] = 0x00^k1[0], 0x01^k1[1], 'X'^k1[2], 0x00^k1[3]
	m2[0], m2[1], m2[2], m2[3] = 0x00^k1[0], 0x02^k1[1], 'X'^k1[2], 0x00^k1[3]
	for i := range 12 {
		m1[4+i] = n1[i] ^ k1[4+i]
		m2[4+i] = n1[i] ^ k1[4+i]
	}
	var kSub [32]byte
	cipher.NewCBCEncrypter(blk, zero16[:]).CryptBlocks(kSub[:16], m1[:])
	cipher.NewCBCEncrypter(blk, zero16[:]).CryptBlocks(kSub[16:], m2[:])
	return kSub
}

func buildSingleAADForTest(header, aad []byte) []byte {
	out := make([]byte, 0, len(header)+8+len(aad))
	out = append(out, header...)
	out = binary.BigEndian.AppendUint64(out, uint64(len(aad)))
	return append(out, aad...)
}

func computeCTXTagV3ForTest(key, nonce, aadIn, origTag []byte) [32]byte {
	const dom = "gosuda.pqc.ctx.xaes256gcm.v3"
	h := sha512.New512_256()
	var u16 [2]byte
	var u64 [8]byte
	binary.BigEndian.PutUint16(u16[:], uint16(len(dom)))
	_, _ = h.Write(u16[:])
	_, _ = io.WriteString(h, dom)
	_, _ = h.Write(key)
	binary.BigEndian.PutUint16(u16[:], uint16(len(nonce)))
	_, _ = h.Write(u16[:])
	_, _ = h.Write(nonce)
	binary.BigEndian.PutUint64(u64[:], uint64(len(aadIn)))
	_, _ = h.Write(u64[:])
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
	cipher.NewCBCEncrypter(blk, zero[:]).CryptBlocks(hBytes[:], zero[:])
	copy(j0[:12], nonce[:])
	j0[15] = 1
	cipher.NewCBCEncrypter(blk, zero[:]).CryptBlocks(s0Bytes[:], j0[:])
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		t.Fatalf("cipher.NewGCM: %v", err)
	}
	return gcm, gf128FromBytes(hBytes[:]), gf128FromBytes(s0Bytes[:])
}

// TestCMT4RealTwoKeyXAESGCMCollisionRejected constructs a real 32-byte ciphertext + 16-byte
// GCM tag that simultaneously opens cleanly under two distinct keys (k1, k2) in raw XAES-256-GCM,
// then proves secretbox.FIPS() (XAES-256-GCM-CTX) opens it under k1 and rejects it under k2.
func TestCMT4RealTwoKeyXAESGCMCollisionRejected(t *testing.T) {
	k1, err := secretbox.NIST().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey k1: %v", err)
	}
	defer k1.Destroy()
	k2, err := secretbox.NIST().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey k2: %v", err)
	}
	defer k2.Destroy()

	hdr := buildXAESGCMHeaderForTest()
	wireNonce := hdr[2:]
	var n2 [12]byte
	copy(n2[:], wireNonce[12:24])
	userAAD := []byte("cmt4-collision-aad")
	aadIn := buildSingleAADForTest(hdr, userAAD)
	k1Bytes, err := k1.ExportRaw()
	if err != nil {
		t.Fatalf("k1.ExportRaw: %v", err)
	}
	k2Bytes, err := k2.ExportRaw()
	if err != nil {
		t.Fatalf("k2.ExportRaw: %v", err)
	}
	sub1 := deriveXAESSubKeyForTest(t, k1Bytes, wireNonce[:12])
	sub2 := deriveXAESSubKeyForTest(t, k2Bytes, wireNonce[:12])
	collidingCT, tag1, pt1 := solveTwoKeyAESGCMCollision(t, [2][32]byte{sub1, sub2}, [2][12]byte{n2, n2}, aadIn)

	ctxTag := computeCTXTagV3ForTest(k1Bytes, wireNonce, aadIn, tag1[:])
	env := concatBytes(hdr, collidingCT, tag1[:], ctxTag[:])
	gotPT, err := k1.Open(env, userAAD)
	if err != nil || !bytes.Equal(gotPT, pt1) {
		t.Fatalf("k1.Open failed on valid CTX envelope: %v", err)
	}
	if _, err := k2.Open(env, userAAD); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("k2.Open accepted colliding ciphertext: err=%v, want ErrOpenFailed", err)
	}
}

func buildXAESGCMHeaderForTest() []byte {
	hdr := make([]byte, 2+24)
	hdr[0] = (pqc.WireVersion << 4) | byte(pqc.ModeSingle)
	hdr[1] = byte(pqc.SuiteSecretBoxXAES256GCMCTX)
	for i := 2; i < len(hdr); i++ {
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
	if _, err := zeroKey.ExportBinary(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Key.ExportBinary err = %v, want ErrInvalidKey", err)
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
	k1, _ := secretbox.Default().GenerateKey()
	defer k1.Destroy()
	k2, _ := secretbox.NIST().GenerateKey()
	defer k2.Destroy()

	var fullBuf bytes.Buffer
	swGood, _ := k1.NewWriterWithConfig(&fullBuf, []byte("aad"), secretbox.WriterConfig{ChunkSize: 1024})
	_, _ = swGood.Write([]byte("hello stream"))
	_ = swGood.Close()

	sr, err := k1.NewReader(bytes.NewReader(fullBuf.Bytes()), []byte("aad"))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	if err := sr.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) {
		t.Fatalf("StreamReader.Close: got %v, want ErrStreamIncomplete", err)
	}
	if err := sr.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) {
		t.Fatalf("second StreamReader.Close: got %v, want ErrStreamIncomplete", err)
	}
	if _, err := sr.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrClosed) {
		t.Fatalf("Read after Close err = %v, want ErrClosed", err)
	}
	if _, err := k2.NewReader(bytes.NewReader(fullBuf.Bytes()), []byte("aad")); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite NewReader err = %v, want ErrSuiteMismatch", err)
	}
	wErr := errors.New("disk full")
	if _, err := k1.NewWriter(failOnceWriter{err: wErr}, nil); !errors.Is(err, wErr) {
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
	k, _ := secretbox.NIST().GenerateKey()
	defer k.Destroy()

	ioErr := errors.New("connection reset")
	fw := &failAfterHeaderWriter{hdrBytes: 2 + secretbox.NIST().Spec().EncOrSaltSize + 4, err: ioErr}
	sw, err := k.NewWriterWithConfig(fw, []byte("aad"), secretbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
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
