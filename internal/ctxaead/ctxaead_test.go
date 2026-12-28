package ctxaead

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha512"
	"encoding/binary"
	"errors"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
)

func testAESGCM(t *testing.T, key []byte) cipher.AEAD {
	t.Helper()
	blk, err := aes.NewCipher(key)
	if err != nil {
		t.Fatalf("aes.NewCipher: %v", err)
	}
	a, err := cipher.NewGCM(blk)
	if err != nil {
		t.Fatalf("cipher.NewGCM: %v", err)
	}
	return a
}

func testSecurity() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    128,
		ConstantTime:  true,
		FIPS:          pqc.FIPSDelegated,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrCMT4,
	}
}

func TestComputeTagExactFraming(t *testing.T) {
	key := bytes.Repeat([]byte{0x42}, KeySize)
	nonce := []byte("0123456789ab")
	aad := []byte("associated-data")
	origTag := bytes.Repeat([]byte{0x99}, OrigTagSize)
	domain := "gosuda.pqc.ctx.test.v2"

	var got [CTXTagSize]byte
	if err := ComputeTag(&got, domain, key, nonce, aad, origTag); err != nil {
		t.Fatalf("ComputeTag: %v", err)
	}

	h := sha512.New512_256()
	var u16 [2]byte
	var u64 [8]byte
	binary.BigEndian.PutUint16(u16[:], uint16(len(domain)))
	_, _ = h.Write(u16[:])
	_, _ = h.Write([]byte(domain))
	_, _ = h.Write(key)
	binary.BigEndian.PutUint16(u16[:], uint16(len(nonce)))
	_, _ = h.Write(u16[:])
	_, _ = h.Write(nonce)
	binary.BigEndian.PutUint64(u64[:], uint64(len(aad)))
	_, _ = h.Write(u64[:])
	_, _ = h.Write(aad)
	_, _ = h.Write(origTag)
	want := h.Sum(nil)

	if !bytes.Equal(got[:], want) {
		t.Fatalf("ComputeTag mismatch:\n got  %x\n want %x", got[:], want)
	}
}

func TestRoundTrip(t *testing.T) {
	key := bytes.Repeat([]byte{0x11}, KeySize)
	nonce := []byte("nonce-12byte")
	pt := []byte("ctxaead round-trip payload")
	aad := []byte("header-aad")

	var destroyCount atomic.Int32
	a, err := New(testAESGCM(t, key), key, "gosuda.pqc.ctx.test.v2", testSecurity(), func() {
		destroyCount.Add(1)
	})
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	assertWrapperMetadata(t, a, 12)

	prefix := []byte("pfx:")
	ct := a.Seal(append([]byte(nil), prefix...), nonce, pt, aad)
	if !bytes.HasPrefix(ct, prefix) {
		t.Fatal("Seal clobbered dst prefix")
	}
	body := ct[len(prefix):]
	if len(body) != len(pt)+WireTagSize {
		t.Fatalf("ciphertext len = %d, want %d", len(body), len(pt)+WireTagSize)
	}
	got, err := a.Open(nil, nonce, body, aad)
	if err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("Open failed: err=%v pt=%q", err, got)
	}
	assertEmptyPlaintextRoundTrip(t, a, nonce, aad)

	a.Destroy()
	a.Destroy()
	if destroyCount.Load() != 1 {
		t.Fatalf("destroyInner called %d times, want 1", destroyCount.Load())
	}
}

func assertWrapperMetadata(t *testing.T, a pqc.AEAD, wantNonce int) {
	t.Helper()
	if a.NonceSize() != wantNonce || a.Overhead() != WireTagSize || a.Security() != testSecurity() {
		t.Fatalf("unexpected metadata: nonce=%d overhead=%d sec=%+v", a.NonceSize(), a.Overhead(), a.Security())
	}
}

func assertEmptyPlaintextRoundTrip(t *testing.T, a pqc.AEAD, nonce, aad []byte) {
	t.Helper()
	emptyCT := a.Seal(nil, nonce, nil, aad)
	if len(emptyCT) != WireTagSize {
		t.Fatalf("empty ct len = %d, want %d", len(emptyCT), WireTagSize)
	}
	if emptyPT, err := a.Open(nil, nonce, emptyCT, aad); err != nil || len(emptyPT) != 0 {
		t.Fatalf("empty Open failed: err=%v len=%d", err, len(emptyPT))
	}
}

type commitmentCase struct {
	key    []byte
	domain string
	nonce  []byte
	body   []byte
	aad    []byte
}

func TestCommitmentTamperChecks(t *testing.T) {
	key := bytes.Repeat([]byte{0x11}, KeySize)
	nonce := []byte("nonce-12byte")
	pt := []byte("ctxaead commitment payload")
	aad := []byte("header-aad")
	domain := "gosuda.pqc.ctx.test.v2"

	a, err := New(testAESGCM(t, key), key, domain, testSecurity(), nil)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	defer a.Destroy()

	body := a.Seal(nil, nonce, pt, aad)
	tc := commitmentCase{key: key, domain: domain, nonce: nonce, body: body, aad: aad}
	assertByteFlipRejected(t, a, tc)
	assertContextCommitment(t, a, tc)
	if _, err := a.Open(nil, nonce, body[:WireTagSize-1], aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("short ct err = %v, want ErrOpenFailed", err)
	}
}

func assertByteFlipRejected(t *testing.T, a pqc.AEAD, tc commitmentCase) {
	t.Helper()
	ptLen := len(tc.body) - WireTagSize
	for _, idx := range []int{0, ptLen / 2, ptLen, ptLen + OrigTagSize - 1, ptLen + OrigTagSize, len(tc.body) - 1} {
		tampered := append([]byte(nil), tc.body...)
		tampered[idx] ^= 0x01
		if _, err := a.Open(nil, tc.nonce, tampered, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("flip byte %d err = %v, want ErrOpenFailed", idx, err)
		}
	}
}

func assertContextCommitment(t *testing.T, a pqc.AEAD, tc commitmentCase) {
	t.Helper()
	badAAD := append([]byte(nil), tc.aad...)
	badAAD[0] ^= 0x80
	if _, err := a.Open(nil, tc.nonce, tc.body, badAAD); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("bad AAD err = %v, want ErrOpenFailed", err)
	}

	badNonce := append([]byte(nil), tc.nonce...)
	badNonce[0] ^= 0x01
	if _, err := a.Open(nil, badNonce, tc.body, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("bad nonce err = %v, want ErrOpenFailed", err)
	}

	key2 := append([]byte(nil), tc.key...)
	key2[0] ^= 0x01
	a2, err := New(testAESGCM(t, key2), key2, tc.domain, testSecurity(), nil)
	if err != nil {
		t.Fatalf("New key2: %v", err)
	}
	defer a2.Destroy()
	if _, err := a2.Open(nil, tc.nonce, tc.body, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key err = %v, want ErrOpenFailed", err)
	}

	aDom, err := New(testAESGCM(t, tc.key), tc.key, "gosuda.pqc.ctx.other.v2", testSecurity(), nil)
	if err != nil {
		t.Fatalf("New other domain: %v", err)
	}
	defer aDom.Destroy()
	if _, err := aDom.Open(nil, tc.nonce, tc.body, tc.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong domain err = %v, want ErrOpenFailed", err)
	}
}

type leakyMockAEAD struct {
	nonceSize int
	overhead  int
	failOpen  bool
}

func (m *leakyMockAEAD) NonceSize() int { return m.nonceSize }
func (m *leakyMockAEAD) Overhead() int  { return m.overhead }

func (m *leakyMockAEAD) Seal(dst, _ /* nonce */, plaintext, _ /* aad */ []byte) []byte {
	dst = append(dst, plaintext...)
	return append(dst, bytes.Repeat([]byte{0x7A}, m.overhead)...)
}

func (m *leakyMockAEAD) Open(dst, _ /* nonce */, ciphertext, _ /* aad */ []byte) ([]byte, error) {
	ptLen := len(ciphertext) - m.overhead
	dst = append(dst, ciphertext[:ptLen]...)
	if m.failOpen {
		return nil, errors.New("mock inner auth fail")
	}
	return dst, nil
}

func assertFailedOpenWipedTail(t *testing.T, a pqc.AEAD, nonce, ct, aad []byte, ptLen int) { //nolint:complexity // test helper for No-RUP tail verification
	t.Helper()
	outBuf := make([]byte, 2, 2+ptLen+16)
	outBuf[0], outBuf[1] = 0xAA, 0xBB
	copy(outBuf[2:2+ptLen], bytes.Repeat([]byte{0xDD}, ptLen))
	if _, err := a.Open(outBuf, nonce, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Open err = %v, want ErrOpenFailed", err)
	}
	if outBuf[0] != 0xAA || outBuf[1] != 0xBB {
		t.Fatal("prefix corrupted on failed Open")
	}
	for i, b := range outBuf[2 : 2+ptLen] {
		if b != 0 {
			t.Fatalf("failed Open leaked byte %#x at index %d", b, i)
		}
	}
}

func TestNoRUPWipesOutputOnMismatch(t *testing.T) {
	key := bytes.Repeat([]byte{0x33}, KeySize)
	nonce := bytes.Repeat([]byte{0x55}, 12)
	pt := []byte("top-secret-plaintext-must-not-leak")
	aad := []byte("aad")

	mock := &leakyMockAEAD{nonceSize: 12, overhead: OrigTagSize}
	a, err := New(mock, key, "gosuda.pqc.ctx.norup.v2", testSecurity(), nil)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	defer a.Destroy()

	ct := a.Seal(nil, nonce, pt, aad)

	// Case 1: T_ctx mismatch never releases plaintext and wipes dst tail.
	badCTX := append([]byte(nil), ct...)
	badCTX[len(badCTX)-1] ^= 0x01
	assertFailedOpenWipedTail(t, a, nonce, badCTX, aad, len(pt))

	// Case 2: T_ctx matches, inner AEAD leaks plaintext into dst before failing.
	mock.failOpen = true
	assertFailedOpenWipedTail(t, a, nonce, ct, aad, len(pt))
}

func TestNewValidation(t *testing.T) {
	key := bytes.Repeat([]byte{0x22}, KeySize)
	inner := testAESGCM(t, key)

	cases := []struct {
		name  string
		inner cipher.AEAD
		key   []byte
		dom   string
		want  error
	}{
		{"nil_inner", nil, key, "dom", pqc.ErrInvalidInput},
		{"short_key", inner, key[:KeySize-1], "dom", pqc.ErrInvalidKey},
		{"empty_domain", inner, key, "", pqc.ErrInvalidInput},
		{"oversized_domain", inner, key, strings.Repeat("a", MaxDomainLen+1), pqc.ErrInvalidInput},
		{"bad_overhead", &leakyMockAEAD{nonceSize: 12, overhead: 32}, key, "dom", pqc.ErrInvalidInput},
		{"bad_nonce_size", &leakyMockAEAD{nonceSize: MaxNonceLen + 1, overhead: OrigTagSize}, key, "dom", pqc.ErrInvalidInput},
	}
	for _, tc := range cases {
		if _, err := New(tc.inner, tc.key, tc.dom, testSecurity(), nil); !errors.Is(err, tc.want) {
			t.Fatalf("%s err = %v, want %v", tc.name, err, tc.want)
		}
	}
}

func TestComputeTagValidationAndNilWrapper(t *testing.T) {
	key := bytes.Repeat([]byte{0x22}, KeySize)
	var tag [CTXTagSize]byte
	orig := make([]byte, OrigTagSize)

	cases := []struct {
		name string
		err  error
		want error
	}{
		{"nil_dst", ComputeTag(nil, "dom", key, nil, nil, orig), pqc.ErrInvalidInput},
		{"short_key", ComputeTag(&tag, "dom", key[:16], nil, nil, orig), pqc.ErrInvalidKey},
		{"empty_domain", ComputeTag(&tag, "", key, nil, nil, orig), pqc.ErrInvalidInput},
		{"oversized_nonce", ComputeTag(&tag, "dom", key, make([]byte, MaxNonceLen+1), nil, orig), pqc.ErrInvalidInput},
		{"short_origTag", ComputeTag(&tag, "dom", key, nil, nil, orig[:15]), pqc.ErrInvalidInput},
	}
	for _, tc := range cases {
		if !errors.Is(tc.err, tc.want) {
			t.Fatalf("ComputeTag %s err = %v, want %v", tc.name, tc.err, tc.want)
		}
	}

	var nilW *wrapper
	nilW.Destroy()
	if nilW.NonceSize() != 0 || nilW.Security() != (pqc.Security{}) {
		t.Fatal("nil wrapper metadata unexpected")
	}
	if _, err := nilW.Open(nil, nil, nil, nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil wrapper Open err = %v", err)
	}
}

func TestDestroyConcurrencyAndErrors(t *testing.T) {
	key := bytes.Repeat([]byte{0x77}, KeySize)
	nonce := bytes.Repeat([]byte{0x88}, 12)
	pt := []byte("concurrent-destroy-payload")
	aad := []byte("aad")

	a, err := New(testAESGCM(t, key), key, "gosuda.pqc.ctx.race.v2", testSecurity(), nil)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	ct := a.Seal(nil, nonce, pt, aad)

	if _, err := a.Open(nil, nonce[:11], ct, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("bad nonce Open err = %v, want ErrInvalidInput", err)
	}
	buf := make([]byte, 128)
	copy(buf[:len(ct)], ct)
	if _, err := a.Open(buf[1:1], nonce, buf[:len(ct)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact overlap Open err = %v, want ErrInvalidInput", err)
	}

	var wg sync.WaitGroup
	wg.Go(func() { _, _ = a.Open(nil, nonce, ct, aad) })
	wg.Go(func() { _, _ = a.Open(nil, nonce, ct, aad) })
	wg.Go(func() { a.Destroy(); a.Destroy() })
	wg.Wait()

	if _, err := a.Open(nil, nonce, ct, aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("post-Destroy Open err = %v, want ErrKeyDestroyed", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("post-Destroy Seal did not panic")
		}
	}()
	_ = a.Seal(nil, nonce, pt, aad)
}
