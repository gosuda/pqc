package xaes256gcm

import (
	"bytes"
	"crypto/sha3"
	"encoding/hex"
	"errors"
	"os"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("bad hex %q: %v", s, err)
	}
	return b
}

// TestOfficialC2SPXAES verifies the C2SP XAES-256-GCM test vectors covering
// both MSB(L) = 0 and MSB(L) = 1 CMAC subkey derivation paths.
func TestOfficialC2SPXAES(t *testing.T) {
	vectors := []struct {
		name  string
		key   string
		nonce string
		pt    string
		aad   string
		want  string
		k1    string
		kSub  string
	}{
		{
			name:  "msb_zero_empty_aad",
			key:   "0101010101010101010101010101010101010101010101010101010101010101",
			nonce: "4142434445464748494a4b4c4d4e4f505152535455565758", // "ABCDEFGHIJKLMNOPQRSTUVWX"
			pt:    "584145532d3235362d47434d",                         // "XAES-256-GCM"
			aad:   "",
			want:  "ce546ef63c9cc60765923609b33a9a1974e96e52daf2fcf7075e2271",
			k1:    "e531954aca063d5b8d9c47a47d4cc6f0",
			kSub:  "c8612c9ed53fe43e8e005b828a1631a0bbcb6ab2f46514ec4f439fcfd0fa969b",
		},
		{
			name:  "msb_one_with_aad",
			key:   "0303030303030303030303030303030303030303030303030303030303030303",
			nonce: "4142434445464748494a4b4c4d4e4f505152535455565758", // "ABCDEFGHIJKLMNOPQRSTUVWX"
			pt:    "584145532d3235362d47434d",                         // "XAES-256-GCM"
			aad:   "633273702e6f72672f584145532d3235362d47434d",       // "c2sp.org/XAES-256-GCM"
			want:  "986ec1832593df5443a179437fd083bf3fdb41abd740a21f71eb769d",
			k1:    "23810ec50edb99f374409466ed1f4b7b",
			kSub:  "e9c621d4cdd9b11b00a6427ad7e559aeedd66b3857646677748f8ca796cb3fd8",
		},
	}

	for _, tc := range vectors {
		t.Run(tc.name, func(t *testing.T) {
			key := mustHex(t, tc.key)
			nonce := mustHex(t, tc.nonce)
			pt := mustHex(t, tc.pt)
			aad := mustHex(t, tc.aad)
			want := mustHex(t, tc.want)

			a, err := New(key)
			if err != nil {
				t.Fatalf("New: %v", err)
			}
			defer a.Destroy()

			checkOfficialC2SPSubkeys(t, a.(*xaesCipher), nonce, [2]string{tc.k1, tc.kSub})
			got := a.Seal(nil, nonce, pt, aad)
			if !bytes.Equal(got, want) {
				t.Fatalf("Seal mismatch:\n got  %x\n want %x", got, want)
			}
			dec, err := a.Open(nil, nonce, want, aad)
			if err != nil {
				t.Fatalf("Open: %v", err)
			}
			if !bytes.Equal(dec, pt) {
				t.Fatalf("Open plaintext mismatch: got %x want %x", dec, pt)
			}
		})
	}
	t.Log("C2SP XAES-256-GCM: 2 fixed cases")
}

func checkOfficialC2SPSubkeys(t *testing.T, x *xaesCipher, nonce []byte, want [2]string) {
	t.Helper()
	x.mu.RLock()
	defer x.mu.RUnlock()
	if !bytes.Equal(x.k1[:], mustHex(t, want[0])) {
		t.Fatalf("CMAC subkey K1 = %x, want %s", x.k1, want[0])
	}
	n1 := [gcmNonceSize]byte(nonce)
	var kSub [KeySize]byte
	deriveSubKey(x.block, &x.k1, &kSub, &n1)
	if !bytes.Equal(kSub[:], mustHex(t, want[1])) {
		t.Fatalf("derived AES key = %x, want %s", kSub, want[1])
	}
}

func TestOfficialC2SPXAESAccumulated(t *testing.T) {
	t.Parallel()
	generator, digest := sha3.NewSHAKE128(), sha3.NewSHAKE128()
	accumulateC2SPXAES(t, generator, digest, 10_000)

	// The 10,000-case digest is also the prefix of the million-case stream.
	state, err := digest.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	prefix := sha3.NewSHAKE128()
	if err := prefix.UnmarshalBinary(state); err != nil {
		t.Fatal(err)
	}
	checkC2SPAccumulatedHash(t, prefix, "e6b9edf2df6cec60c8cbd864e2211b597fb69a529160cd040d56c0c210081939")
	t.Log("C2SP XAES-256-GCM: 10,000 accumulated cases")

	if os.Getenv("PQC_FULL_KAT") == "1" {
		accumulateC2SPXAES(t, generator, digest, 1_000_000-10_000)
		checkC2SPAccumulatedHash(t, digest, "2163ae1445985a30b60585ee67daa55674df06901b890593e824b8a7c885ab15")
		t.Log("C2SP XAES-256-GCM: 1,000,000 accumulated cases")
	}
}

func accumulateC2SPXAES(t *testing.T, generator, digest *sha3.SHAKE, count int) {
	t.Helper()
	var key [KeySize]byte
	var nonce [NonceSize]byte
	var ptBuf, aadBuf, decBuf [255]byte
	var ctBuf [255 + TagSize]byte
	for i := range count {
		_, _ = generator.Read(key[:])
		_, _ = generator.Read(nonce[:])
		pt := readC2SPXAESField(generator, &ptBuf)
		aad := readC2SPXAESField(generator, &aadBuf)
		a, err := New(key[:])
		if err != nil {
			t.Fatalf("iter %d New: %v", i, err)
		}
		ct := a.Seal(ctBuf[:0], nonce[:], pt, aad)
		dec, err := a.Open(decBuf[:0], nonce[:], ct, aad)
		a.Destroy()
		if err != nil || !bytes.Equal(dec, pt) {
			t.Fatalf("iter %d Open = (%x, %v), want %x", i, dec, err, pt)
		}
		_, _ = digest.Write(ct)
	}
}

func readC2SPXAESField(generator *sha3.SHAKE, buf *[255]byte) []byte {
	var length [1]byte
	_, _ = generator.Read(length[:])
	out := buf[:length[0]]
	_, _ = generator.Read(out)
	return out
}

func checkC2SPAccumulatedHash(t *testing.T, digest *sha3.SHAKE, want string) {
	t.Helper()
	var got [32]byte
	_, _ = digest.Read(got[:])
	if gotHex := hex.EncodeToString(got[:]); gotHex != want {
		t.Fatalf("accumulated hash = %s, want %s", gotHex, want)
	}
}

func TestSecurityMetadata(t *testing.T) {
	wantRaw := pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    0,
		ConstantTime:  true,
		FIPS:          pqc.FIPSDelegated,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrINDDollar,
	}
	if Security() != wantRaw || !Security().IsFIPS() {
		t.Fatalf("Security() = %+v, want %+v", Security(), wantRaw)
	}

	wantCTX := wantRaw
	wantCTX.CommitBits = 128
	wantCTX.Attrs |= pqc.AttrCMT4
	if SecurityCTX() != wantCTX || !SecurityCTX().IsFIPS() {
		t.Fatalf("SecurityCTX() = %+v, want %+v", SecurityCTX(), wantCTX)
	}
}

func assertCTXNoRUPTamper(t *testing.T, a pqc.AEAD, nonce, ct, aad []byte, ptLen int) { //nolint:complexity // test helper verifying No-RUP across tag and body flips
	t.Helper()
	for _, idx := range []int{0, ptLen, ptLen + TagSize - 1, ptLen + TagSize, len(ct) - 1} {
		bad := append([]byte(nil), ct...)
		bad[idx] ^= 0x01
		outBuf := make([]byte, 2, 2+ptLen+16)
		outBuf[0], outBuf[1] = 0xAA, 0xBB
		if _, err := a.Open(outBuf, nonce, bad, aad); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("flip idx %d err = %v, want ErrOpenFailed", idx, err)
		}
		for i, b := range outBuf[2 : 2+ptLen] {
			if b != 0 {
				t.Fatalf("flip idx %d leaked byte %#x at %d", idx, b, i)
			}
		}
	}
}

func assertCTXCommitment(t *testing.T, a pqc.AEAD, key, nonce, ct, aad []byte) { //nolint:complexity // test helper verifying key, nonce, and AAD commitment
	t.Helper()
	key2 := append([]byte(nil), key...)
	key2[31] ^= 0x01
	a2, err := NewCTX(key2)
	if err != nil {
		t.Fatalf("NewCTX key2: %v", err)
	}
	defer a2.Destroy()
	if _, err := a2.Open(nil, nonce, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key err = %v, want ErrOpenFailed", err)
	}
	badNonce := append([]byte(nil), nonce...)
	badNonce[0] ^= 0x01
	if _, err := a.Open(nil, badNonce, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong nonce err = %v, want ErrOpenFailed", err)
	}
	badAAD := append([]byte(nil), aad...)
	badAAD[0] ^= 0x01
	if _, err := a.Open(nil, nonce, ct, badAAD); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong aad err = %v, want ErrOpenFailed", err)
	}
}

func TestInvalidKeyLengths(t *testing.T) {
	if _, err := New(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("New short key err = %v, want ErrInvalidKey", err)
	}
	if _, err := NewCTX(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewCTX short key err = %v, want ErrInvalidKey", err)
	}
}

func assertCTXMetadata(t *testing.T, a pqc.AEAD) {
	t.Helper()
	if a.NonceSize() != NonceSize || a.Overhead() != CTXTagSize || a.Security() != SecurityCTX() {
		t.Fatalf("unexpected CTX metadata: nonce=%d overhead=%d sec=%+v", a.NonceSize(), a.Overhead(), a.Security())
	}
}

func TestNewCTXRoundTripCommitmentAndNoRUP(t *testing.T) {
	key := bytes.Repeat([]byte{0x5A}, KeySize)
	nonce := bytes.Repeat([]byte{0xA5}, NonceSize)
	pt := []byte("xaes-256-gcm-ctx-payload")
	aad := []byte("xaes-aad")

	a, err := NewCTX(key)
	if err != nil {
		t.Fatalf("NewCTX: %v", err)
	}
	defer a.Destroy()
	assertCTXMetadata(t, a)

	ct := a.Seal(nil, nonce, pt, aad)
	if len(ct) != len(pt)+CTXTagSize {
		t.Fatalf("CTX ct len = %d, want %d", len(ct), len(pt)+CTXTagSize)
	}
	got, err := a.Open(nil, nonce, ct, aad)
	if err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("CTX Open failed: %v", err)
	}

	assertCTXNoRUPTamper(t, a, nonce, ct, aad, len(pt))
	assertCTXCommitment(t, a, key, nonce, ct, aad)
}

type destroyTestCase struct {
	nonce []byte
	pt    []byte
	ct    []byte
	aad   []byte
}

func assertDestroyBehavior(t *testing.T, a pqc.AEAD, tc destroyTestCase) {
	t.Helper()
	var wg sync.WaitGroup
	wg.Go(func() { _, _ = a.Open(nil, tc.nonce, tc.ct, tc.aad) })
	wg.Go(func() { _, _ = a.Open(nil, tc.nonce, tc.ct, tc.aad) })
	wg.Go(func() { a.Destroy(); a.Destroy() })
	wg.Wait()

	if _, err := a.Open(nil, tc.nonce, tc.ct, tc.aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("post-Destroy Open err = %v, want ErrKeyDestroyed", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("post-Destroy Seal did not panic")
		}
	}()
	_ = a.Seal(nil, tc.nonce, tc.pt, tc.aad)
}

func assertRawEdgeRejections(t *testing.T, a pqc.AEAD, nonce, ct, aad []byte) { //nolint:complexity // test helper covering edge input rejections
	t.Helper()
	if _, err := a.Open(nil, nonce[:NonceSize-1], ct, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("short nonce Open err = %v", err)
	}
	if _, err := a.Open(nil, nonce, ct[:TagSize-1], aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("short ct Open err = %v", err)
	}
	buf := make([]byte, 128)
	copy(buf[:len(ct)], ct)
	if _, err := a.Open(buf[1:1], nonce, buf[:len(ct)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlap Open err = %v", err)
	}
	var nilX *xaesCipher
	nilX.Destroy()
	if _, err := nilX.Open(nil, nonce, ct, aad); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil receiver Open err = %v", err)
	}
}

func TestDestroyConcurrencyAndEdgeCases(t *testing.T) {
	key := bytes.Repeat([]byte{0x19}, KeySize)
	nonce := bytes.Repeat([]byte{0x28}, NonceSize)
	pt := []byte("destroy-race-payload")
	aad := []byte("aad")

	a, err := New(key)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	if a.NonceSize() != NonceSize || a.Overhead() != TagSize || a.Security() != Security() {
		t.Fatal("unexpected raw metadata")
	}
	ct := a.Seal(nil, nonce, pt, aad)
	assertRawEdgeRejections(t, a, nonce, ct, aad)
	assertDestroyBehavior(t, a, destroyTestCase{nonce: nonce, pt: pt, ct: ct, aad: aad})

	aCTX, err := NewCTX(key)
	if err != nil {
		t.Fatalf("NewCTX: %v", err)
	}
	ctCTX := aCTX.Seal(nil, nonce, pt, aad)
	assertDestroyBehavior(t, aCTX, destroyTestCase{nonce: nonce, pt: pt, ct: ctCTX, aad: aad})
}
