// Package sigtest provides internal KAT digest, META.yml validation, and
// crypto.MessageSigner contract test helpers for experimental signature packages.
package sigtest

import (
	"bytes"
	"crypto"
	"crypto/rand"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"gosuda.org/pqc"
)

// TestVectorIterations matches the normative 100-round META.yml testvectors-sha256 protocol.
const TestVectorIterations = 100

// ComputeSigTestVectorsSHA256 implements the normative META.yml testvectors-sha256 transcript:
// SHAKE256("gosuda.pqc.tv.v1" || LP16(scheme)) drives 100 deterministic KeyGen/Sign/Verify rounds
// and hashes LP64(pk) || LP64(sig) with SHA-256.
func ComputeSigTestVectorsSHA256(
	scheme string,
	keySeedLen, msgLen int,
	round func(keySeed, msg []byte) (pk, sig []byte, err error),
) ([32]byte, error) {
	var zero [32]byte
	if round == nil || keySeedLen <= 0 || msgLen < 0 {
		return zero, pqc.ErrInvalidInput
	}
	stream := newTVStream(scheme)
	h := sha256.New()
	keySeed := make([]byte, keySeedLen)
	msg := make([]byte, msgLen)

	for range TestVectorIterations {
		if _, err := stream.Read(keySeed); err != nil {
			return zero, err
		}
		if _, err := stream.Read(msg); err != nil {
			return zero, err
		}
		pk, sig, err := round(keySeed, msg)
		if err != nil {
			return zero, err
		}
		writeLP64(h, pk)
		writeLP64(h, sig)
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out, nil
}

// VerifyMetaDigest checks testvectors-sha256 in metaPath equals got.
func VerifyMetaDigest(metaPath string, got [32]byte) error {
	raw, err := os.ReadFile(metaPath) //nolint:gosec // test helper reads package META.yml
	if err != nil {
		return err
	}
	gotHex := hex.EncodeToString(got[:])
	for line := range strings.SplitSeq(string(raw), "\n") {
		key, val, ok := strings.Cut(strings.TrimSpace(line), ":")
		if !ok || strings.TrimSpace(key) != "testvectors-sha256" {
			continue
		}
		if wantHex := strings.TrimSpace(val); wantHex != gotHex {
			return fmt.Errorf("%s: testvectors-sha256 = %s, want %s", metaPath, gotHex, wantHex)
		}
		return nil
	}
	return fmt.Errorf("%s: missing testvectors-sha256", metaPath)
}

// VerifyMetaSizes checks every key: size entry in metaPath's sizes section via exact line matching.
func VerifyMetaSizes(metaPath string, want map[string]int) error {
	raw, err := os.ReadFile(metaPath) //nolint:gosec // test helper reads package META.yml
	if err != nil {
		return err
	}
	found := make(map[string]string, len(want))
	for line := range strings.SplitSeq(string(raw), "\n") {
		if k, v, ok := strings.Cut(strings.TrimSpace(line), ":"); ok {
			found[strings.TrimSpace(k)] = strings.TrimSpace(v)
		}
	}
	for k, v := range want {
		wantVal := fmt.Sprintf("%d", v)
		if gotVal, ok := found[k]; !ok || gotVal != wantVal {
			return fmt.Errorf("%s: size %q = %q, want %q", metaPath, k, gotVal, wantVal)
		}
	}
	return nil
}

// CheckSignerContract verifies crypto.Signer, crypto.MessageSigner, default entropy,
// pure-message opts, context binding, and rejection of unsupported options.
func CheckSignerContract(
	t *testing.T,
	sk crypto.MessageSigner,
	verifyFn func(msg, sig []byte, ctx string) error,
) {
	t.Helper()
	msg := []byte("signer-contract-msg")
	sig1, err := sk.Sign(nil, msg, crypto.Hash(0))
	if err != nil {
		t.Fatalf("Sign(nil, Hash(0)): %v", err)
	}
	if err := verifyFn(msg, sig1, ""); err != nil {
		t.Fatalf("Verify Sign output: %v", err)
	}
	sig2, err := sk.SignMessage(nil, msg, nil)
	if err != nil {
		t.Fatalf("SignMessage(nil, nil): %v", err)
	}
	if err := verifyFn(msg, sig2, ""); err != nil {
		t.Fatalf("Verify SignMessage output: %v", err)
	}
	checkSignerContext(t, sk, msg, verifyFn)
	checkBadSignerOpts(t, sk, msg)
}

func checkSignerContext(t *testing.T, sk crypto.MessageSigner, msg []byte, verifyFn func([]byte, []byte, string) error) {
	t.Helper()
	const ctx = "test"
	sig, err := sk.SignMessage(rand.Reader, msg, &pqc.SignOptions{Context: ctx})
	if err != nil {
		t.Fatalf("SignMessage with context: %v", err)
	}
	if err := verifyFn(msg, sig, ctx); err != nil {
		t.Fatalf("Verify SignMessage output: %v", err)
	}
	if err := verifyFn(msg, sig, ""); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("SignMessage signature did not bind its context: %v", err)
	}
}

func checkBadSignerOpts(t *testing.T, sk crypto.MessageSigner, msg []byte) {
	t.Helper()
	r := bytes.NewReader([]byte{1})
	if sig, err := sk.Sign(r, msg, nil); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) {
		t.Fatalf("Sign with external reader = %x, %v", sig, err)
	}
	if sig, err := sk.SignMessage(r, msg, nil); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) || r.Len() != 1 {
		t.Fatalf("SignMessage with external reader = %x, %v; %d bytes left", sig, err, r.Len())
	}
	if _, err := sk.SignMessage(nil, msg, &pqc.SignOptions{Context: strings.Repeat("a", 256)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("256-byte context err = %v, want ErrContextTooLong", err)
	}
	badOpts := []crypto.SignerOpts{
		crypto.SHA256,
		&pqc.SignOptions{Hash: crypto.SHA256},
		&pqc.SignOptions{PreHash: pqc.PreHashSHA256},
		&pqc.SignOptions{ExternalMu: true},
	}
	for i, opt := range badOpts {
		if _, err := sk.SignMessage(nil, msg, opt); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("badOpts[%d] err = %v, want ErrInvalidInput", i, err)
		}
	}
}

func newTVStream(scheme string) *sha3.SHAKE {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.tv.v1"))
	var lp16 [2]byte
	binary.BigEndian.PutUint16(lp16[:], uint16(len(scheme))) //nolint:gosec // short scheme identifier
	_, _ = xof.Write(lp16[:])
	_, _ = xof.Write([]byte(scheme))
	return xof
}

func writeLP64(dst interface{ Write([]byte) (int, error) }, b []byte) {
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(b)))
	_, _ = dst.Write(lp[:])
	_, _ = dst.Write(b)
}
