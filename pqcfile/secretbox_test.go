//go:build (linux && !android) || (darwin && !ios && cgo)

package pqcfile

import (
	"bytes"
	"errors"
	"os"
	"strings"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

func secretKey(t *testing.T) *secretbox.Key {
	t.Helper()
	key, err := secretbox.NIST().GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(key.Destroy)
	return key
}

func TestSecretBoxStreamInteroperability(t *testing.T) {
	p := pathsForTest(t)
	key := secretKey(t)
	aad := []byte("explicit metadata")
	if err := Encrypt(key, p.dst, p.src, aad); err != nil {
		t.Fatal(err)
	}
	sealed, err := os.ReadFile(p.dst)
	if err != nil {
		t.Fatal(err)
	}
	var plaintext bytes.Buffer
	if err := key.DecryptTo(&plaintext, bytes.NewReader(sealed), aad); err != nil {
		t.Fatal(err)
	}
	if plaintext.String() != original {
		t.Fatalf("Box stream read = %q", plaintext.String())
	}

	var stream bytes.Buffer
	if err := key.EncryptTo(&stream, strings.NewReader(original), aad); err != nil {
		t.Fatal(err)
	}
	writeFile(t, p.dst, stream.String())
	opened := p.dst + "-other-name"
	if err := Decrypt(key, opened, p.dst, aad); err != nil {
		t.Fatal(err)
	}
	requireContent(t, opened, original)
	requireContent(t, p.dst, stream.String())
	requireClean(t, p)
}

func TestSecretBoxRejectedEndingLeavesNoPlaintext(t *testing.T) {
	key := secretKey(t)
	aad := []byte("explicit metadata")
	var stream bytes.Buffer
	if err := key.EncryptTo(&stream, strings.NewReader(original), aad); err != nil {
		t.Fatal(err)
	}
	sealed := stream.Bytes()
	corrupt := bytes.Clone(sealed)
	corrupt[len(corrupt)-1] ^= 1
	for _, tc := range []struct {
		name string
		data []byte
		err  error
	}{
		{"invalid final frame", corrupt, pqc.ErrOpenFailed},
		{"truncated final frame", sealed[:len(sealed)-1], pqc.ErrTruncatedStream},
		{"trailing data", append(bytes.Clone(sealed), 0), pqc.ErrTrailingData},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := pathsForTest(t)
			in := p.src + "-ciphertext"
			writeFile(t, in, string(tc.data))
			if err := Decrypt(key, p.dst, in, aad); !errors.Is(err, tc.err) {
				t.Fatalf("decrypt: %v, want %v", err, tc.err)
			}
			requireAbsent(t, p.dst)
			writeFile(t, p.dst, "existing")
			if err := DecryptWithConfig(key, p.dst, in, aad, Config{Overwrite: true}); !errors.Is(err, tc.err) {
				t.Fatalf("decrypt with overwrite: %v, want %v", err, tc.err)
			}
			requireContent(t, p.dst, "existing")
			requireContent(t, in, string(tc.data))
			requireClean(t, p)
		})
	}
}
