package secretbox_test

import (
	"bytes"
	"encoding"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

type importedKey interface {
	Destroy()
	ExportRaw() ([]byte, error)
	ExportBinary() ([]byte, error)
}

func TestRawAndWireKeyOwnership(t *testing.T) {
	t.Run("randomized", func(t *testing.T) {
		raw, want := rawKeyFixture()
		key, err := secretbox.Default().ImportKey(raw)
		if err != nil {
			t.Fatal(err)
		}
		clear(raw)
		verifyExportedKey(t, key, want, 0x11)
		encoded := append([]byte{0x31, 0x11}, want...)
		parsed, err := secretbox.ParseKey(encoded)
		if err != nil {
			t.Fatal(err)
		}
		clear(encoded)
		verifyExportedKey(t, parsed, want, 0x11)
		if _, err := secretbox.ParseKey(append([]byte{0x31, 0x12}, want...)); !errors.Is(err, pqc.ErrSuiteMismatch) {
			t.Fatalf("default ParseKey accepted another suite: %v", err)
		}
	})
	t.Run("deterministic", func(t *testing.T) {
		raw, want := rawKeyFixture()
		key, err := secretbox.ImportDeterministicKey(raw)
		if err != nil {
			t.Fatal(err)
		}
		clear(raw)
		verifyExportedKey(t, key, want, 0x1a)
		encoded := append([]byte{0x31, 0x1a}, want...)
		parsed, err := secretbox.ParseDeterministicKey(encoded)
		if err != nil {
			t.Fatal(err)
		}
		clear(encoded)
		verifyExportedKey(t, parsed, want, 0x1a)
	})
}

func rawKeyFixture() (raw, want []byte) {
	raw = make([]byte, secretbox.KeySize)
	for i := range raw {
		raw[i] = byte(i)
	}
	raw[16] = 0
	return raw, bytes.Clone(raw)
}

func verifyExportedKey(t *testing.T, key importedKey, want []byte, suite byte) {
	t.Helper()
	defer key.Destroy()
	raw, err := key.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(raw)
	encoded, err := key.ExportBinary()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(encoded)
	key.Destroy()
	if !bytes.Equal(raw, want) || !bytes.Equal(encoded, append([]byte{0x31, suite}, want...)) {
		t.Fatal("exported key changed after input mutation or Destroy")
	}
}

func TestSecretKeysHaveNoAutomaticBinaryExport(t *testing.T) {
	for _, value := range []any{secretbox.Key{}, &secretbox.Key{}, secretbox.DeterministicKey{}, &secretbox.DeterministicKey{}} {
		if _, ok := value.(encoding.BinaryMarshaler); ok {
			t.Errorf("%T implements encoding.BinaryMarshaler", value)
		}
		if _, ok := value.(encoding.BinaryAppender); ok {
			t.Errorf("%T implements encoding.BinaryAppender", value)
		}
	}
}

func TestRawAndWireKeyLengths(t *testing.T) {
	for _, size := range []int{secretbox.KeySize - 1, secretbox.KeySize + 1} {
		raw := make([]byte, size)
		if _, err := secretbox.Default().ImportKey(raw); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("ImportKey with %d bytes: %v", size, err)
		}
		if _, err := secretbox.ImportDeterministicKey(raw); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("ImportDeterministicKey with %d bytes: %v", size, err)
		}
		if _, err := secretbox.ParseKey(append([]byte{0x31, 0x11}, raw...)); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("ParseKey with %d payload bytes: %v", size, err)
		}
		if _, err := secretbox.ParseDeterministicKey(append([]byte{0x31, 0x1a}, raw...)); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("ParseDeterministicKey with %d payload bytes: %v", size, err)
		}
	}
}
