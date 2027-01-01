//go:build (!linux && !darwin) || android || ios || (darwin && !cgo)

package pqcfile

import (
	"errors"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"testing"
)

type forbiddenEncryptor struct{ t *testing.T }

func (e forbiddenEncryptor) EncryptTo(io.Writer, io.Reader, []byte) error {
	e.t.Fatal("unsupported publication called the handler")
	return errors.ErrUnsupported
}

func TestUnsupportedPlatformDoesNotPublish(t *testing.T) {
	dir := t.TempDir()
	dst, src := filepath.Join(dir, "dst"), filepath.Join(dir, "src")
	if err := os.WriteFile(src, []byte("original"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, cfg := range []Config{{}, {Overwrite: true, Durable: true}} {
		if err := EncryptWithConfig(forbiddenEncryptor{t}, dst, src, nil, cfg); !errors.Is(err, errors.ErrUnsupported) {
			t.Fatalf("unsupported platform returned %v", err)
		}
		if _, err := os.Lstat(dst); !errors.Is(err, fs.ErrNotExist) {
			t.Fatalf("destination is not absent: %v", err)
		}
	}
}
