//go:build (linux && !android) || (darwin && !ios && cgo)

package pqcfile

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"testing"

	"golang.org/x/sys/unix"
)

func TestNilHandlersPrecedeFilesystemAccess(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "missing-parent")
	dst, src := filepath.Join(dir, "dst"), filepath.Join(dir, "src")
	var typedNil *callbacks
	for _, err := range []error{
		Encrypt(nil, dst, src, nil), Encrypt(typedNil, dst, src, nil),
		Decrypt(nil, dst, src, nil), Decrypt(typedNil, dst, src, nil),
	} {
		if !errors.Is(err, fs.ErrInvalid) {
			t.Fatalf("nil handler must be rejected before opening the missing parent: %v", err)
		}
	}
}

func TestMissingSource(t *testing.T) {
	p := pathsForTest(t)
	writeFile(t, p.dst, "existing")
	err := EncryptWithConfig(callbacks{copyStream}, p.dst, p.src+"-missing", nil, Config{Overwrite: true})
	if !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("missing source: %v", err)
	}
	requireContent(t, p.dst, "existing")
	requireClean(t, p)
}

func TestNonRegularSource(t *testing.T) {
	p := pathsForTest(t)
	dir := filepath.Dir(p.src)
	fifo := filepath.Join(dir, "fifo")
	if err := unix.Mkfifo(fifo, 0o600); err != nil {
		t.Fatal(err)
	}
	for _, src := range []string{dir, fifo} {
		if err := Encrypt(callbacks{copyStream}, p.dst, src, nil); !errors.Is(err, fs.ErrInvalid) {
			t.Fatalf("non-regular source %s: %v", filepath.Base(src), err)
		}
		requireAbsent(t, p.dst)
	}
	requireClean(t, p)
}

func TestInvalidDestinationNames(t *testing.T) {
	p := pathsForTest(t)
	sep := string(os.PathSeparator)
	for _, dst := range []string{"", p.dst + sep, p.src + sep + ".", p.src + sep + ".."} {
		if err := Encrypt(callbacks{copyStream}, dst, p.src, nil); !errors.Is(err, fs.ErrInvalid) {
			t.Fatalf("invalid destination %q: %v", dst, err)
		}
	}
	requireAbsent(t, p.dst)
	requireClean(t, p)
}

func TestDestinationDirectory(t *testing.T) {
	p := pathsForTest(t)
	if err := os.Mkdir(p.dst, 0o700); err != nil {
		t.Fatal(err)
	}
	marker := filepath.Join(p.dst, "existing")
	writeFile(t, marker, "directory contents")
	if err := Encrypt(callbacks{copyStream}, p.dst, p.src, nil); !errors.Is(err, fs.ErrExist) {
		t.Fatalf("already exists: %v", err)
	}
	if err := EncryptWithConfig(callbacks{copyStream}, p.dst, p.src, nil, Config{Overwrite: true}); !errors.Is(err, fs.ErrInvalid) {
		t.Fatalf("directory cannot be replaced: %v", err)
	}
	requireContent(t, marker, "directory contents")
	requireClean(t, p)
}

func TestOverwriteSymlinkToDirectory(t *testing.T) {
	p := pathsForTest(t)
	target := filepath.Dir(p.src)
	if err := os.Symlink(target, p.dst); err != nil {
		t.Fatal(err)
	}
	if err := EncryptWithConfig(callbacks{copyStream}, p.dst, p.src, nil, Config{Overwrite: true}); err != nil {
		t.Fatal(err)
	}
	requireContent(t, p.dst, original)
	requireClean(t, p)
}
