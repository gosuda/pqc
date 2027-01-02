//go:build (linux && !android) || (darwin && !ios && cgo)

package pqcfile

import (
	"errors"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

const original = "source bytes"

var errInjected = errors.New("injected failure")

type callbacks struct {
	run func(io.Writer, io.Reader, []byte) error
}

func (c callbacks) EncryptTo(w io.Writer, r io.Reader, aad []byte) error { return c.run(w, r, aad) }
func (c callbacks) DecryptTo(w io.Writer, r io.Reader, aad []byte) error { return c.run(w, r, aad) }

func copyStream(w io.Writer, r io.Reader, _ []byte) error {
	_, err := io.Copy(w, r)
	return err
}

func pathsForTest(t *testing.T) paths {
	t.Helper()
	dir := t.TempDir()
	p := paths{src: filepath.Join(dir, "src"), dst: filepath.Join(dir, "dst")}
	writeFile(t, p.src, original)
	return p
}

func writeFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
}

func requireContent(t *testing.T, path, content string) {
	t.Helper()
	got, err := os.ReadFile(path)
	if err != nil || string(got) != content {
		t.Fatalf("read %s = %q, %v; want %q", filepath.Base(path), got, err, content)
	}
}

func requireAbsent(t *testing.T, path string) {
	t.Helper()
	if _, err := os.Lstat(path); !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("destination is not absent: %v", err)
	}
}

func stageEntries(t *testing.T, dst string) []fs.DirEntry {
	t.Helper()
	entries, err := os.ReadDir(filepath.Dir(dst))
	if err != nil {
		t.Fatal(err)
	}
	var stages []fs.DirEntry
	for _, entry := range entries {
		if strings.HasPrefix(entry.Name(), tempPrefix) {
			stages = append(stages, entry)
		}
	}
	return stages
}

func requireClean(t *testing.T, p paths) {
	t.Helper()
	requireContent(t, p.src, original)
	if stages := stageEntries(t, p.dst); len(stages) != 0 {
		t.Fatalf("temporary files remain: %v", stages)
	}
}

func TestDefaultAndReplacement(t *testing.T) {
	p := pathsForTest(t)
	h := callbacks{copyStream}
	writeFile(t, p.dst, "existing")
	for _, err := range []error{
		Encrypt(h, p.dst, p.src, nil),
		DecryptWithConfig(h, p.dst, p.src, nil, Config{}),
	} {
		if !errors.Is(err, fs.ErrExist) {
			t.Fatalf("existing destination: %v", err)
		}
	}
	requireContent(t, p.dst, "existing")
	if err := EncryptWithConfig(h, p.dst, p.src, nil, Config{Overwrite: true}); err != nil {
		t.Fatal(err)
	}
	requireContent(t, p.dst, original)
	requireClean(t, p)
}

func TestSourceAliases(t *testing.T) {
	p := pathsForTest(t)
	hardlink := p.dst + "-hardlink"
	if err := os.Link(p.src, hardlink); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Base(p.src), p.dst); err != nil {
		t.Fatal(err)
	}
	for _, dst := range []string{p.src, hardlink, p.dst} {
		for _, overwrite := range []bool{false, true} {
			err := DecryptWithConfig(callbacks{copyStream}, dst, p.src, nil, Config{Overwrite: overwrite})
			if !errors.Is(err, fs.ErrInvalid) {
				t.Fatalf("%s, overwrite %t: %v", filepath.Base(dst), overwrite, err)
			}
			requireContent(t, dst, original)
		}
	}
	requireClean(t, p)
}

func TestAliasInstalledDuringHandler(t *testing.T) {
	p := pathsForTest(t)
	h := callbacks{func(w io.Writer, r io.Reader, aad []byte) error {
		if err := copyStream(w, r, aad); err != nil {
			return err
		}
		return os.Link(p.src, p.dst)
	}}
	if err := EncryptWithConfig(h, p.dst, p.src, nil, Config{Overwrite: true}); !errors.Is(err, fs.ErrInvalid) {
		t.Fatalf("new hard link to source: %v", err)
	}
	src, err := os.Stat(p.src)
	if err != nil {
		t.Fatal(err)
	}
	dst, err := os.Stat(p.dst)
	if err != nil || !os.SameFile(src, dst) {
		t.Fatalf("source hard link was replaced: %v", err)
	}
	requireClean(t, p)
}

func TestDanglingSymlink(t *testing.T) {
	p := pathsForTest(t)
	missing := filepath.Join(filepath.Dir(p.dst), "missing")
	if err := os.Symlink(missing, p.dst); err != nil {
		t.Fatal(err)
	}
	h := callbacks{copyStream}
	if err := Encrypt(h, p.dst, p.src, nil); !errors.Is(err, fs.ErrExist) {
		t.Fatalf("dangling link exists: %v", err)
	}
	if err := EncryptWithConfig(h, p.dst, p.src, nil, Config{Overwrite: true}); err != nil {
		t.Fatal(err)
	}
	requireContent(t, p.dst, original)
	requireAbsent(t, missing)
	requireClean(t, p)
}

func TestPrivateStageAndBorrowedStreams(t *testing.T) {
	p := pathsForTest(t)
	writeFile(t, p.dst, "old destination")
	h := callbacks{func(w io.Writer, r io.Reader, aad []byte) error {
		if _, ok := w.(io.Closer); ok {
			t.Fatal("handler can close the output")
		}
		if _, ok := r.(io.Closer); ok {
			t.Fatal("handler can close the input")
		}
		if string(aad) != "external AAD" {
			t.Fatalf("handler AAD = %q", aad)
		}
		requirePrivateStage(t, p.dst)
		if err := copyStream(w, r, aad); err != nil {
			return err
		}
		requireContent(t, p.dst, "old destination")
		return errInjected
	}}
	err := DecryptWithConfig(h, p.dst, p.src, []byte("external AAD"), Config{Overwrite: true})
	if !errors.Is(err, errInjected) {
		t.Fatalf("handler error: %v", err)
	}
	requireContent(t, p.dst, "old destination")
	requireClean(t, p)
}

func requirePrivateStage(t *testing.T, dst string) {
	t.Helper()
	stages := stageEntries(t, dst)
	if len(stages) != 1 {
		t.Fatalf("want one stage, got %v", stages)
	}
	info, err := stages[0].Info()
	if err != nil {
		t.Fatal(err)
	}
	if !info.Mode().IsRegular() || info.Mode().Perm()&0o077 != 0 || info.Size() != 0 {
		t.Fatalf("stage before write: mode %v, size %d", info.Mode(), info.Size())
	}
}

func TestConcurrentNoClobber(t *testing.T) {
	p := pathsForTest(t)
	race := contenders{
		ready: make(chan struct{}, 2), publish: make(chan struct{}), results: make(chan publication, 2),
	}
	var workers sync.WaitGroup
	workers.Go(func() { race.encrypt(p, "first complete output") })
	workers.Go(func() { race.encrypt(p, "second complete output") })
	race.release(t, p.dst)
	workers.Wait()
	first, second := <-race.results, <-race.results
	if first.err != nil {
		first, second = second, first
	}
	if first.err != nil || !errors.Is(second.err, fs.ErrExist) {
		t.Fatalf("want one successful publication and one ErrExist; got %v and %v", first.err, second.err)
	}
	requireContent(t, p.dst, first.output)
	requireClean(t, p)
}

type publication struct {
	output string
	err    error
}

type contenders struct {
	ready, publish chan struct{}
	results        chan publication
}

func (c contenders) encrypt(p paths, output string) {
	h := callbacks{func(w io.Writer, _ io.Reader, _ []byte) error {
		_, err := io.WriteString(w, output)
		c.ready <- struct{}{}
		<-c.publish
		return err
	}}
	c.results <- publication{output, Encrypt(h, p.dst, p.src, nil)}
}

func (c contenders) release(t *testing.T, dst string) {
	t.Helper()
	defer close(c.publish)
	for range 2 {
		select {
		case <-c.ready:
		case result := <-c.results:
			t.Fatalf("one contender could not stage its output: %v", result.err)
		}
	}
	requireAbsent(t, dst)
}
