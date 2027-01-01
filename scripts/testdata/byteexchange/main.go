// Command byteexchange reads public compatibility fixtures using the deployed
// APIs. Only exact, checked outputs contribute to its cross-platform digest.
package main

import (
	"bytes"
	"compress/gzip"
	"crypto/fips140"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"hash"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"strconv"

	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/suites"
)

type probe struct {
	root, scope string
	digest      hash.Hash
}

type mismatch string

const expectedDigest = "02a933237a3e43a7408b0da5f7dd3d209282a7e3d4163d684f81d2d42f981f72"

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: byteexchange <repository-root> <target-arch>")
		os.Exit(2)
	}
	defer func() {
		if v := recover(); v != nil {
			if err, ok := v.(mismatch); ok {
				fmt.Fprintln(os.Stderr, "byteexchange:", err)
				os.Exit(1)
			}
			panic(v)
		}
	}()
	arch := os.Args[2]
	bits := 64
	if arch == "386" {
		bits = 32
	}
	big := binary.NativeEndian.Uint16([]byte{1, 0}) == 256
	if runtime.GOOS != "linux" || runtime.GOARCH != arch || strconv.IntSize != bits || big != (arch == "s390x") {
		fmt.Fprintln(os.Stderr, "byteexchange: unexpected target, integer width or byte order")
		os.Exit(1)
	}
	got := corpusDigest(os.Args[1])
	if got != expectedDigest {
		fmt.Fprintln(os.Stderr, "byteexchange: cross-platform corpus differs from reference")
		os.Exit(1)
	}
	fmt.Println(got)
}

func corpusDigest(root string) string {
	p := probe{root: root, scope: "startup", digest: sha256.New()}
	p.require(!fips140.Enabled(), "the local codec corpus requires GODEBUG=fips140=off")
	p.record("protocol", []byte("pqc-byteexchange-v1"))
	b := registry.NewBuilder()
	p.check(b.AddBaseline())
	p.check(b.Add(suites.All()...))
	r := b.Build()
	p.derCorpus()
	p.boxCorpus(r)
	p.cascadeCorpus(r)
	return hex.EncodeToString(p.digest.Sum(nil))
}

func (p *probe) require(ok bool, format string, args ...any) {
	if !ok {
		panic(mismatch(p.scope + ": " + fmt.Sprintf(format, args...)))
	}
}

func (p *probe) check(err error) { p.require(err == nil, "%v", err) }

func checked[T any](value T, err error) result[T] { return result[T]{value, err} }

type result[T any] struct {
	value T
	err   error
}

func (r result[T]) get(p *probe) T {
	p.check(r.err)
	return r.value
}

func (p *probe) reject(got, want error) {
	p.require(errors.Is(got, want), "got error %v, want %v", got, want)
}

func (p *probe) equal(label string, got, want []byte) {
	p.require(bytes.Equal(got, want), "%s differs (got %d bytes, want %d)", label, len(got), len(want))
}

func (p *probe) exact(label string, got, want []byte) {
	p.equal(label, got, want)
	p.record(label, got)
}

func (p *probe) record(label string, data []byte) {
	for _, field := range [][]byte{[]byte(p.scope), []byte(label), data} {
		var size [8]byte
		binary.BigEndian.PutUint64(size[:], uint64(len(field)))
		_, _ = p.digest.Write(size[:])
		_, _ = p.digest.Write(field)
	}
}

type archive struct{ path, sha256 string }

func (p *probe) archiveData(src archive) []byte {
	p.scope = src.path
	// Report a repository-relative name, not the CI checkout's absolute path.
	raw, err := os.ReadFile(filepath.Join(p.root, src.path))
	p.require(err == nil, "could not read archive (%v)", errors.Unwrap(err))
	digest := sha256.Sum256(raw)
	p.require(hex.EncodeToString(digest[:]) == src.sha256, "archive SHA-256 differs")
	p.record("archive SHA-256", digest[:])
	return raw
}

func readArchive[T any](p *probe, src archive) T {
	var fixture T
	p.check(json.Unmarshal(p.archiveData(src), &fixture))
	return fixture
}

func readCompressed[T any](p *probe, src archive) T {
	var fixture T
	r := checked(gzip.NewReader(bytes.NewReader(p.archiveData(src)))).get(p)
	defer r.Close()
	p.check(json.Unmarshal(checked(io.ReadAll(r)).get(p), &fixture))
	return fixture
}
