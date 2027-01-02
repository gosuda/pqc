package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

var repository = filepath.Join("..", "..", "..")

func TestCorpusDigest(t *testing.T) {
	if got := corpusDigest(repository); got != expectedDigest {
		t.Fatalf("corpus digest = %s, want %s", got, expectedDigest)
	}
}

func TestCorpusRejectsReplacedArchive(t *testing.T) {
	const name = "x509key/testdata/rfc_examples.json"
	root := t.TempDir()
	data, err := os.ReadFile(filepath.Join(repository, name))
	if err != nil {
		t.Fatal(err)
	}
	// Change a digit without changing the file length or invalidating JSON.
	i := strings.Index(string(data), `"rfc": 9881`)
	if i < 0 {
		t.Fatal("no RFC example to modify")
	}
	data[i+len(`"rfc": 988`)] = '2'
	path := filepath.Join(root, name)
	if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, data, 0o600); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if got, ok := recover().(mismatch); !ok || !strings.Contains(string(got), name+": archive SHA-256 differs") {
			t.Fatalf("expected changed archive to fail before decode, got %q", got)
		}
	}()
	_ = corpusDigest(root)
}
