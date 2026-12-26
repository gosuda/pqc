package keccak

import (
	"bytes"
	"crypto/sha3"
	"testing"
)

func TestKeccakMatchesStdlib(t *testing.T) {
	msg := []byte("gosuda.pqc.conservative.keccak.stdlib.parity.test.vector.0123456789abcdef")

	h256 := NewSHA3256()
	h256.Write(msg)
	var got256 [32]byte
	h256.Read(got256[:])
	want256 := sha3.Sum256(msg)
	if got256 != want256 {
		t.Fatalf("SHA3-256 mismatch:\ngot:  %x\nwant: %x", got256, want256)
	}

	h512 := NewSHA3512()
	h512.Write(msg)
	var got512 [64]byte
	h512.Read(got512[:])
	want512 := sha3.Sum512(msg)
	if got512 != want512 {
		t.Fatalf("SHA3-512 mismatch:\ngot:  %x\nwant: %x", got512, want512)
	}

	x128 := NewSHAKE128()
	x128.Write(msg)
	got128 := make([]byte, 512)
	x128.Read(got128)
	s128 := sha3.NewSHAKE128()
	_, _ = s128.Write(msg)
	want128 := make([]byte, 512)
	_, _ = s128.Read(want128)
	if !bytes.Equal(got128, want128) {
		t.Fatal("SHAKE128 mismatch vs crypto/sha3")
	}

	x256 := NewSHAKE256()
	x256.Write(msg)
	gotX256 := make([]byte, 512)
	x256.Read(gotX256)
	s256 := sha3.NewSHAKE256()
	_, _ = s256.Write(msg)
	wantX256 := make([]byte, 512)
	_, _ = s256.Read(wantX256)
	if !bytes.Equal(gotX256, wantX256) {
		t.Fatal("SHAKE256 mismatch vs crypto/sha3")
	}
}
