package pqc_test

import (
	"crypto"
	"errors"
	"strings"
	"testing"

	"gosuda.org/pqc"
)

func TestPreHashDigestSizesAndMapping(t *testing.T) {
	cases := []struct {
		h    crypto.Hash
		ph   pqc.PreHash
		size int
	}{
		{0, pqc.PreHashNone, 0},
		{crypto.SHA224, pqc.PreHashSHA224, 28},
		{crypto.SHA256, pqc.PreHashSHA256, 32},
		{crypto.SHA384, pqc.PreHashSHA384, 48},
		{crypto.SHA512, pqc.PreHashSHA512, 64},
		{crypto.SHA512_224, pqc.PreHashSHA512_224, 28},
		{crypto.SHA512_256, pqc.PreHashSHA512_256, 32},
		{crypto.SHA3_224, pqc.PreHashSHA3_224, 28},
		{crypto.SHA3_256, pqc.PreHashSHA3_256, 32},
		{crypto.SHA3_384, pqc.PreHashSHA3_384, 48},
		{crypto.SHA3_512, pqc.PreHashSHA3_512, 64},
	}
	for _, tc := range cases {
		got, err := pqc.PreHashFromCryptoHash(tc.h)
		if err != nil || got != tc.ph || got.DigestSize() != tc.size {
			t.Fatalf("PreHashFromCryptoHash(%v) = (%v, %v) size=%d", tc.h, got, err, got.DigestSize())
		}
	}
	if pqc.PreHashSHAKE128.DigestSize() != 32 || pqc.PreHashSHAKE256.DigestSize() != 64 {
		t.Fatal("SHAKE prehash digest sizes mismatch")
	}
	if pqc.PreHash(255).DigestSize() != 0 {
		t.Fatal("unknown PreHash must have DigestSize 0")
	}
}

func TestSignOptionsValidCases(t *testing.T) {
	cases := []struct {
		name     string
		opts     *pqc.SignOptions
		wantPH   pqc.PreHash
		wantHash crypto.Hash
	}{
		{"nil", nil, pqc.PreHashNone, 0},
		{"max-ctx", &pqc.SignOptions{Context: strings.Repeat("a", pqc.MaxContextLength)}, pqc.PreHashNone, 0},
		{"sha3-512", &pqc.SignOptions{Hash: crypto.SHA3_512}, pqc.PreHashSHA3_512, crypto.SHA3_512},
		{"shake256", &pqc.SignOptions{PreHash: pqc.PreHashSHAKE256}, pqc.PreHashSHAKE256, 0},
		{"ext-mu", &pqc.SignOptions{ExternalMu: true}, pqc.PreHashNone, 0},
	}
	for _, tc := range cases {
		ph, err := tc.opts.Validate()
		if err != nil || ph != tc.wantPH || tc.opts.HashFunc() != tc.wantHash {
			t.Fatalf("%s failed: (%v, %v, hash=%v)", tc.name, ph, err, tc.opts.HashFunc())
		}
	}
}

func TestSignOptionsRejections(t *testing.T) {
	cases := []struct {
		name string
		opts *pqc.SignOptions
		want error
	}{
		{"ctx-too-long", &pqc.SignOptions{Context: strings.Repeat("x", 256)}, pqc.ErrContextTooLong},
		{"hash-and-prehash", &pqc.SignOptions{Hash: crypto.SHA256, PreHash: pqc.PreHashSHA256}, pqc.ErrInvalidInput},
		{"extmu-with-hash", &pqc.SignOptions{ExternalMu: true, Hash: crypto.SHA256}, pqc.ErrInvalidInput},
		{"extmu-with-prehash", &pqc.SignOptions{ExternalMu: true, PreHash: pqc.PreHashSHAKE128}, pqc.ErrInvalidInput},
		{"extmu-with-ctx", &pqc.SignOptions{ExternalMu: true, Context: "domain"}, pqc.ErrInvalidInput},
		{"unsupported-hash", &pqc.SignOptions{Hash: crypto.MD5}, pqc.ErrUnsupportedHash},
		{"unknown-prehash", &pqc.SignOptions{PreHash: pqc.PreHash(255)}, pqc.ErrUnsupportedHash},
	}
	for _, tc := range cases {
		if _, err := tc.opts.Validate(); !errors.Is(err, tc.want) {
			t.Fatalf("%s: got %v, want %v", tc.name, err, tc.want)
		}
	}
}
