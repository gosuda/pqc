package prehash_test

import (
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/prehash"
)

func TestAllPreHashOIDsAndSums(t *testing.T) {
	all := []struct {
		ph       pqc.PreHash
		lastByte byte
		wantLen  int
	}{
		{pqc.PreHashSHA224, 0x04, 28},
		{pqc.PreHashSHA256, 0x01, 32},
		{pqc.PreHashSHA384, 0x02, 48},
		{pqc.PreHashSHA512, 0x03, 64},
		{pqc.PreHashSHA512_224, 0x05, 28},
		{pqc.PreHashSHA512_256, 0x06, 32},
		{pqc.PreHashSHA3_224, 0x07, 28},
		{pqc.PreHashSHA3_256, 0x08, 32},
		{pqc.PreHashSHA3_384, 0x09, 48},
		{pqc.PreHashSHA3_512, 0x0A, 64},
		{pqc.PreHashSHAKE128, 0x0B, 32},
		{pqc.PreHashSHAKE256, 0x0C, 64},
	}
	var buf [64]byte
	for _, tc := range all {
		oid, err := prehash.OID(tc.ph)
		if err != nil || oid[0] != 0x06 || oid[1] != 0x09 || oid[10] != tc.lastByte {
			t.Fatalf("OID(%d) = (%x, %v), unexpected DER bytes", tc.ph, oid, err)
		}
		got, err := prehash.Sum(&buf, tc.ph, []byte("abc"))
		if err != nil || len(got) != tc.wantLen || len(got) != tc.ph.DigestSize() {
			t.Fatalf("Sum(%d) = (len=%d, %v), want len=%d", tc.ph, len(got), err, tc.wantLen)
		}
	}
}

func TestPreHashInvalidRejected(t *testing.T) {
	var buf [64]byte
	if _, err := prehash.OID(pqc.PreHashNone); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("OID(None) = %v, want ErrUnsupportedHash", err)
	}
	if _, err := prehash.Sum(&buf, pqc.PreHash(99), nil); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("Sum(99) = %v, want ErrUnsupportedHash", err)
	}
}
