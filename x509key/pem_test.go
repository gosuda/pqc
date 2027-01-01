package x509key_test

import (
	"bytes"
	"encoding/pem"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/x509key"
)

func TestPEMRejectsNonzeroPadBits(t *testing.T) {
	xsk, err := x448.ImportSeed(make([]byte, x448.SeedSize))
	if err != nil {
		t.Fatal(err)
	}
	defer xsk.Destroy()
	x := x509key.X448()
	public, err := x.MarshalPublicPEM(xsk.PublicKey())
	if err != nil {
		t.Fatal(err)
	}
	checkPEMPadBits(t, public, 1, x.ParsePublicPEM)

	esk, err := ed448.ImportSeed(make([]byte, ed448.SeedSize))
	if err != nil {
		t.Fatal(err)
	}
	defer esk.Destroy()
	e := x509key.Ed448()
	private, err := e.MarshalPrivatePEM(esk)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(private)
	checkPEMPadBits(t, private, 2, e.ParsePrivatePEM)
}

func checkPEMPadBits[K any](t *testing.T, text []byte, pads int, parse func([]byte) (K, error)) {
	t.Helper()
	bad := bytes.Clone(text)
	defer pqc.ClearBytes(bad)
	i := bytes.LastIndexByte(bad, '=')
	if i < pads || bytes.Count(bad, []byte{'='}) != pads {
		t.Fatal("PEM fixture does not have the expected padding")
	}
	bad[i-pads]++ // Modify only the low bit of the last base64 digit.
	a, _ := pem.Decode(text)
	b, _ := pem.Decode(bad)
	if a == nil || b == nil || !bytes.Equal(a.Bytes, b.Bytes) {
		t.Fatal("PEM mutation must leave the decoded DER unchanged")
	}
	defer pqc.ClearBytes(a.Bytes)
	defer pqc.ClearBytes(b.Bytes)
	if _, err := parse(bad); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Errorf("nonzero PEM padding bits: %v", err)
	}
}
