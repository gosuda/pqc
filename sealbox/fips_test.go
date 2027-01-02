package sealbox_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sealbox"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	s := sealbox.NIST()
	sk, err := s.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	encoded, err := sk.ExportBinary()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(encoded)
	parsed, err := s.ParsePrivateKey(encoded)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()
	psk, err := sealbox.GeneratePSK()
	if err != nil {
		t.Fatal(err)
	}
	defer psk.Destroy()

	testFIPSSupport(t, parsed, psk)
	testFIPSSingleShot(t, parsed, psk)
	testFIPSStreamWriters(t, parsed.PublicKey(), psk)
	testFIPSStreamReaders(t, parsed, psk)
	testFIPSDestroyedKeys(t, parsed, psk)
}

func testFIPSSupport(t *testing.T, sk *sealbox.PrivateKey, psk *sealbox.PSK) {
	t.Helper()
	for _, got := range []pqc.OperationSupport{
		sk.Suite().Support(pqc.OpGenerateKey),
		sk.Suite().Support(pqc.OpParseKey),
		sk.Support(pqc.OpExportBinary),
	} {
		if !got.Allowed || got.Reason != nil {
			t.Errorf("key operation denied: %+v", got)
		}
	}
	for _, got := range []pqc.OperationSupport{
		sk.PublicKey().Support(pqc.OpSeal),
		sk.Support(pqc.OpOpen),
		sk.PublicKey().WithPSK(psk).Support(pqc.OpNewWriter),
		sk.WithPSK(psk).Support(pqc.OpNewReader),
	} {
		if got.Allowed || !errors.Is(got.Reason, pqc.ErrUnsupportedSuite) {
			t.Errorf("envelope support = %+v, want denial with ErrUnsupportedSuite", got)
		}
	}
}

func testFIPSSingleShot(t *testing.T, parsed *sealbox.PrivateKey, psk *sealbox.PSK) {
	t.Helper()
	pk := parsed.PublicKey()
	// The output would reuse the plaintext buffer, normally an invalid append.
	spec := parsed.Suite().Spec()
	buf := make([]byte, 1, 1+2+spec.EncOrSaltSize+spec.TagSize)
	if _, err := pk.AppendSeal(buf[:0], buf, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("AppendSeal with overlapping plaintext: got %v, want ErrUnsupportedSuite", err)
	}
	badHeader := []byte{0xff, 0xff}
	if _, err := parsed.Open(badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("Open with malformed header: got %v, want ErrUnsupportedSuite", err)
	}
	if _, err := pk.SealWithPSK(psk, nil, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SealWithPSK: got %v, want ErrUnsupportedSuite", err)
	}
	if _, err := parsed.OpenWithPSK(psk, badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("OpenWithPSK with malformed header: got %v, want ErrUnsupportedSuite", err)
	}
}

func testFIPSStreamWriters(t *testing.T, pk *sealbox.PublicKey, psk *sealbox.PSK) {
	t.Helper()
	var dst bytes.Buffer
	if _, err := pk.NewWriter(&dst, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || dst.Len() != 0 {
		t.Fatalf("NewWriter: wrote %d bytes, got %v, want ErrUnsupportedSuite and no writes", dst.Len(), err)
	}
	if _, err := pk.NewWriterWithPSK(&dst, psk, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || dst.Len() != 0 {
		t.Fatalf("NewWriterWithPSK: wrote %d bytes, got %v, want ErrUnsupportedSuite and no writes", dst.Len(), err)
	}
	if _, err := pk.NewWriterWithConfig(&dst, nil, sealbox.WriterConfig{ChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
		t.Fatalf("NewWriterWithConfig with invalid chunk size: wrote %d bytes, got %v, want ErrInvalidInput and no writes", dst.Len(), err)
	}
}

func testFIPSStreamReaders(t *testing.T, parsed *sealbox.PrivateKey, psk *sealbox.PSK) {
	t.Helper()
	badHeader := []byte{0xff, 0xff}
	src := bytes.NewReader(badHeader)
	if _, err := parsed.NewReader(src, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || src.Len() != len(badHeader) {
		t.Fatalf("NewReader: read %d bytes, got %v, want ErrUnsupportedSuite and no reads", len(badHeader)-src.Len(), err)
	}
	if _, err := parsed.NewReaderWithPSK(src, psk, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || src.Len() != len(badHeader) {
		t.Fatalf("NewReaderWithPSK: read %d bytes, got %v, want ErrUnsupportedSuite and no reads", len(badHeader)-src.Len(), err)
	}
}

func testFIPSDestroyedKeys(t *testing.T, parsed *sealbox.PrivateKey, psk *sealbox.PSK) {
	t.Helper()
	badHeader := []byte{0xff, 0xff}
	psk.Destroy()
	if _, err := parsed.OpenWithPSK(psk, badHeader, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("OpenWithPSK with destroyed PSK: got %v, want ErrKeyDestroyed", err)
	}
	parsed.Destroy()
	if _, err := parsed.Open(badHeader, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Open with destroyed key: got %v, want ErrKeyDestroyed", err)
	}
}
