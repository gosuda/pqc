package authbox_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/kem/mlkem"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	hybrid, err := authbox.NewCascadedSuite(pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, mlkem.MLKEM1024())
	if err != nil {
		t.Fatal(err)
	}
	t.Run("NIST", func(t *testing.T) { testFIPSAuthBox(t, authbox.NIST()) })
	t.Run("HybridAES", func(t *testing.T) { testFIPSAuthBox(t, hybrid) })
}

func testFIPSAuthBox(t *testing.T, s authbox.Suite) {
	t.Helper()
	sender, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	recip, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatal(err)
	}
	defer recip.Destroy()
	encoded, err := recip.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(encoded)
	parsed, err := s.UnmarshalRecipientPrivateKey(encoded)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()

	testFIPSSingleShot(t, sender, parsed)
	testFIPSStream(t, sender, parsed)
	testFIPSDestroyedKeys(t, sender, parsed)
}

func testFIPSSingleShot(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey) {
	t.Helper()
	if _, err := sender.SealTo(recip.PublicKey(), make([]byte, authbox.DefaultMaxMessageSize+1), nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SealTo with oversized plaintext: got %v, want ErrUnsupportedSuite", err)
	}
	badHeader := []byte{0xff, 0xff}
	if _, err := recip.OpenFrom(sender.VerifyKey(), badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("OpenFrom with malformed header: got %v, want ErrUnsupportedSuite", err)
	}
}

func testFIPSStream(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey) {
	t.Helper()
	pk := recip.PublicKey()
	var dst bytes.Buffer
	if _, err := sender.NewWriterTo(&dst, pk, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || dst.Len() != 0 {
		t.Fatalf("NewWriterTo: wrote %d bytes, got %v, want ErrUnsupportedSuite and no writes", dst.Len(), err)
	}
	if _, err := sender.NewWriterTo(&dst, pk, nil, authbox.WithChunkSize(0)); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
		t.Fatalf("NewWriterTo with invalid option: wrote %d bytes, got %v, want ErrInvalidInput and no writes", dst.Len(), err)
	}
	badHeader := []byte{0xff, 0xff}
	src := bytes.NewReader(badHeader)
	if _, err := recip.NewReaderFrom(src, sender.VerifyKey(), nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || src.Len() != len(badHeader) {
		t.Fatalf("NewReaderFrom: read %d bytes, got %v, want ErrUnsupportedSuite and no reads", len(badHeader)-src.Len(), err)
	}
}

func testFIPSDestroyedKeys(t *testing.T, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey) {
	t.Helper()
	pk := recip.PublicKey()
	recip.Destroy()
	if _, err := recip.OpenFrom(sender.VerifyKey(), []byte{0xff, 0xff}, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("OpenFrom with destroyed recipient: got %v, want ErrKeyDestroyed", err)
	}
	sender.Destroy()
	if _, err := sender.SealTo(pk, nil, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("SealTo with destroyed sender: got %v, want ErrKeyDestroyed", err)
	}
}
