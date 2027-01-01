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
	t.Run("External", testFIPSExternalStage)
}

type authExternalStage struct{ pqc.KEM }

func (authExternalStage) Support(pqc.Operation) pqc.OperationSupport {
	return pqc.OperationSupport{Allowed: true, Backend: pqc.BackendLocal}
}

func testFIPSExternalStage(t *testing.T) {
	t.Helper()
	s, err := authbox.NewCascadedSuite(authbox.Default().ID(), authExternalStage{mlkem.MLKEM1024()})
	if err != nil {
		t.Fatal(err)
	}
	for _, op := range []pqc.Operation{pqc.OpGenerateKey, pqc.OpParseKey, pqc.OpSeal, pqc.OpOpen, pqc.OpNewWriter, pqc.OpNewReader} {
		if support := s.Support(op); support.Allowed || !errors.Is(support.Reason, pqc.ErrPolicyViolation) {
			t.Fatalf("external provider reporting local support: op %d = %+v", op, support)
		}
	}
	if _, err := s.GenerateRecipientKey(); !errors.Is(err, pqc.ErrPolicyViolation) {
		t.Fatalf("external provider recipient key generation: %v", err)
	}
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
	encoded, err := recip.ExportBinary()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(encoded)
	parsed, err := s.ParseRecipientPrivateKey(encoded)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()

	checkFIPSAuthSupport(t, s, sender, parsed)
	testFIPSSingleShot(t, sender, parsed)
	testFIPSStream(t, sender, parsed)
	testFIPSDestroyedKeys(t, sender, parsed)
}

func checkFIPSAuthSupport(t *testing.T, s authbox.Suite, sender *authbox.SigningKey, recip *authbox.RecipientPrivateKey) {
	t.Helper()
	for _, result := range []pqc.OperationSupport{
		s.Support(pqc.OpSeal), s.Support(pqc.OpNewWriter),
		sender.Support(pqc.OpSeal), sender.Support(pqc.OpNewWriter),
		recip.Support(pqc.OpOpen), recip.Support(pqc.OpNewReader),
	} {
		if result.Allowed || !errors.Is(result.Reason, pqc.ErrUnsupportedSuite) {
			t.Fatalf("strict XAES policy reported %+v", result)
		}
	}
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
	if _, err := sender.NewWriterToWithConfig(&dst, pk, nil, authbox.WriterConfig{ChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || dst.Len() != 0 {
		t.Fatalf("NewWriterToWithConfig with invalid chunk size: wrote %d bytes, got %v, want ErrInvalidInput and no writes", dst.Len(), err)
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
