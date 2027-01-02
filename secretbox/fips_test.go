package secretbox_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	for _, s := range []secretbox.Suite{secretbox.NIST(), secretbox.Alternative()} {
		t.Run(s.Name(), func(t *testing.T) {
			parsed := roundTripFIPSKey(t, s)
			defer parsed.Destroy()
			verifyFIPSSupport(t, s, parsed)

			if _, err := parsed.AppendSeal(nil, []byte("plaintext"), nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("AppendSeal: got %v, want ErrUnsupportedSuite", err)
			}
			badHeader := []byte{0xff, 0xff}
			if _, err := parsed.AppendOpen(nil, badHeader, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("AppendOpen with malformed header: got %v, want ErrUnsupportedSuite", err)
			}
			var dst bytes.Buffer
			if _, err := parsed.NewWriter(&dst, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || dst.Len() != 0 {
				t.Fatalf("NewWriter: wrote %d bytes, got %v, want ErrUnsupportedSuite and no writes", dst.Len(), err)
			}
			src := bytes.NewReader(badHeader)
			if _, err := parsed.NewReader(src, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) || src.Len() != len(badHeader) {
				t.Fatalf("NewReader: read %d bytes, got %v, want ErrUnsupportedSuite and no reads", len(badHeader)-src.Len(), err)
			}
		})
	}

	t.Run("deterministic", func(t *testing.T) {
		var raw [secretbox.KeySize]byte
		k, err := secretbox.ImportDeterministicKey(raw[:])
		if err != nil {
			t.Fatal(err)
		}
		defer k.Destroy()
		msg, aad := []byte("plaintext"), []byte("context")
		ct, err := k.Seal(msg, aad)
		if err != nil {
			t.Fatal(err)
		}
		got, err := k.Open(ct, aad)
		if err != nil || !bytes.Equal(got, msg) {
			t.Fatalf("Open: got %q, %v, want %q", got, err, msg)
		}
	})
}

func verifyFIPSSupport(t *testing.T, s secretbox.Suite, k *secretbox.Key) {
	t.Helper()
	for _, op := range []pqc.Operation{pqc.OpGenerateKey, pqc.OpImportRaw, pqc.OpParseKey} {
		if decision := s.Support(op); !decision.Allowed || decision.Reason != nil || decision.Backend == pqc.BackendUnknown {
			t.Errorf("suite Support(%d) = %+v, want allowed", op, decision)
		}
	}
	for _, op := range []pqc.Operation{pqc.OpSeal, pqc.OpOpen, pqc.OpNewWriter, pqc.OpNewReader} {
		for _, decision := range []pqc.OperationSupport{s.Support(op), k.Support(op)} {
			if decision.Allowed || !errors.Is(decision.Reason, pqc.ErrUnsupportedSuite) {
				t.Errorf("Support(%d) = %+v, want ErrUnsupportedSuite", op, decision)
			}
		}
	}
}

func roundTripFIPSKey(t *testing.T, s secretbox.Suite) *secretbox.Key {
	t.Helper()
	k, err := s.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer k.Destroy()
	encoded, err := k.ExportBinary()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(encoded)
	parsed, err := s.ParseKey(encoded)
	if err != nil {
		t.Fatal(err)
	}
	return parsed
}
