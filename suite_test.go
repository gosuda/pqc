package pqc_test

import (
	"testing"

	"gosuda.org/pqc"
)

func TestSuiteTableInvariants(t *testing.T) {
	specs := pqc.AllSuiteSpecs()
	if len(specs) != 19 {
		t.Fatalf("AllSuiteSpecs count = %d, want 19", len(specs))
	}
	seen := make(map[pqc.SuiteID]bool, len(specs))
	for _, s := range specs {
		if seen[s.ID] {
			t.Fatalf("duplicate SuiteID %#04x", uint16(s.ID))
		}
		seen[s.ID] = true
		verifySuiteSpecInvariants(t, s)
	}
}

func verifySuiteSpecInvariants(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	got, ok := pqc.LookupSuiteSpec(s.ID)
	if !ok || got != s {
		t.Fatalf("LookupSuiteSpec(%#04x) mismatch", uint16(s.ID))
	}
	verifySuiteFlagsAndSizes(t, s)
}

func verifySuiteFlagsAndSizes(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	isProvisionalID := s.ID >= 0x8000 && s.ID <= 0x8FFF
	hasProvisionalFlag := s.RequiredFlags&pqc.FlagProvisionalSpec != 0
	if isProvisionalID != hasProvisionalFlag {
		t.Fatalf("SuiteID %#04x provisional flag mismatch", uint16(s.ID))
	}
	if s.TagSize != 32 && s.TagSize != 48 {
		t.Fatalf("SuiteID %#04x unexpected tag size %d", uint16(s.ID), s.TagSize)
	}
	verifySuiteKindAndSymKey(t, s)
}

func verifySuiteKindAndSymKey(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	if !s.SupportsKind(s.SingleKind) || s.SupportsKind(0) {
		t.Fatalf("SuiteID %#04x kind support invariant failed", uint16(s.ID))
	}
	if (s.SingleKind == pqc.KindSecretBox || s.SingleKind == pqc.KindAuthBoxPSK) && s.SymKeySize != 32 {
		t.Fatalf("SuiteID %#04x expected SymKeySize 32, got %d", uint16(s.ID), s.SymKeySize)
	}
}

func TestKeyKindsAndSentinelErrors(t *testing.T) {
	kinds := []pqc.KeyKind{
		pqc.KeyKindSealPK, pqc.KeyKindSealSK, pqc.KeyKindAuthVK, pqc.KeyKindAuthSK,
		pqc.KeyKindSymKey, pqc.KeyKindAuthRecipPK, pqc.KeyKindAuthRecipSK,
		pqc.KeyKindAuthPSK, pqc.KeyKindAuthPSKRecipPK, pqc.KeyKindAuthPSKRecipSK,
	}
	for i, k := range kinds {
		if int(k) != i+1 {
			t.Fatalf("KeyKind[%d] = %#02x, want %#02x", i, uint8(k), i+1)
		}
	}
	errs := []error{
		pqc.ErrInvalidKey, pqc.ErrKeyDestroyed, pqc.ErrOpenFailed,
		pqc.ErrTruncatedStream, pqc.ErrInvalidCiphertext, pqc.ErrInvalidSignature,
		pqc.ErrInvalidInput, pqc.ErrContextTooLong, pqc.ErrStateExhausted,
		pqc.ErrStateExists, pqc.ErrStateNotFound, pqc.ErrSuiteMismatch,
		pqc.ErrUnsupportedSuite, pqc.ErrShortBuffer, pqc.ErrUnsupportedHash,
		pqc.ErrMessageTooLarge, pqc.ErrTrailingData,
	}
	seen := make(map[error]bool, len(errs))
	for _, e := range errs {
		if e == nil || e.Error() == "" || seen[e] {
			t.Fatalf("invalid or duplicate sentinel error: %v", e)
		}
		seen[e] = true
	}
}
