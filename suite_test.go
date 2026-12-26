package pqc_test

import (
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestSuiteTableInvariants(t *testing.T) {
	specs := pqc.AllSuiteSpecs()
	if len(specs) != 21 {
		t.Fatalf("AllSuiteSpecs count = %d, want 21", len(specs))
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
	if s.SingleKind != pqc.KindSecretBox {
		verifyCascadedSuiteMeta(t, s)
	}
}

func verifyCascadedSuiteMeta(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	if s.StageCount != 2 && s.StageCount != 3 {
		t.Fatalf("SuiteID %#04x unexpected StageCount %d", uint16(s.ID), s.StageCount)
	}
	if s.ClassicalKEM.PublicKeySize() == 0 || s.ClassicalKEM.SeedSize() == 0 {
		t.Fatalf("SuiteID %#04x invalid ClassicalKEM %v", uint16(s.ID), s.ClassicalKEM)
	}
}

func verifyInspectKey(t *testing.T) {
	t.Helper()
	var keyHdr [8]byte
	copy(keyHdr[:4], "GPQK")
	keyHdr[4] = pqc.WireVersion
	keyHdr[5] = uint8(pqc.KeyKindSealPK)
	binary.BigEndian.PutUint16(keyHdr[6:8], uint16(pqc.SuiteSealBoxX448MLKEM1024AEGIS256))

	ki, err := pqc.InspectKey(keyHdr[:])
	if err != nil {
		t.Fatalf("InspectKey valid failed: %v", err)
	}
	if ki.SuiteID != pqc.SuiteSealBoxX448MLKEM1024AEGIS256 || ki.KeyKind != pqc.KeyKindSealPK {
		t.Fatalf("InspectKey unexpected info: %+v", ki)
	}
	keyHdr[5] = uint8(pqc.KeyKindSymKey)
	if _, err := pqc.InspectKey(keyHdr[:]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("InspectKey mismatched kind = %v, want ErrInvalidKey", err)
	}
	binary.BigEndian.PutUint16(keyHdr[6:8], 0x9999)
	if _, err := pqc.InspectKey(keyHdr[:]); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("InspectKey unknown suite = %v, want ErrUnsupportedSuite", err)
	}
}

func TestInspectPacketAndKey(t *testing.T) {
	var pkt [9]byte
	copy(pkt[:4], "GPQC")
	pkt[4] = pqc.WireVersion
	pkt[5] = uint8(pqc.KindSealBox)
	binary.BigEndian.PutUint16(pkt[6:8], uint16(pqc.SuiteSealBoxX448MLKEM1024AEGIS256))
	pkt[8] = uint8(pqc.FlagNone)

	pi, err := pqc.InspectPacket(pkt[:])
	if err != nil {
		t.Fatalf("InspectPacket valid failed: %v", err)
	}
	if pi.SuiteID != pqc.SuiteSealBoxX448MLKEM1024AEGIS256 || pi.Kind != pqc.KindSealBox || pi.Spec.TagSize != 32 {
		t.Fatalf("InspectPacket unexpected info: %+v", pi)
	}
	if _, err := pqc.InspectPacket(pkt[:4]); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("InspectPacket short = %v, want ErrOpenFailed", err)
	}
	verifyInspectKey(t)
}

func TestClassicalKEMIDZeroValue(t *testing.T) {
	var zero pqc.ClassicalKEMID
	if zero.String() != "classical-kem-invalid" || zero.PublicKeySize() != 0 || zero.SeedSize() != 0 {
		t.Fatalf("zero ClassicalKEMID unexpected: %q %d %d", zero.String(), zero.PublicKeySize(), zero.SeedSize())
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
		pqc.ErrMessageTooLarge, pqc.ErrTrailingData, pqc.ErrNoSeed,
	}
	seen := make(map[error]bool, len(errs))
	for _, e := range errs {
		if e == nil || e.Error() == "" || seen[e] {
			t.Fatalf("invalid or duplicate sentinel error: %v", e)
		}
		seen[e] = true
	}
}
