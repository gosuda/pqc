package pqc_test

import (
	"errors"
	"slices"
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
	if s.ID>>4 != pqc.SuiteID(s.Family) || s.ID&15 == 0 {
		t.Fatalf("SuiteID %#04x inconsistent with family %d", uint16(s.ID), s.Family)
	}
	got, ok := pqc.LookupSuiteSpec(s.ID)
	if !ok || got != s {
		t.Fatalf("LookupSuiteSpec(%#04x) mismatch", uint16(s.ID))
	}
	verifySuiteSizes(t, s)
	verifySuiteModes(t, s)
	verifySuiteSecurity(t, s)
}

func verifySuiteSizes(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	if s.TagSize != 16 && s.TagSize != 32 && s.TagSize != 48 {
		t.Fatalf("SuiteID %#04x unexpected tag size %d", uint16(s.ID), s.TagSize)
	}
	if (s.Family == pqc.FamilySecretBox || s.Family == pqc.FamilyCascade) && s.SymKeySize != 32 {
		t.Fatalf("SuiteID %#04x expected SymKeySize 32, got %d", uint16(s.ID), s.SymKeySize)
	}
	if s.Family != pqc.FamilySecretBox {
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
	if s.KEMSKSize != 32 || s.KEMPKSize <= s.ClassicalKEM.PublicKeySize() {
		t.Fatalf("SuiteID %#04x invalid KEM sizes pk=%d sk=%d", uint16(s.ID), s.KEMPKSize, s.KEMSKSize)
	}
	if s.Family == pqc.FamilyAuthBox {
		verifyAuthBoxSigMeta(t, s)
	}
}

func verifyAuthBoxSigMeta(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	want := [4]int{0x12, 2649, 32, 4741}
	switch {
	case s.ID == 0x42:
		want = [4]int{0x03, 2592, 32, 4627}
	case s.ID == 0x44:
		want = [4]int{0x2B, 64, 96, 29792}
	case s.ID == 0x45:
		want = [4]int{0x25, 64, 96, 29792}
	}
	if got := [4]int{int(s.SigAlgID), s.SigPKSize, s.SigSKSize, s.SigSize}; got != want {
		t.Fatalf("SuiteID %#04x signature profile = %v, want %v", s.ID, got, want)
	}
}

func verifySuiteModes(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	for raw := range 16 {
		m := pqc.Mode(raw)
		got := s.SupportsMode(m)
		want := expectedModeSupport(s, m)
		if got != want {
			t.Fatalf("SuiteID %#04x SupportsMode(%#x) = %v, want %v", uint16(s.ID), raw, got, want)
		}
	}
}

func expectedModeSupport(s pqc.SuiteSpec, m pqc.Mode) bool {
	switch s.Family {
	case pqc.FamilySecretBox:
		if s.ID == pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
			return m == pqc.ModeSingle
		}
		return slices.Contains([]pqc.Mode{pqc.ModeSingle, pqc.ModeStream}, m)
	case pqc.FamilySealBox:
		return slices.Contains([]pqc.Mode{pqc.ModeSingle, pqc.ModeStream, pqc.ModeSinglePSK, pqc.ModeStreamPSK}, m)
	case pqc.FamilyAuthBox:
		return slices.Contains([]pqc.Mode{pqc.ModeSingle, pqc.ModeStream, pqc.ModeStreamDelegate}, m)
	case pqc.FamilyCascade:
		return slices.Contains([]pqc.Mode{pqc.ModeXX, pqc.ModeIK}, m)
	default:
		return false
	}
}

func verifySuiteSecurity(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	sec := s.Security
	wantIND := pqc.INDCCA3
	if s.ID == 0x1A {
		wantIND = pqc.INDNone
	}
	if !sec.ConstantTime || sec.IND != wantIND || sec.Reject != pqc.RejectExplicit || sec.SymmetricBits != 256 {
		t.Fatalf("SuiteID %#04x unexpected core Security fields: %+v", uint16(s.ID), sec)
	}
	verifySecurityImplications(t, s.ID, sec)
	verifySuiteStatusAndFamilyAttrs(t, s)
}

func verifySecurityImplications(t *testing.T, id pqc.SuiteID, sec pqc.Security) {
	t.Helper()
	if sec.Has(pqc.AttrSUFCMA) && !sec.Has(pqc.AttrEUFCMA) {
		t.Fatalf("SuiteID %#04x violates AttrSUFCMA => AttrEUFCMA", uint16(id))
	}
	if sec.Has(pqc.AttrMalBindKCT) && !sec.Has(pqc.AttrHonBindKCT) {
		t.Fatalf("SuiteID %#04x violates AttrMalBindKCT => AttrHonBindKCT", uint16(id))
	}
	if sec.Has(pqc.AttrCMT4) != (sec.CommitBits == 128) {
		t.Fatalf("SuiteID %#04x CommitBits=%d inconsistent with AttrCMT4", uint16(id), sec.CommitBits)
	}
}

func isProvisionalSuite(s pqc.SuiteSpec) bool {
	if s.Family == pqc.FamilyCascade {
		return true
	}
	return slices.Contains([]pqc.SuiteID{
		pqc.SuiteSealBoxX448MLKEM1024HQC5,
		pqc.SuiteSealBoxX448SNTRUP1277HQC5,
		pqc.SuiteAuthBoxSLHDSASHAKE256sX448MLKEM1024HQC5,
		pqc.SuiteAuthBoxSLHDSASHA2256sX448SNTRUP1277HQC5,
	}, s.ID)
}

func verifySuiteStatusAndFamilyAttrs(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	sec := s.Security
	wantStatus := pqc.StatusFinal
	if isProvisionalSuite(s) {
		wantStatus = pqc.StatusProvisional
	}
	if sec.Status != wantStatus {
		t.Fatalf("SuiteID %#04x status = %v, want %v", uint16(s.ID), sec.Status, wantStatus)
	}
	if s.ID == pqc.SuiteSecretBoxAES256GCMSIVDetCTX && !sec.Has(pqc.AttrMRAE|pqc.AttrDAE|pqc.AttrCMT4|pqc.AttrINTCTXT) {
		t.Fatalf("SuiteID 0x1A missing MRAE/DAE/CMT4/INTCTXT attrs: %+v", sec)
	}
	if s.Family == pqc.FamilyAuthBox {
		verifyAuthSecurity(t, s)
	}
}

func verifyAuthSecurity(t *testing.T, s pqc.SuiteSpec) {
	t.Helper()
	slh := s.ID == 0x44 || s.ID == 0x45
	if !s.Security.Has(pqc.AttrINTCTXT|pqc.AttrCMT4|pqc.AttrEUFCMA|pqc.AttrSUFCMA|pqc.AttrBUFF) ||
		s.Security.Has(pqc.AttrKCIResistant) == slh || (s.Security.Assumptions&pqc.AssumptionHash != 0) != slh {
		t.Fatalf("SuiteID %#04x incorrect authbox security: %+v", s.ID, s.Security)
	}
}

func TestInspectPacketValidAndErrors(t *testing.T) {
	validCases := []struct {
		hdr    [2]byte
		family pqc.Family
		mode   pqc.Mode
		suite  pqc.SuiteID
	}{
		{[2]byte{0x30, 0x11}, pqc.FamilySecretBox, pqc.ModeSingle, pqc.SuiteSecretBoxAEGIS256CMT},
		{[2]byte{0x31, 0x12}, pqc.FamilySecretBox, pqc.ModeStream, pqc.SuiteSecretBoxXAES256GCMCTX},
		{[2]byte{0x30, 0x21}, pqc.FamilyCascade, pqc.ModeXX, pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256},
		{[2]byte{0x33, 0x31}, pqc.FamilySealBox, pqc.ModeStreamPSK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256},
		{[2]byte{0x32, 0x42}, pqc.FamilyAuthBox, pqc.ModeStreamDelegate, pqc.SuiteAuthBoxMLDSA87P521MLKEM1024},
	}
	for _, tc := range validCases {
		pi, err := pqc.InspectPacket(tc.hdr[:])
		if err != nil {
			t.Fatalf("InspectPacket(%x) failed: %v", tc.hdr, err)
		}
		if pi.Version != pqc.WireVersion || pi.Family != tc.family || pi.Mode != tc.mode || pi.SuiteID != tc.suite || pi.Spec.ID != tc.suite {
			t.Fatalf("InspectPacket(%x) = %+v", tc.hdr, pi)
		}
	}
	verifyInspectPacketRejections(t)
}

func verifyInspectPacketRejections(t *testing.T) {
	t.Helper()
	badCases := []struct {
		name string
		raw  []byte
		want error
	}{
		{"empty", nil, pqc.ErrOpenFailed},
		{"short-1B", []byte{0x20}, pqc.ErrOpenFailed},
		{"wrong-ver-v1", []byte{0x10, 0x01}, pqc.ErrUnsupportedSuite},
		{"wrong-ver-v2", []byte{0x20, 0x41}, pqc.ErrUnsupportedSuite},
		{"suite-zero", []byte{0x30, 0}, pqc.ErrUnsupportedSuite},
		{"suite-reserved-F0", []byte{0x30, 0xF0}, pqc.ErrUnsupportedSuite},
		{"suite-reserved-FF", []byte{0x30, 0xFF}, pqc.ErrUnsupportedSuite},
		{"suite-unknown", []byte{0x30, 0x77}, pqc.ErrUnsupportedSuite},
		{"det-stream-rejected", []byte{0x31, 0x1A}, pqc.ErrOpenFailed},
		{"secretbox-bad-mode", []byte{0x32, 0x11}, pqc.ErrOpenFailed},
		{"sealbox-bad-mode", []byte{0x34, 0x31}, pqc.ErrOpenFailed},
		{"authbox-bad-mode", []byte{0x33, 0x41}, pqc.ErrOpenFailed},
		{"cascade-bad-mode", []byte{(pqc.WireVersion << 4) | 0x02, 0x21}, pqc.ErrOpenFailed},
	}
	for _, tc := range badCases {
		if _, err := pqc.InspectPacket(tc.raw); !errors.Is(err, tc.want) {
			t.Fatalf("InspectPacket(%s) = %v, want %v", tc.name, err, tc.want)
		}
	}
}

func TestInspectKeyValidAndErrors(t *testing.T) {
	validCases := []struct {
		kind   pqc.KeyKind
		suite  pqc.SuiteID
		family pqc.Family
	}{
		{pqc.KeyKindSymKey, pqc.SuiteSecretBoxAEGIS256CMT, pqc.FamilySecretBox},
		{pqc.KeyKindSealPK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256, pqc.FamilySealBox},
		{pqc.KeyKindSealSK, pqc.SuiteSealBoxP521MLKEM1024XAES256GCM, pqc.FamilySealBox},
		{pqc.KeyKindAuthVK, pqc.SuiteAuthBoxMLDSA87P521MLKEM1024, pqc.FamilyAuthBox},
		{pqc.KeyKindAuthSK, pqc.SuiteAuthBoxMLDSA87P521MLKEM1024, pqc.FamilyAuthBox},
		{pqc.KeyKindAuthRecipPK, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.FamilyAuthBox},
		{pqc.KeyKindAuthRecipSK, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.FamilyAuthBox},
		{pqc.KeyKindCascadeStaticPK, pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256, pqc.FamilyCascade},
		{pqc.KeyKindCascadeStaticSK, pqc.SuiteCascadeP521MLKEM1024AES256GCM, pqc.FamilyCascade},
	}
	for _, tc := range validCases {
		hdr := [2]byte{(pqc.WireVersion << 4) | uint8(tc.kind), uint8(tc.suite)}
		ki, err := pqc.InspectKey(hdr[:])
		if err != nil {
			t.Fatalf("InspectKey(%x) failed: %v", hdr, err)
		}
		if ki.Version != pqc.WireVersion || ki.Family != tc.family || ki.KeyKind != tc.kind || ki.SuiteID != tc.suite {
			t.Fatalf("InspectKey(%x) = %+v", hdr, ki)
		}
	}
	verifyInspectKeyRejections(t)
}

func verifyInspectKeyRejections(t *testing.T) {
	t.Helper()
	badCases := []struct {
		name string
		raw  []byte
		want error
	}{
		{"empty", nil, pqc.ErrInvalidKey},
		{"short-1B", []byte{0x21}, pqc.ErrInvalidKey},
		{"wrong-version", []byte{0x11, 0x01}, pqc.ErrInvalidKey},
		{"kind-zero", []byte{0x30, 0x11}, pqc.ErrInvalidKey},
		{"kind-ten", []byte{0x3A, 0x11}, pqc.ErrInvalidKey},
		{"suite-zero", []byte{0x31, 0x00}, pqc.ErrUnsupportedSuite},
		{"suite-reserved", []byte{0x31, 0xF0}, pqc.ErrUnsupportedSuite},
		{"suite-unknown", []byte{0x31, 0x77}, pqc.ErrUnsupportedSuite},
		{"unknown-suite-and-kind", []byte{0x3F, 0x77}, pqc.ErrUnsupportedSuite},
		{"obsolete-version-first", []byte{0x2F, 0x77}, pqc.ErrInvalidKey},
		{"kind-family-mismatch", []byte{0x31, 0x41}, pqc.ErrInvalidKey},
		{"cascade-kind-on-seal", []byte{0x38, 0x31}, pqc.ErrInvalidKey},
	}
	for _, tc := range badCases {
		if _, err := pqc.InspectKey(tc.raw); !errors.Is(err, tc.want) {
			t.Fatalf("InspectKey(%s) = %v, want %v", tc.name, err, tc.want)
		}
	}
}

func TestClassicalKEMIDMetadata(t *testing.T) {
	for _, invalid := range []pqc.ClassicalKEMID{0, 2, 99} {
		if invalid.String() != "classical-kem-invalid" || invalid.PublicKeySize() != 0 || invalid.SeedSize() != 0 {
			t.Fatalf("invalid ClassicalKEMID(%d) unexpected: %q %d %d", invalid, invalid.String(), invalid.PublicKeySize(), invalid.SeedSize())
		}
	}
	cases := []struct {
		id     pqc.ClassicalKEMID
		name   string
		pkSize int
		sdSize int
	}{
		{pqc.ClassicalKEMX448, "X448", 56, 56},
		{pqc.ClassicalKEMP521, "P-521", 133, 66},
		{pqc.ClassicalKEMDecaf448, "decaf448", 56, 112},
	}
	for _, tc := range cases {
		if tc.id.String() != tc.name || tc.id.PublicKeySize() != tc.pkSize || tc.id.SeedSize() != tc.sdSize {
			t.Fatalf("%v unexpected: %q %d %d", tc.id, tc.id.String(), tc.id.PublicKeySize(), tc.id.SeedSize())
		}
	}
}

func TestKeyKindsAndSentinelErrors(t *testing.T) {
	kinds := []pqc.KeyKind{
		pqc.KeyKindSymKey, pqc.KeyKindSealPK, pqc.KeyKindSealSK,
		pqc.KeyKindAuthVK, pqc.KeyKindAuthSK, pqc.KeyKindAuthRecipPK,
		pqc.KeyKindAuthRecipSK, pqc.KeyKindCascadeStaticPK, pqc.KeyKindCascadeStaticSK,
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

func FuzzInspectPacket(f *testing.F) {
	f.Add([]byte(nil))
	f.Add([]byte{0x20})
	f.Add([]byte{0x30, 0x11})
	f.Add([]byte{0x31, 0x1A})
	f.Add([]byte{0x33, 0x31})
	f.Add([]byte{0x32, 0x42})
	f.Add([]byte{0x30, 0xF0})
	f.Add([]byte{0x10, 0x01})
	f.Fuzz(func(t *testing.T, data []byte) {
		pi, err := pqc.InspectPacket(data)
		if err != nil {
			return
		}
		if len(data) < 2 || pi.Version != pqc.WireVersion || pi.SuiteID < 0x01 || pi.SuiteID > 0xEF || !pi.Spec.SupportsMode(pi.Mode) {
			t.Fatalf("InspectPacket returned invalid PacketInfo %+v for %x", pi, data)
		}
	})
}

func FuzzInspectKey(f *testing.F) {
	f.Add([]byte(nil))
	f.Add([]byte{0x21})
	f.Add([]byte{0x31, 0x11})
	f.Add([]byte{0x32, 0x31})
	f.Add([]byte{0x38, 0x21})
	f.Add([]byte{0x39, 0x22})
	f.Add([]byte{0x3A, 0x11})
	f.Add([]byte{0x31, 0xF0})
	f.Fuzz(func(t *testing.T, data []byte) {
		ki, err := pqc.InspectKey(data)
		if err != nil {
			return
		}
		if len(data) < 2 || ki.Version != pqc.WireVersion || ki.SuiteID < 0x01 || ki.SuiteID > 0xEF ||
			ki.KeyKind < pqc.KeyKindSymKey || ki.KeyKind > pqc.KeyKindCascadeStaticSK {
			t.Fatalf("InspectKey returned invalid KeyInfo %+v for %x", ki, data)
		}
	})
}
