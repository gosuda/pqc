package pqc_test

import (
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
)

func TestSuiteTableInvariants(t *testing.T) {
	specs := pqc.AllSuiteSpecs()
	if len(specs) != 23 {
		t.Fatalf("AllSuiteSpecs count = %d, want 23", len(specs))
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
	if s.ID < 0x01 || s.ID > 0xEF {
		t.Fatalf("SuiteID %#04x outside wire v2 range 0x01..0xEF", uint16(s.ID))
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
	if s.SigAlgID == pqc.SigIDNone || s.SigPKSize == 0 || s.SigSKSize != 32 || s.SigSize == 0 {
		t.Fatalf("SuiteID %#04x invalid authbox signature sizes", uint16(s.ID))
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
	if !sec.ConstantTime || sec.IND != pqc.INDCCA3 || sec.Reject != pqc.RejectExplicit || sec.SymmetricBits != 256 {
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
		pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5,
		pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277HQC5,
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
		t.Fatalf("SuiteID 0x05 missing MRAE/DAE/CMT4/INTCTXT attrs: %+v", sec)
	}
	if s.Family == pqc.FamilyAuthBox && !sec.Has(pqc.AttrINTCTXT|pqc.AttrCMT4|pqc.AttrEUFCMA|pqc.AttrSUFCMA|pqc.AttrBUFF|pqc.AttrKCIResistant) {
		t.Fatalf("SuiteID %#04x missing authbox attrs: %+v", uint16(s.ID), sec)
	}
}

func TestInspectPacketValidAndErrors(t *testing.T) {
	validCases := []struct {
		hdr    [2]byte
		family pqc.Family
		mode   pqc.Mode
		suite  pqc.SuiteID
	}{
		{[2]byte{(pqc.WireVersion << 4) | uint8(pqc.ModeSingle), 0x01}, pqc.FamilySecretBox, pqc.ModeSingle, pqc.SuiteSecretBoxAEGIS256CMT},
		{[2]byte{(pqc.WireVersion << 4) | uint8(pqc.ModeStream), 0x02}, pqc.FamilySecretBox, pqc.ModeStream, pqc.SuiteSecretBoxXAES256GCMCTX},
		{[2]byte{(pqc.WireVersion << 4) | uint8(pqc.ModeXX), 0x21}, pqc.FamilyCascade, pqc.ModeXX, pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256},
		{[2]byte{(pqc.WireVersion << 4) | uint8(pqc.ModeStreamPSK), 0x41}, pqc.FamilySealBox, pqc.ModeStreamPSK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256},
		{[2]byte{(pqc.WireVersion << 4) | uint8(pqc.ModeStreamDelegate), 0x82}, pqc.FamilyAuthBox, pqc.ModeStreamDelegate, pqc.SuiteAuthBoxMLDSA87P521MLKEM1024},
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
		{"wrong-ver-v3", []byte{0x30, 0x41}, pqc.ErrUnsupportedSuite},
		{"suite-zero", []byte{0x20, 0x00}, pqc.ErrUnsupportedSuite},
		{"suite-reserved-F0", []byte{0x20, 0xF0}, pqc.ErrUnsupportedSuite},
		{"suite-reserved-FF", []byte{0x20, 0xFF}, pqc.ErrUnsupportedSuite},
		{"suite-unknown", []byte{0x20, 0x77}, pqc.ErrUnsupportedSuite},
		{"det-stream-rejected", []byte{(pqc.WireVersion << 4) | uint8(pqc.ModeStream), 0x05}, pqc.ErrOpenFailed},
		{"secretbox-bad-mode", []byte{(pqc.WireVersion << 4) | 0x02, 0x01}, pqc.ErrOpenFailed},
		{"sealbox-bad-mode", []byte{(pqc.WireVersion << 4) | 0x04, 0x41}, pqc.ErrOpenFailed},
		{"authbox-bad-mode", []byte{(pqc.WireVersion << 4) | 0x03, 0x81}, pqc.ErrOpenFailed},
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
		{"kind-zero", []byte{0x20, 0x01}, pqc.ErrInvalidKey},
		{"kind-ten", []byte{0x2A, 0x01}, pqc.ErrInvalidKey},
		{"suite-zero", []byte{0x21, 0x00}, pqc.ErrUnsupportedSuite},
		{"suite-reserved", []byte{0x21, 0xF0}, pqc.ErrUnsupportedSuite},
		{"suite-unknown", []byte{0x21, 0x77}, pqc.ErrUnsupportedSuite},
		{"kind-family-mismatch", []byte{(pqc.WireVersion << 4) | uint8(pqc.KeyKindSymKey), 0x41}, pqc.ErrInvalidKey},
		{"cascade-kind-on-seal", []byte{(pqc.WireVersion << 4) | uint8(pqc.KeyKindCascadeStaticPK), 0x41}, pqc.ErrInvalidKey},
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
	f.Add([]byte{0x20, 0x01})
	f.Add([]byte{0x21, 0x05})
	f.Add([]byte{0x23, 0x41})
	f.Add([]byte{0x22, 0x82})
	f.Add([]byte{0x20, 0xF0})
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
	f.Add([]byte{0x21, 0x01})
	f.Add([]byte{0x22, 0x41})
	f.Add([]byte{0x28, 0x21})
	f.Add([]byte{0x29, 0x11})
	f.Add([]byte{0x2A, 0x01})
	f.Add([]byte{0x21, 0xF0})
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
