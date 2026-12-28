package suites

import "testing"

func checkOneConsSuiteCore(t *testing.T, id uint16) {
	t.Helper()
	meta, ok := lookupConservativeSuiteCore(id)
	if !ok || !validConsSuiteMetaCore(meta) {
		t.Fatalf("lookupConservativeSuiteCore(%#04x) failed", id)
	}
	hdrLen, overhead, minCT, okOH := computeConsSuiteOverheadCore(meta)
	if !okOH || hdrLen != consStartHeaderSize+meta.EncOrSaltSize || overhead != minCT {
		t.Fatalf("computeConsSuiteOverheadCore(%#04x) = (%d,%d,%d,%v)", id, hdrLen, overhead, minCT, okOH)
	}
	if meta.Family == consFamilyCascade && overhead != consCascadeDatagramHdrSz+meta.TagSize {
		t.Fatalf("cascade overhead(%#04x) = %d, want %d", id, overhead, consCascadeDatagramHdrSz+meta.TagSize)
	}
	checkConsSuiteHeaderRejections(t, meta)
}

func checkConsSuiteHeaderRejections(t *testing.T, meta consSuiteMeta) {
	t.Helper()
	validHdr := consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: consModeSingle, SuiteID: meta.SuiteID}
	if !validateConsHeaderCore(meta, validHdr) {
		t.Fatalf("suite %#04x rejected valid mode 0 header", meta.SuiteID)
	}
	validMode1 := consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: consModeIK, SuiteID: meta.SuiteID}
	if !validateConsHeaderCore(meta, validMode1) {
		t.Fatalf("suite %#04x rejected valid mode 1 header", meta.SuiteID)
	}
	badCases := buildBadHeaderCases(meta)
	for _, tc := range badCases {
		if validateConsHeaderCore(meta, tc.hdr) {
			t.Fatalf("suite %#04x accepted %s", meta.SuiteID, tc.name)
		}
	}
}

type badHeaderCase struct {
	name string
	hdr  consHeaderCheck
}

func buildBadHeaderCases(meta consSuiteMeta) []badHeaderCase {
	badCases := []badHeaderCase{
		{"v1-version", consHeaderCheck{Version: 0x01, Family: meta.Family, Mode: consModeSingle, SuiteID: meta.SuiteID}},
		{"wrong-family", consHeaderCheck{Version: consWireVersion, Family: meta.Family ^ 0x01, Mode: consModeSingle, SuiteID: meta.SuiteID}},
		{"bad-mode", consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: 0x04, SuiteID: meta.SuiteID}},
	}
	if meta.Family == consFamilyCascade {
		badCases = append(badCases, badHeaderCase{
			"cascade-mode-2",
			consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: 0x02, SuiteID: meta.SuiteID},
		})
	}
	if meta.IsAuthBox {
		badCases = append(badCases, badHeaderCase{
			"authbox-psk-stream",
			consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: consModeStreamPSK, SuiteID: meta.SuiteID},
		})
	}
	return badCases
}

func TestSuiteCoreVerifiedMetadataAndModes(t *testing.T) {
	allIDs := []uint16{
		consSuiteIDCascadeHybridAES,
		consSuiteIDCascadeNonNIST,
		consSuiteIDCascadeConservative,
		consSuiteIDCascadeConservativeNonNIST,
		consSuiteIDSealNonNIST,
		consSuiteIDSealConservative,
		consSuiteIDSealSNTRUP1277HQC5,
		consSuiteIDSealFrodo976,
		consSuiteIDSealSNTRUP761Frodo976,
		consSuiteIDSealMcEliece460896,
		consSuiteIDAuthHybridFIPS,
		consSuiteIDAuthConservative,
		consSuiteIDAuthSNTRUP1277HQC5,
	}
	for _, id := range allIDs {
		checkOneConsSuiteCore(t, id)
	}
	for _, baselineID := range []uint16{0x0001, 0x0011, 0x0021, 0x0041, 0x0042, 0x0081, 0x0082} {
		if _, ok := lookupConservativeSuiteCore(baselineID); ok {
			t.Fatalf("baseline suite ID %#04x must not match conservative lookup", baselineID)
		}
	}
}
