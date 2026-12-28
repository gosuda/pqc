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
	checkConsSuiteHeaderRejections(t, meta)
}

func checkConsSuiteHeaderRejections(t *testing.T, meta consSuiteMeta) {
	t.Helper()
	validHdr := consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: consModeSingle, SuiteID: meta.SuiteID}
	if !validateConsHeaderCore(meta, validHdr) {
		t.Fatalf("suite %#04x rejected valid single-shot header", meta.SuiteID)
	}
	badCases := []struct {
		name string
		hdr  consHeaderCheck
	}{
		{"v1-version", consHeaderCheck{Version: 0x01, Family: meta.Family, Mode: consModeSingle, SuiteID: meta.SuiteID}},
		{"wrong-family", consHeaderCheck{Version: consWireVersion, Family: meta.Family ^ 0x01, Mode: consModeSingle, SuiteID: meta.SuiteID}},
		{"bad-mode", consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: 0x04, SuiteID: meta.SuiteID}},
	}
	if meta.IsAuthBox {
		badCases = append(badCases, struct {
			name string
			hdr  consHeaderCheck
		}{"authbox-psk-stream", consHeaderCheck{Version: consWireVersion, Family: meta.Family, Mode: consModeStreamPSK, SuiteID: meta.SuiteID}})
	}
	for _, tc := range badCases {
		if validateConsHeaderCore(meta, tc.hdr) {
			t.Fatalf("suite %#04x accepted %s", meta.SuiteID, tc.name)
		}
	}
}

func TestSuiteCoreVerifiedMetadataAndModes(t *testing.T) {
	allIDs := []uint16{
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
	for _, baselineID := range []uint16{0x0001, 0x0041, 0x0042, 0x0081, 0x0082} {
		if _, ok := lookupConservativeSuiteCore(baselineID); ok {
			t.Fatalf("baseline suite ID %#04x must not match conservative lookup", baselineID)
		}
	}
}
