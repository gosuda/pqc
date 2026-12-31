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
	if meta.Family == consFamilyCascade && overhead != 9+1+meta.TagSize {
		t.Fatalf("cascade overhead(%#04x) = %d, want %d", id, overhead, 9+1+meta.TagSize)
	}
	checkConsSuiteHeaderRejections(t, meta)
}

func TestRejectInconsistentPresetMetadata(t *testing.T) {
	meta, ok := lookupConservativeSuiteCore(0x43)
	if !ok {
		t.Fatal("missing Authbox Alternative")
	}
	meta.SuiteID = 0x23
	if validConsSuiteMetaCore(meta) {
		t.Fatal("Authbox metadata accepted with Cascade suite ID")
	}
	meta, ok = lookupConservativeSuiteCore(0x24)
	if !ok {
		t.Fatal("missing Cascade Conservative")
	}
	meta.TagSize = 32
	if validConsSuiteMetaCore(meta) {
		t.Fatal("AES transport accepted AEGIS tag size")
	}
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
		{"v2-version", consHeaderCheck{Version: 0x02, Family: meta.Family, Mode: consModeSingle, SuiteID: meta.SuiteID}},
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
	wantIDs := [256]bool{
		0x23: true, 0x24: true, 0x25: true, 0x26: true,
		0x33: true, 0x34: true, 0x35: true,
		0x43: true, 0x44: true, 0x45: true, 0x46: true,
	}
	for id, want := range wantIDs {
		_, ok := lookupConservativeSuiteCore(uint16(id))
		if ok != want {
			t.Fatalf("lookupConservativeSuiteCore(%#04x) found = %v, want %v", id, ok, want)
		}
		if want {
			checkOneConsSuiteCore(t, uint16(id))
		}
	}
}
