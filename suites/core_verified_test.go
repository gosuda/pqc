package suites

import "testing"

func checkOneConsSuiteCore(t *testing.T, id uint16) {
	t.Helper()
	meta, ok := lookupConservativeSuiteCore(id)
	if !ok || !validConsSuiteMetaCore(meta) {
		t.Fatalf("lookupConservativeSuiteCore(%#04x) failed", id)
	}
	hdrLen, overhead, minCT, okOH := computeConsSuiteOverheadCore(meta)
	if !okOH || hdrLen != consFixedHeaderSize+meta.EncOrSaltSize || overhead != minCT {
		t.Fatalf("computeConsSuiteOverheadCore(%#04x) = (%d,%d,%d,%v)", id, hdrLen, overhead, minCT, okOH)
	}
	badFlags := consHeaderCheck{Version: consWireVersion, Kind: meta.SingleKind, Flags: meta.RequiredFlags ^ consFlagProvisional}
	if validateConsHeaderFlagsCore(meta, badFlags) {
		t.Fatalf("suite %#04x accepted flipped provisional flag", id)
	}
	reservedFlags := consHeaderCheck{Version: consWireVersion, Kind: meta.SingleKind, Flags: meta.RequiredFlags | 0x04}
	if validateConsHeaderFlagsCore(meta, reservedFlags) {
		t.Fatalf("suite %#04x accepted reserved flag bit", id)
	}
}

func TestSuiteCoreVerifiedMetadataAndFlags(t *testing.T) {
	allIDs := []uint16{
		consSuiteIDSealMLKEMHQC5,
		consSuiteIDSealSNTRUP1013HQC5,
		consSuiteIDAuthMLKEMHQC5,
		consSuiteIDAuthSNTRUP1013HQC5,
		consSuiteIDSealFrodo976,
		consSuiteIDSealSNTRUP761Frodo976,
		consSuiteIDSealMcEliece460896,
	}
	for _, id := range allIDs {
		checkOneConsSuiteCore(t, id)
	}
	if _, ok := lookupConservativeSuiteCore(0x0111); ok {
		t.Fatal("root suite ID must not match conservative lookup")
	}
}
