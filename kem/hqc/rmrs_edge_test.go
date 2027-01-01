package hqc

import (
	"bytes"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func flipRSSymbol(cw *[maxVecWords]uint64, symIdx, wordsPerSym int) {
	base := symIdx * wordsPerSym
	for w := range wordsPerSym {
		cw[base+w] ^= ^uint64(0)
	}
}

func checkRMRSErrorRadiusForParam(t *testing.T, p Parameters) {
	t.Helper()
	var msg [maxK]byte
	for i := range p.k {
		msg[i] = byte((i*37 + 11) & 0xFF)
	}
	var cw [maxVecWords]uint64
	rmrsEncode(p, &cw, msg[:p.k])

	corrupted := cw
	wordsPerSym := 2 * p.rmMult
	for sym := range p.delta {
		flipRSSymbol(&corrupted, p.n1-1-sym, wordsPerSym)
	}
	var out [maxK]byte
	rmrsDecode(p, out[:p.k], &corrupted)
	if !bytes.Equal(out[:p.k], msg[:p.k]) {
		t.Fatalf("%s: failed to recover exact t=%d symbol errors", p.name, p.delta)
	}

	flipRSSymbol(&corrupted, p.n1-1-p.delta, wordsPerSym)
	rmrsDecode(p, out[:p.k], &corrupted)
	if bytes.Equal(out[:p.k], msg[:p.k]) {
		t.Fatalf("%s: unexpectedly decoded beyond radius t+1=%d", p.name, p.delta+1)
	}
}

func TestRMRSErrorRadiusEdges(t *testing.T) {
	for _, p := range []Parameters{HQC1(), HQC3(), HQC5()} {
		checkRMRSErrorRadiusForParam(t, p)
	}
}

func parseSpacedHex(t *testing.T, s string) []byte {
	t.Helper()
	cleaned := strings.ReplaceAll(strings.TrimSpace(s), " ", "")
	b, err := hex.DecodeString(cleaned)
	if err != nil {
		t.Fatalf("parseSpacedHex %q: %v", s, err)
	}
	return b
}

func TestHQCOfficialV511RSVectors(t *testing.T) {
	cases := []struct {
		p    Parameters
		file string
	}{
		{HQC1(), "hqc-1_rs.tv"},
		{HQC3(), "hqc-3_rs.tv"},
		{HQC5(), "hqc-5_rs.tv"},
	}
	for _, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			raw, err := os.ReadFile(filepath.Join("testdata", tc.file))
			if err != nil {
				t.Fatalf("read %s: %v", tc.file, err)
			}
			var msg, wantCW, corrupted, wantDec []byte
			checked := 0
			verifySample := func() {
				if msg == nil {
					return
				}
				var cw [maxN1]uint8
				rsEncode(tc.p, &cw, msg)
				if !bytes.Equal(cw[:tc.p.n1], wantCW) {
					t.Fatalf("RS.Encode mismatch sample %d:\ngot:  %x\nwant: %x", checked+1, cw[:tc.p.n1], wantCW)
				}
				var rec [maxN1]uint8
				copy(rec[:tc.p.n1], corrupted)
				var dec [maxK]byte
				rsDecode(tc.p, dec[:tc.p.k], &rec)
				if !bytes.Equal(dec[:tc.p.k], wantDec) {
					t.Fatalf("RS.Decode mismatch sample %d:\ngot:  %x\nwant: %x", checked+1, dec[:tc.p.k], wantDec)
				}
				checked++
				msg, wantCW, corrupted, wantDec = nil, nil, nil, nil
			}
			for line := range strings.SplitSeq(string(raw), "\n") {
				line = strings.TrimSpace(line)
				switch {
				case strings.HasPrefix(line, "message = "):
					verifySample()
					msg = parseSpacedHex(t, strings.TrimPrefix(line, "message = "))
				case strings.HasPrefix(line, "codeword = "):
					wantCW = parseSpacedHex(t, strings.TrimPrefix(line, "codeword = "))
				case strings.HasPrefix(line, "corrupted = "):
					corrupted = parseSpacedHex(t, strings.TrimPrefix(line, "corrupted = "))
				case strings.HasPrefix(line, "decoded = "):
					wantDec = parseSpacedHex(t, strings.TrimPrefix(line, "decoded = "))
				}
			}
			verifySample()
			if checked != 800 {
				t.Fatalf("%s: checked %d RS vectors, want 800", tc.file, checked)
			}
			t.Logf("%d RS cases", checked)
		})
	}
}
