//go:build pqckat

package acvptest

import (
	"bytes"
	"compress/gzip"
	"encoding/binary"
	"encoding/json"
	"os"
	"testing"

	"gosuda.org/pqc/internal/keccak"
)

type spongeGroup struct {
	TestType             string
	MinOutLen, MaxOutLen int
	Tests                []spongeCase
}

type spongeCase struct {
	ID           int `json:"tcId"`
	Len, OutLen  int
	Msg, MD      Hex
	ResultsArray []struct {
		MD     Hex
		OutLen int
	}
	LargeMsg struct {
		Content            Hex
		FullLength         int64
		ExpansionTechnique string
	}
}

type spongeSuite struct {
	file                   string
	init                   func() keccak.Sponge
	total, checked, prefix int
}

func TestOfficialSHA3(t *testing.T) {
	t.Parallel()
	for _, s := range []spongeSuite{
		{"SHA3-256-2.0.json", keccak.NewSHA3256, 1199, 156, 0},
		{"SHA3-512-2.0.json", keccak.NewSHA3512, 687, 91, 0},
		{"SHAKE-128-1.0.json", keccak.NewSHAKE128, 1905, 687, 450},
		{"SHAKE-256-1.0.json", keccak.NewSHAKE256, 1661, 656, 445},
		{"SHAKE-128-FIPS202.json", keccak.NewSHAKE128, 269, 269, 0},
		{"SHAKE-256-FIPS202.json", keccak.NewSHAKE256, 237, 237, 196},
	} {
		t.Run(s.file, func(t *testing.T) { t.Parallel(); s.run(t) })
	}
}

func (s spongeSuite) run(t *testing.T) {
	t.Helper()
	var total, checked, prefix int
	for _, g := range Load[spongeGroup](t, s.file) {
		for _, tc := range g.Tests {
			total++
			if tc.ID != total {
				t.Fatalf("unexpected tcId %d", tc.ID)
			}
			if tc.Len%8 != 0 { // No partial-byte input API.
				continue
			}
			checked++
			if tc.OutLen%8 != 0 {
				prefix++
			}
			s.checkDigest(t, tc, &g)
		}
	}
	if total != s.total || checked != s.checked || prefix != s.prefix {
		t.Fatalf("unexpected coverage: %d, %d, %d", total, checked, prefix)
	}
	t.Logf("%d cases: %d whole outputs, %d byte prefixes, %d unsupported bit inputs", total, checked-prefix, prefix, total-checked)
}

func (tc *spongeCase) writeLarge(t *testing.T, h *keccak.Sponge) {
	t.Helper()
	large := tc.LargeMsg
	const block = 1 << 16
	if large.ExpansionTechnique != "repeating" || len(large.Content) != 8 || large.FullLength <= 0 || large.FullLength%(8*block) != 0 {
		t.Fatalf("unexpected large message %d", tc.ID)
	}
	buf := bytes.Repeat(large.Content, block/len(large.Content))
	for range large.FullLength / (8 * block) {
		h.Write(buf)
	}
}

func (s spongeSuite) checkDigest(t *testing.T, tc spongeCase, group *spongeGroup) {
	t.Helper()
	h := s.init()
	switch group.TestType {
	case "MCT":
		s.iterate(t, tc, group)
		return
	case "LDT":
		tc.writeLarge(t, &h)
	case "AFT", "VOT":
		if tc.Len != len(tc.Msg)*8 {
			t.Fatalf("tcId %d: input length mismatch", tc.ID)
		}
		h.Write(tc.Msg)
	default:
		t.Fatalf("unknown test type %s", group.TestType)
	}
	// The byte API can check only the complete output bytes of a bit string.
	n := len(tc.MD)
	if tc.OutLen != 0 {
		n = tc.OutLen / 8
	}
	got := make([]byte, n)
	h.Read(got)
	if n == 0 || !bytes.Equal(got, tc.MD[:n]) {
		t.Fatalf("tcId %d digest mismatch", tc.ID)
	}
}

func (g *spongeGroup) validateMonteCarlo(t *testing.T, tc spongeCase) {
	t.Helper()
	if len(tc.ResultsArray) != 100 || tc.Len != len(tc.Msg)*8 {
		t.Fatalf("tcId %d: incomplete MCT", tc.ID)
	}
	if g.MaxOutLen == 0 {
		if tc.Len != tc.ResultsArray[0].OutLen {
			t.Fatalf("tcId %d: wrong SHA3 seed width", tc.ID)
		}
		return
	}
	if g.MinOutLen < 16 || g.MaxOutLen < g.MinOutLen || (g.MinOutLen|g.MaxOutLen)%8 != 0 || tc.Len != 128 {
		t.Fatalf("tcId %d: invalid SHAKE MCT bounds", tc.ID)
	}
}

func (s spongeSuite) iterate(t *testing.T, tc spongeCase, group *spongeGroup) {
	t.Helper()
	group.validateMonteCarlo(t, tc)
	minBytes, maxBytes := group.MinOutLen/8, group.MaxOutLen/8
	width := len(tc.Msg)
	n := max(width, maxBytes)
	buf := make([]byte, n)
	copy(buf, tc.Msg)
	for i, result := range tc.ResultsArray {
		var out []byte
		for range 1000 {
			h := s.init()
			h.Write(buf[:width])
			out = buf[:n]
			h.Read(out)
			if n < width {
				clear(buf[n:width])
			}
			if maxBytes != 0 {
				n = minBytes + int(binary.BigEndian.Uint16(out[n-2:]))%(maxBytes-minBytes+1)
			}
		}
		if len(out)*8 != result.OutLen || !bytes.Equal(out, result.MD) {
			t.Fatalf("tcId %d MCT round %d mismatch", tc.ID, i)
		}
	}
}

func TestOfficialCAVP(t *testing.T) {
	f, err := os.Open("testdata/cavp.json.gz")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	z, err := gzip.NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	defer z.Close()
	var groups map[string][]spongeGroup
	if err := json.NewDecoder(z).Decode(&groups); err != nil {
		t.Fatal(err)
	}
	for _, s := range []spongeSuite{
		{"SHA3_256", keccak.NewSHA3256, 238, 0, 0},
		{"SHA3_512", keccak.NewSHA3512, 174, 0, 0},
		{"SHAKE128", keccak.NewSHAKE128, 1564, 0, 0},
		{"SHAKE256", keccak.NewSHAKE256, 1620, 0, 0},
	} {
		t.Run(s.file, func(t *testing.T) {
			count := 0
			for _, g := range groups[s.file] {
				for _, tc := range g.Tests {
					count++
					tc.ID = count
					s.checkDigest(t, tc, &g)
				}
			}
			if count != s.total {
				t.Fatalf("got %d cases, want %d", count, s.total)
			}
			t.Logf("%d cases including one 100-round Monte Carlo test", count)
		})
	}
}

func TestOfficialRFC9861(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc9861.json")
	if err != nil {
		t.Fatal(err)
	}
	var cases []struct {
		Bits, Size, Output int
		DS                 byte
		Pattern            bool
		Tail               Hex
	}
	if err := json.Unmarshal(raw, &cases); err != nil || len(cases) != 31 {
		t.Fatalf("expected 31 TurboSHAKE cases: %v", err)
	}
	for i, tc := range cases {
		msg := turboMessage(tc.Size, tc.Pattern)
		out := make([]byte, tc.Output)
		switch tc.Bits {
		case 128:
			keccak.SumTurboSHAKE128(out, msg, tc.DS)
		case 256:
			keccak.SumTurboSHAKE256(out, msg, tc.DS)
		default:
			t.Fatalf("unknown TurboSHAKE strength %d", tc.Bits)
		}
		if len(tc.Tail) < 32 || !bytes.HasSuffix(out, tc.Tail) {
			t.Fatalf("RFC 9861 vector %d mismatch", i)
		}
	}
}

func turboMessage(n int, pattern bool) []byte {
	if !pattern {
		return bytes.Repeat([]byte{0xff}, n)
	}
	msg := make([]byte, n)
	for i := range msg {
		msg[i] = byte(i % 251)
	}
	return msg
}
