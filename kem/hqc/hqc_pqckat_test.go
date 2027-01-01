//go:build pqckat

package hqc_test

import (
	"bytes"
	"crypto/aes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"gosuda.org/pqc/kem/hqc"
)

type nistDRBG struct {
	key [32]byte
	v   [16]byte
}

func newNISTDRBG(seed48 []byte) *nistDRBG {
	d := &nistDRBG{}
	d.update(seed48)
	return d
}

func (d *nistDRBG) incV() {
	for j := 15; j >= 0; j-- {
		if d.v[j] == 0xff {
			d.v[j] = 0
		} else {
			d.v[j]++
			break
		}
	}
}

func (d *nistDRBG) update(provided []byte) {
	blk, err := aes.NewCipher(d.key[:])
	if err != nil {
		panic(err)
	}
	var temp [48]byte
	for i := range 3 {
		d.incV()
		blk.Encrypt(temp[i*16:(i+1)*16], d.v[:])
	}
	for i := range provided {
		temp[i] ^= provided[i]
	}
	copy(d.key[:], temp[:32])
	copy(d.v[:], temp[32:48])
}

func (d *nistDRBG) read(out []byte) {
	blk, err := aes.NewCipher(d.key[:])
	if err != nil {
		panic(err)
	}
	var block [16]byte
	i := 0
	for i < len(out) {
		d.incV()
		blk.Encrypt(block[:], d.v[:])
		n := copy(out[i:], block[:])
		i += n
	}
	d.update(nil)
}

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(strings.TrimSpace(s))
	if err != nil {
		t.Fatalf("hex decode: %v", err)
	}
	return b
}

// The original RSP fixtures retain counts 0..2 byte for byte. For counts
// 3..99, store the submission seed and SHA-256(pk || sk || ct || ss).
func checkRemainingHQC(t *testing.T, p hqc.Parameters, kLen int) {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join("testdata", strings.ToLower(p.Name())+"_extra.json"))
	if err != nil {
		t.Fatal(err)
	}
	var cases []struct {
		Count  int    `json:"count"`
		Seed   string `json:"seed"`
		Digest string `json:"sha256"`
	}
	if err := json.Unmarshal(raw, &cases); err != nil || len(cases) != 97 {
		t.Fatalf("expected 97 extra HQC vectors: %v", err)
	}
	for i, tc := range cases {
		seed := mustHex(t, tc.Seed)
		if tc.Count != i+3 || len(seed) != 48 {
			t.Fatalf("invalid HQC case %d", i+3)
		}
		got := hqcDigest(t, p, kLen, seed)
		if hex.EncodeToString(got) != tc.Digest {
			t.Fatalf("HQC count %d: public key, private seed, ciphertext or shared secret mismatch", tc.Count)
		}
	}
}

type hqcResult struct {
	pk, sk, ct, ss []byte
}

func runHQCVector(t *testing.T, p hqc.Parameters, kLen int, seed []byte) hqcResult {
	t.Helper()
	drbg := newNISTDRBG(seed)
	var seedKEM [hqc.SeedSize]byte
	drbg.read(seedKEM[:])
	sk, err := p.ImportSeed(seedKEM[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	encSeed := make([]byte, kLen+hqc.SaltSize)
	drbg.read(encSeed[:kLen])
	drbg.read(encSeed[kLen:])
	ss, ct, err := sk.PublicKey().EncapsulateWithSeedForKAT(encSeed)
	if err != nil {
		t.Fatal(err)
	}
	opened, err := sk.Decapsulate(ct)
	if err != nil || !bytes.Equal(opened, ss) {
		t.Fatalf("HQC decapsulation mismatch: %v", err)
	}
	pk, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return hqcResult{pk, seedKEM[:], ct, ss}
}

func hqcDigest(t *testing.T, p hqc.Parameters, kLen int, seed []byte) []byte {
	t.Helper()
	result := runHQCVector(t, p, kLen, seed)
	h := sha256.New()
	for _, field := range [][]byte{result.pk, result.sk, result.ct, result.ss} {
		_, _ = h.Write(field)
	}
	return h.Sum(nil)
}

func TestHQCOfficialV511KATs(t *testing.T) {
	cases := []struct {
		p    hqc.Parameters
		kLen int
		rsp  string
	}{
		{hqc.HQC1(), 16, "hqc-1_kat.rsp"},
		{hqc.HQC3(), 24, "hqc-3_kat.rsp"},
		{hqc.HQC5(), 32, "hqc-5_kat.rsp"},
	}
	for _, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			raw, err := os.ReadFile(filepath.Join("testdata", tc.rsp))
			if err != nil {
				t.Fatalf("read %s: %v", tc.rsp, err)
			}
			records := strings.Split(string(raw), "count = ")
			if len(records) != 4 {
				t.Fatalf("expected counts 0..2 in %s", tc.rsp)
			}
			for i, record := range records[1:] {
				want := parseHQCRecord(t, record, i)
				got := runHQCVector(t, tc.p, tc.kLen, want["seed"])
				if !bytes.Equal(got.pk, want["pk"]) || !bytes.Equal(got.sk, want["sk"]) ||
					!bytes.Equal(got.ct, want["ct"]) || !bytes.Equal(got.ss, want["ss"]) {
					t.Fatalf("count %d: HQC key or encapsulation mismatch", i)
				}
			}
			checkRemainingHQC(t, tc.p, tc.kLen)
			t.Log("100 KEM cases")
		})
	}
}

func parseHQCRecord(t *testing.T, record string, index int) map[string][]byte {
	t.Helper()
	count, lines, ok := strings.Cut(record, "\n")
	if !ok || strings.TrimSpace(count) != strconv.Itoa(index) {
		t.Fatalf("expected count %d", index)
	}
	fields := make(map[string][]byte)
	for line := range strings.SplitSeq(lines, "\n") {
		if strings.TrimSpace(line) == "" {
			continue
		}
		name, value, ok := strings.Cut(line, " = ")
		if !ok || fields[name] != nil {
			t.Fatalf("count %d: malformed field %q", index, name)
		}
		fields[name] = mustHex(t, value)
	}
	if len(fields["seed"]) != 48 {
		t.Fatalf("count %d: invalid DRBG seed length", index)
	}
	return fields
}
