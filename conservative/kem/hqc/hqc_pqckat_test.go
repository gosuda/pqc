//go:build pqckat

package hqc_test

import (
	"bytes"
	"crypto/aes"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"gosuda.org/pqc/conservative/kem/hqc"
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

func TestHQCOfficialV511KATs(t *testing.T) {
	cases := []struct {
		p     hqc.Parameters
		kLen  int
		rsp   string
		inter string
	}{
		{hqc.HQC1(), 16, "hqc-1_kat.rsp", "hqc-1_intermediates.txt"},
		{hqc.HQC3(), 24, "hqc-3_kat.rsp", "hqc-3_intermediates.txt"},
		{hqc.HQC5(), 32, "hqc-5_kat.rsp", "hqc-5_intermediates.txt"},
	}
	for _, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			raw, err := os.ReadFile(filepath.Join("testdata", tc.rsp))
			if err != nil {
				t.Fatalf("read %s: %v", tc.rsp, err)
			}
			var seed, wantPK, wantSK, wantCT, wantSS []byte
			checked := 0
			runOne := func() {
				if seed == nil {
					return
				}
				drbg := newNISTDRBG(seed)
				seedKEM := make([]byte, hqc.SeedSize)
				drbg.read(seedKEM)
				if !bytes.Equal(seedKEM, wantSK) {
					t.Fatalf("count %d DRBG seedKEM mismatch:\ngot:  %x\nwant: %x", checked, seedKEM, wantSK)
				}
				sk, err := hqc.NewPrivateKey(tc.p, seedKEM)
				if err != nil {
					t.Fatalf("count %d NewPrivateKey: %v", checked, err)
				}
				defer sk.Destroy()
				if !bytes.Equal(sk.PublicKey().Bytes(), wantPK) {
					t.Fatalf("count %d PK mismatch:\ngot:  %x...\nwant: %x...", checked, sk.PublicKey().Bytes()[:32], wantPK[:32])
				}
				encSeed := make([]byte, tc.kLen+hqc.SaltSize)
				drbg.read(encSeed[:tc.kLen])
				drbg.read(encSeed[tc.kLen:])
				ss, ct, err := sk.PublicKey().EncapsulateWithSeedForKAT(encSeed)
				if err != nil {
					t.Fatalf("count %d EncapsulateWithSeedForKAT: %v", checked, err)
				}
				if !bytes.Equal(ct, wantCT) {
					t.Fatalf("count %d CT mismatch:\ngot:  %x...\nwant: %x...", checked, ct[:32], wantCT[:32])
				}
				if !bytes.Equal(ss, wantSS) {
					t.Fatalf("count %d SS mismatch:\ngot:  %x\nwant: %x", checked, ss, wantSS)
				}
				ssDec, err := sk.Decapsulate(ct)
				if err != nil || !bytes.Equal(ssDec, wantSS) {
					t.Fatalf("count %d Decapsulate mismatch: err=%v ss=%x", checked, err, ssDec)
				}
				checked++
				seed, wantPK, wantSK, wantCT, wantSS = nil, nil, nil, nil, nil
			}
			for _, line := range strings.Split(string(raw), "\n") {
				line = strings.TrimSpace(line)
				switch {
				case strings.HasPrefix(line, "seed = "):
					runOne()
					seed = mustHex(t, strings.TrimPrefix(line, "seed = "))
				case strings.HasPrefix(line, "pk = "):
					wantPK = mustHex(t, strings.TrimPrefix(line, "pk = "))
				case strings.HasPrefix(line, "sk = "):
					wantSK = mustHex(t, strings.TrimPrefix(line, "sk = "))
				case strings.HasPrefix(line, "ct = "):
					wantCT = mustHex(t, strings.TrimPrefix(line, "ct = "))
				case strings.HasPrefix(line, "ss = "):
					wantSS = mustHex(t, strings.TrimPrefix(line, "ss = "))
				}
			}
			runOne()
			if checked < 3 {
				t.Fatalf("expected >= 3 KATs in %s, checked %d", tc.rsp, checked)
			}
		})
	}
}
