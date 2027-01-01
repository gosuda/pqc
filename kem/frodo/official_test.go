package frodo_test

import (
	"bytes"
	"compress/gzip"
	"crypto/aes"
	"crypto/sha256"
	"encoding/json"
	"io"
	"os"
	"strconv"
	"testing"

	"gosuda.org/pqc/kem/frodo"
)

const frodoOfficialCount = 100

type frodoOfficialVector struct {
	Count            int
	Seed, PK, SK     []byte
	CTDigest, CT, SS []byte
}

func TestOfficialFrodo(t *testing.T) {
	t.Parallel()
	full := frodoExpandedKAT && os.Getenv("PQC_FULL_KAT") == "1"
	for _, p := range []frodo.Parameters{
		frodo.FrodoKEM640AES(), frodo.FrodoKEM640SHAKE(),
		frodo.FrodoKEM976AES(), frodo.FrodoKEM976SHAKE(),
		frodo.FrodoKEM1344AES(), frodo.FrodoKEM1344SHAKE(),
	} {
		t.Run(p.Name(), func(t *testing.T) {
			t.Parallel()
			vectors := loadFrodoOfficialVectors(t, p)
			if !full {
				vectors = vectors[:1]
			}
			for _, v := range vectors {
				t.Run(strconv.Itoa(v.Count), func(t *testing.T) {
					testFrodoOfficialVector(t, p, v)
				})
			}
		})
	}
}

func loadFrodoOfficialVectors(t *testing.T, p frodo.Parameters) []frodoOfficialVector {
	t.Helper()
	file, err := os.Open("testdata/" + p.Name() + ".json.gz")
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	z, err := gzip.NewReader(file)
	if err != nil {
		t.Fatal(err)
	}
	defer z.Close()
	raw, err := io.ReadAll(z)
	if err != nil {
		t.Fatal(err)
	}
	var vectors []frodoOfficialVector
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != frodoOfficialCount {
		t.Fatalf("got %d KATs, want %d", len(vectors), frodoOfficialCount)
	}
	for i, v := range vectors {
		if v.Count != i || len(v.Seed) != 48 {
			t.Fatalf("record %d has count %d and DRBG seed length %d", i, v.Count, len(v.Seed))
		}
	}
	return vectors
}

// The pinned harness (FrodoKEM/tests/PQCtestKAT_*.c) initializes the DRBG once
// per record. src/kem.c requests s || seedSE || z in one call for keygen, then
// mu || salt in one call for encapsulation. tests/rng.c updates after each call,
// so splitting either request (or combining the two) yields different bytes.
func testFrodoOfficialVector(t *testing.T, p frodo.Parameters, v frodoOfficialVector) {
	t.Helper()
	var rng nistKATDRBG
	rng.update(v.Seed)
	seed := make([]byte, p.SeedSize())
	rng.generate(seed)
	sk, err := p.ImportSeed(seed)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	rawPK, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	checkFrodoDigest(t, "public key", rawPK, v.PK)
	skBytes, err := sk.ExportExpanded()
	if err != nil {
		t.Fatal(err)
	}
	checkFrodoDigest(t, "expanded private key", skBytes, v.SK)

	ct := frodoOfficialCiphertext(t, pk, &rng, v)
	checkFrodoDigest(t, "ciphertext", ct, v.CTDigest)
	ss, err := sk.Decapsulate(ct)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(ss, v.SS) {
		t.Fatalf("decapsulated shared secret = %x, want %x", ss, v.SS)
	}
}

func checkFrodoDigest(t *testing.T, field string, data, want []byte) {
	t.Helper()
	if got := sha256.Sum256(data); !bytes.Equal(got[:], want) {
		t.Fatalf("%s SHA-256 = %x, want %x", field, got, want)
	}
}

// nistKATDRBG is the reference AES-256 CTR_DRBG without a derivation function.
// It is only used to replay the public seeds from the submission harness.
type nistKATDRBG struct {
	key     [32]byte
	counter [aes.BlockSize]byte
}

func (d *nistKATDRBG) generate(dst []byte) {
	d.blocks(dst)
	d.update(nil)
}

func (d *nistKATDRBG) update(seed []byte) {
	var state [48]byte
	d.blocks(state[:])
	for i, b := range seed {
		state[i] ^= b
	}
	copy(d.key[:], state[:32])
	copy(d.counter[:], state[32:])
}

func (d *nistKATDRBG) blocks(dst []byte) {
	block, _ := aes.NewCipher(d.key[:])
	var out [aes.BlockSize]byte
	for len(dst) > 0 {
		for i := len(d.counter) - 1; i >= 0; i-- {
			d.counter[i]++
			if d.counter[i] != 0 {
				break
			}
		}
		block.Encrypt(out[:], d.counter[:])
		dst = dst[copy(dst, out[:]):]
	}
}
