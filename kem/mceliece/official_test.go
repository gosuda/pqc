package mceliece_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"os"
	"strconv"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mceliece"
)

const mcelieceOfficialCount = 10

type mcelieceOfficialVector struct {
	Count         int
	Delta, PK, SK []byte
	CT, SS        []byte
}

// The round-four RSP records supply delta as the first 32 bytes of the expanded
// key. Replay SeededKeyGen from that successful delta, not the harness RNG seed.
func TestOfficialMcEliece(t *testing.T) {
	t.Parallel()
	full := os.Getenv("PQC_FULL_KAT") == "1"
	sets := []mceliece.Parameters{
		mceliece.McEliece348864(), mceliece.McEliece348864f(), mceliece.McEliece460896f(),
		mceliece.McEliece460896(), mceliece.McEliece6688128(), mceliece.McEliece6688128f(),
		mceliece.McEliece6960119(), mceliece.McEliece6960119f(),
		mceliece.McEliece8192128(), mceliece.McEliece8192128f(),
	}
	if !full {
		sets = sets[:4]
	}
	for _, p := range sets {
		t.Run(p.Name(), func(t *testing.T) {
			t.Parallel()
			vectors := loadMcElieceOfficialVectors(t, p)
			if !full {
				vectors = vectors[:1]
			}
			ws, err := mceliece.NewWorkspace(p)
			if err != nil {
				t.Fatal(err)
			}
			defer ws.Destroy()
			for _, v := range vectors {
				t.Run(strconv.Itoa(v.Count), func(t *testing.T) {
					testMcElieceOfficialVector(t, p, ws, v)
				})
			}
		})
	}
}

func loadMcElieceOfficialVectors(t *testing.T, p mceliece.Parameters) []mcelieceOfficialVector {
	t.Helper()
	raw, err := os.ReadFile("testdata/" + p.Name() + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []mcelieceOfficialVector
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != mcelieceOfficialCount {
		t.Fatalf("got %d KATs, want %d", len(vectors), mcelieceOfficialCount)
	}
	for i, v := range vectors {
		if v.Count != i {
			t.Fatalf("record %d has count %d", i, v.Count)
		}
	}
	return vectors
}

func testMcElieceOfficialVector(t *testing.T, p mceliece.Parameters, ws *mceliece.Workspace, v mcelieceOfficialVector) {
	t.Helper()
	sk, err := mceliece.NewPrivateKeyWithWorkspace(ws, v.Delta)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pkBytes, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	skBytes, err := sk.ExportExpanded()
	if err != nil {
		t.Fatal(err)
	}
	if got := sha256.Sum256(pkBytes); !bytes.Equal(got[:], v.PK) {
		t.Fatalf("public key SHA-256 = %x, want %x", got, v.PK)
	}
	if got := sha256.Sum256(skBytes); !bytes.Equal(got[:], v.SK) {
		t.Fatalf("expanded private key SHA-256 = %x, want %x", got, v.SK)
	}
	imported, err := p.ImportExpandedKey(skBytes, pkBytes)
	if err != nil {
		t.Fatal(err)
	}
	defer imported.Destroy()
	checkMcElieceOfficialDecap(t, imported, v)
}

func checkMcElieceOfficialDecap(t *testing.T, key *mceliece.PrivateKey, v mcelieceOfficialVector) {
	t.Helper()
	ss, err := key.Decapsulate(v.CT)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(ss, v.SS) {
		t.Fatalf("decapsulated shared secret = %x, want %x", ss, v.SS)
	}
}

func TestMcElieceSystematicPivotCompatibility(t *testing.T) {
	t.Parallel()
	p := mceliece.McEliece348864()
	v := loadMcElieceOfficialVectors(t, p)[0]
	canonical, err := p.ImportSeed(v.Delta)
	if err != nil {
		t.Fatal(err)
	}
	defer canonical.Destroy()
	pk, err := canonical.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	raw, err := canonical.ExportExpanded()
	if err != nil {
		t.Fatal(err)
	}
	binary.LittleEndian.PutUint64(raw[32:40], ^uint64(0))
	legacy, err := p.ImportExpandedKey(raw, pk)
	if err != nil {
		t.Fatalf("import v0.3.0 expanded key: %v", err)
	}
	defer legacy.Destroy()
	if !legacy.Equal(canonical) || !canonical.Equal(legacy) {
		t.Fatal("pivot encoding changed the key identity")
	}
	checkMcElieceOfficialDecap(t, legacy, v)
	expanded, err := legacy.ExportExpanded()
	if err != nil || !bytes.Equal(expanded, raw) {
		t.Fatalf("v0.3.0 expanded key did not round-trip: %v", err)
	}

	// A different 32-pivot pattern can be valid for an f set, but not here.
	binary.LittleEndian.PutUint64(raw[32:40], 0x1fffffffe)
	rejectPivotMask(t, p, raw, pk)
}

func TestMcElieceRejectsShortPivotMask(t *testing.T) {
	t.Parallel()
	p := mceliece.McEliece348864f()
	v := loadMcElieceOfficialVectors(t, p)[0]
	sk, err := p.ImportSeed(v.Delta)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	raw, err := sk.ExportExpanded()
	if err != nil {
		t.Fatal(err)
	}
	binary.LittleEndian.PutUint64(raw[32:40], 0x7fffffff)
	pk, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	rejectPivotMask(t, p, raw, pk)
}

func rejectPivotMask(t *testing.T, p mceliece.Parameters, raw, pk []byte) {
	t.Helper()
	if key, err := p.ImportExpandedKey(raw, pk); !errors.Is(err, pqc.ErrInvalidKey) {
		if key != nil {
			key.Destroy()
		}
		t.Fatalf("import with invalid pivot mask: %v", err)
	}
}
