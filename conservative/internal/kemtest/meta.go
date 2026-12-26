// Package kemtest provides META.yml digest verification and deterministic test-vector
// stream helpers for Tier 2 conservative packages. Deterministic KEM encapsulation lives
// in kat_pqckat.go behind the pqckat build tag.
package kemtest

import (
	"crypto/sha256"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"os"
	"strings"

	"gosuda.org/pqc"
)

// TestVectorIterations is the normative count of deterministic KAT rounds for META.yml testvectors-sha256.
const TestVectorIterations = 100

// ComputeSigTestVectorsSHA256 implements the normative META.yml testvectors-sha256 transcript
// over 100 deterministic signature rounds.
func ComputeSigTestVectorsSHA256(
	scheme string,
	keySeedLen, msgLen int,
	round func(keySeed, msg []byte) (pk, sig []byte, err error),
) ([32]byte, error) {
	var zero [32]byte
	if round == nil || keySeedLen <= 0 || msgLen < 0 {
		return zero, pqc.ErrInvalidInput
	}
	stream := newTVStream(scheme)
	h := sha256.New()
	keySeed := make([]byte, keySeedLen)
	msg := make([]byte, msgLen)

	for range TestVectorIterations {
		_, _ = stream.Read(keySeed)
		_, _ = stream.Read(msg)
		pk, sig, err := round(keySeed, msg)
		if err != nil {
			return zero, err
		}
		writeLP64(h, pk)
		writeLP64(h, sig)
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out, nil
}

// VerifyMetaDigest parses testvectors-sha256 from metaPath and verifies it equals got.
func VerifyMetaDigest(metaPath string, got [32]byte) error {
	raw, err := os.ReadFile(metaPath) //nolint:gosec // test helper reads package META.yml
	if err != nil {
		return err
	}
	gotHex := hex.EncodeToString(got[:])
	for line := range strings.SplitSeq(string(raw), "\n") {
		key, val, ok := strings.Cut(strings.TrimSpace(line), ":")
		if !ok || strings.TrimSpace(key) != "testvectors-sha256" {
			continue
		}
		wantHex := strings.TrimSpace(val)
		if wantHex != gotHex {
			return fmt.Errorf("%s: testvectors-sha256 = %s, want %s", metaPath, gotHex, wantHex)
		}
		return nil
	}
	return fmt.Errorf("%s: missing testvectors-sha256 field", metaPath)
}

func newTVStream(scheme string) *sha3.SHAKE {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.tv.v1"))
	var lp16 [2]byte
	binary.BigEndian.PutUint16(lp16[:], uint16(len(scheme)&0xFFFF))
	_, _ = xof.Write(lp16[:])
	_, _ = xof.Write([]byte(scheme))
	return xof
}

func writeLP64(w interface{ Write([]byte) (int, error) }, data []byte) {
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(data)))
	_, _ = w.Write(lp[:])
	_, _ = w.Write(data)
}
