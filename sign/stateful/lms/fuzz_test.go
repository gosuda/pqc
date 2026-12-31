package lms_test

import (
	"crypto/fips140"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
	"gosuda.org/pqc/sign/stateful/lms"
	"gosuda.org/pqc/sign/stateful/statefultest"
)

const fuzzLMSBlobPrefix = 4 + 32 // parameter ID, key ID

type lmsFuzzParams struct {
	params lms.Parameters
	id     uint32
	m, h   int
}

var lmsFuzzSets = [...]lmsFuzzParams{
	{lms.LMSSHA256M32H5W8(), 0x01005004, 32, 5},
	{lms.LMSSHA256M32H10W4(), 0x01006003, 32, 10},
	{lms.LMSSHA256M24H5W8(), 0x0100a008, 24, 5},
	{lms.LMSSHAKE256M32H5W4(), 0x0100f00b, 32, 5},
	{lms.HSS2LevelSHA256M32H5W8(), 0x02005004, 32, 5},
}

func FuzzLMSVerifyAndBlob(f *testing.F) {
	seedLMSFuzzCorpus(f)
	store := statefultest.NewMemStateStore()
	var wrapKey [statecore.WrapKeySize]byte
	f.Fuzz(func(t *testing.T, pk, sig, data []byte) {
		if max(len(pk), len(sig), len(data)) > 16<<10 {
			return
		}
		for _, set := range lmsFuzzSets {
			if key, err := lms.NewPublicKey(set.params, pk); err == nil {
				_ = lms.Verify(key, data, sig)
			}
		}
		if !fips140.Enforced() {
			fuzzLMSBlob(t, store, wrapKey[:], data)
		}
	})
}

func seedLMSFuzzCorpus(f *testing.F) {
	f.Helper()
	pk, pkErr := base64.StdEncoding.DecodeString(strictPublicKey)
	sig, sigErr := base64.StdEncoding.DecodeString(strictSignature)
	if pkErr != nil || sigErr != nil {
		f.Fatalf("decode LMS verification fixture: public key %v, signature %v", pkErr, sigErr)
	}
	msg := []byte(strictMessage)
	f.Add(pk, sig, msg)
	f.Add(pk[:len(pk)-1], sig, msg)
	f.Add(pk, sig[:len(sig)-1], msg)
	f.Add([]byte{}, []byte{}, []byte{})
	// Correct GPQS framing and scheme, but no valid authentication tag.
	f.Add([]byte{}, []byte{}, append([]byte("GPQS\x01\x00\x31"), make([]byte, 65)...))
	f.Add([]byte{}, []byte{}, make([]byte, fuzzLMSBlobPrefix+16+32)) // unknown parameter ID
	for _, set := range lmsFuzzSets {
		pk, sig := lmsFuzzWireSeed(set)
		data := make([]byte, fuzzLMSBlobPrefix+16+set.m)
		binary.BigEndian.PutUint32(data, set.id)
		f.Add(pk, sig, data)
		f.Add([]byte{}, []byte{}, data[:len(data)-1]) // authenticated, wrong payload size
		if set.id>>24 > 1 {
			badChain := slices.Clone(sig)
			binary.BigEndian.PutUint32(badChain, 2) // claims an extra signed public key
			f.Add(pk, badChain, msg)
		}
	}
}

// Supply well-framed verification inputs for all supported parameter sets
// without generating keys. These signatures do not authenticate.
func lmsFuzzWireSeed(set lmsFuzzParams) ([]byte, []byte) {
	pk := make([]byte, set.params.PublicKeySize())
	sig := make([]byte, set.params.SignatureSize())
	lmsType, otsType := (set.id>>12)&0xfff, set.id&0xfff
	treePK, treeSig := pk, sig
	if levels := set.id >> 24; levels > 1 {
		binary.BigEndian.PutUint32(pk, levels)
		binary.BigEndian.PutUint32(sig, levels-1)
		treePK = pk[4:]
		treeSig = sig[4 : 4+(len(sig)-4-len(treePK))/2]
		childKeyOff := 4 + len(treeSig)
		binary.BigEndian.PutUint32(sig[childKeyOff:], lmsType)
		binary.BigEndian.PutUint32(sig[childKeyOff+4:], otsType)
		lmsFuzzSigHeader(set, sig[childKeyOff+len(treePK):])
	}
	binary.BigEndian.PutUint32(treePK, lmsType)
	binary.BigEndian.PutUint32(treePK[4:], otsType)
	lmsFuzzSigHeader(set, treeSig)
	return pk, sig
}

func lmsFuzzSigHeader(set lmsFuzzParams, sig []byte) {
	binary.BigEndian.PutUint32(sig[4:], set.id&0xfff)
	binary.BigEndian.PutUint32(sig[len(sig)-set.h*set.m-4:], (set.id>>12)&0xfff)
}

func fuzzLMSBlob(t *testing.T, store *statefultest.MemStateStore, wrapKey, data []byte) {
	t.Helper()
	openLMSFuzzBlob(t, store, wrapKey, data)
	if len(data) <= fuzzLMSBlobPrefix {
		return
	}
	hdr := statecore.BlobHeader{SchemeID: statecore.SchemeLMS, ParamID: binary.BigEndian.Uint32(data)}
	copy(hdr.KeyID[:], data[4:fuzzLMSBlobPrefix])
	payload := data[fuzzLMSBlobPrefix:]
	sealed, err := statecore.SealKeyBlob(wrapKey, hdr, payload)
	if err != nil {
		t.Fatalf("seal LMS fuzz payload: %v", err)
	}
	want := pqc.ErrInvalidKey
	for _, set := range lmsFuzzSets {
		if hdr.ParamID == set.id && len(payload) == 16+set.m {
			want = pqc.ErrStateNotFound
			break
		}
	}
	if err := openLMSFuzzBlob(t, store, wrapKey, sealed); !errors.Is(err, want) {
		t.Fatalf("open authenticated LMS blob: got %v, want %v", err, want)
	}
}

func openLMSFuzzBlob(t *testing.T, store *statefultest.MemStateStore, wrapKey, blob []byte) error {
	t.Helper()
	// The empty store stops opens at Current, before payload unpacking and
	// O(2^h) Merkle reconstruction, keeping each iteration bounded.
	key, err := lms.OpenPrivateKey(t.Context(), blob, store, wrapKey)
	if key != nil {
		key.Destroy()
		t.Fatal("OpenPrivateKey returned an LMS key from an empty store")
	}
	if err == nil {
		t.Fatal("OpenPrivateKey accepted an LMS blob with no stored state")
	}
	return err
}
