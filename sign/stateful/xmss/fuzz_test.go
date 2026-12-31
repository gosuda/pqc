package xmss_test

import (
	"crypto/fips140"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
	"gosuda.org/pqc/sign/stateful/statefultest"
	"gosuda.org/pqc/sign/stateful/xmss"
)

const (
	fuzzXMSSBlobPrefix = 4 + 32 // parameter ID, key ID
	fuzzXMSSPayloadLen = 3 * 32
)

var xmssFuzzSets = [...]struct {
	params xmss.Parameters
	id     uint32
}{
	{xmss.XMSSSHA2_10_256(), 0x00000001},
	{xmss.XMSSSHAKE_10_256(), 0x00000007},
	{xmss.XMSSSHAKE256_10_256(), 0x00000010},
	{xmss.XMSSMTSHA2_20_4_256(), 0x80000002},
	{xmss.XMSSMTSHAKE256_20_4_256(), 0x8000002a},
}

func FuzzXMSSVerifyAndBlob(f *testing.F) {
	seedXMSSFuzzCorpus(f)
	store := statefultest.NewMemStateStore()
	var wrapKey [statecore.WrapKeySize]byte
	f.Fuzz(func(t *testing.T, pk, sig, data []byte) {
		if max(len(pk), len(sig), len(data)) > 16<<10 {
			return
		}
		for _, set := range xmssFuzzSets {
			if key, err := xmss.NewPublicKey(set.params, pk); err == nil {
				_ = xmss.Verify(key, data, sig)
			}
		}
		if !fips140.Enforced() {
			fuzzXMSSBlob(t, store, wrapKey[:], data)
		}
	})
}

func seedXMSSFuzzCorpus(f *testing.F) {
	f.Helper()
	pk, pkErr := base64.StdEncoding.DecodeString(strictPublicKey)
	sig, sigErr := base64.StdEncoding.DecodeString(strictSignature)
	if pkErr != nil || sigErr != nil {
		f.Fatalf("decode XMSS verification fixture: public key %v, signature %v", pkErr, sigErr)
	}
	msg := []byte(strictMessage)
	f.Add(pk, sig, msg)
	f.Add(pk[:len(pk)-1], sig, msg)
	f.Add(pk, sig[:len(sig)-1], msg)
	f.Add([]byte{}, []byte{}, []byte{})
	// Correct GPQS framing and scheme, but no valid authentication tag.
	f.Add([]byte{}, []byte{}, append([]byte("GPQS\x01\x00\x32"), make([]byte, 65)...))
	f.Add([]byte{}, []byte{}, make([]byte, fuzzXMSSBlobPrefix+fuzzXMSSPayloadLen)) // unknown parameter ID
	for _, set := range xmssFuzzSets {
		// Valid OID and signature layout (including XMSS^MT layers), but no
		// authentic signature. No key generation is needed at startup.
		pk := make([]byte, set.params.PublicKeySize())
		binary.BigEndian.PutUint32(pk, set.id&0x7fffffff)
		sig := make([]byte, set.params.SignatureSize())
		data := make([]byte, fuzzXMSSBlobPrefix+fuzzXMSSPayloadLen)
		binary.BigEndian.PutUint32(data, set.id)
		f.Add(pk, sig, data)
		f.Add([]byte{}, []byte{}, data[:len(data)-1]) // authenticated, wrong payload size
		if set.id>>31 != 0 {
			badIndex := slices.Clone(sig)
			badIndex[0] = 0x10 // 2^20, one past the largest XMSS^MT index
			f.Add(pk, badIndex, msg)
		}
	}
}

func fuzzXMSSBlob(t *testing.T, store *statefultest.MemStateStore, wrapKey, data []byte) {
	t.Helper()
	openXMSSFuzzBlob(t, store, wrapKey, data)
	if len(data) <= fuzzXMSSBlobPrefix {
		return
	}
	hdr := statecore.BlobHeader{SchemeID: statecore.SchemeXMSS, ParamID: binary.BigEndian.Uint32(data)}
	copy(hdr.KeyID[:], data[4:fuzzXMSSBlobPrefix])
	payload := data[fuzzXMSSBlobPrefix:]
	sealed, err := statecore.SealKeyBlob(wrapKey, hdr, payload)
	if err != nil {
		t.Fatalf("seal XMSS fuzz payload: %v", err)
	}
	want := pqc.ErrInvalidKey
	for _, set := range xmssFuzzSets {
		if hdr.ParamID == set.id && len(payload) == fuzzXMSSPayloadLen {
			want = pqc.ErrStateNotFound
			break
		}
	}
	if err := openXMSSFuzzBlob(t, store, wrapKey, sealed); !errors.Is(err, want) {
		t.Fatalf("open authenticated XMSS blob: got %v, want %v", err, want)
	}
}

func openXMSSFuzzBlob(t *testing.T, store *statefultest.MemStateStore, wrapKey, blob []byte) error {
	t.Helper()
	// The empty store stops opens at Current, before payload unpacking and
	// O(2^h) Merkle reconstruction, keeping each iteration bounded.
	key, err := xmss.OpenPrivateKey(t.Context(), blob, store, wrapKey)
	if key != nil {
		key.Destroy()
		t.Fatal("OpenPrivateKey returned an XMSS key from an empty store")
	}
	if err == nil {
		t.Fatal("OpenPrivateKey accepted an XMSS blob with no stored state")
	}
	return err
}
