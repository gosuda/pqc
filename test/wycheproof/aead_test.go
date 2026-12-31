package wycheproof

import (
	"bytes"
	"encoding/hex"
	"errors"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/aead/aegis256"
	"gosuda.org/pqc/aead/aesgcmsiv"
)

type aeadCase struct {
	testCase
	Key hexBytes
	IV  hexBytes
	AAD hexBytes
	Msg hexBytes
	CT  hexBytes
	Tag hexBytes
}

type aeadGroup struct {
	KeySize int
	TagSize int
	Tests   []aeadCase
}

func TestAESGCMSIVVectors(t *testing.T) {
	active := 0
	full := runVectors(t, vectorFile{"aes_gcm_siv_test.json", 202}, func(g *aeadGroup) []aeadCase { return g.Tests },
		func(t *testing.T, g *aeadGroup, tc *aeadCase) {
			if g.KeySize != aesgcmsiv.KeySize*8 {
				return
			}
			active++
			checkAESGCMSIV(t, tc)
		})
	if full && active != 103 {
		t.Fatalf("executed %d AES-256-GCM-SIV vectors, want 103", active)
	}
}

func checkAESGCMSIV(t *testing.T, tc *aeadCase) {
	t.Helper()
	cipher, err := aesgcmsiv.New(tc.Key)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	defer cipher.Destroy()

	wire := slices.Concat(tc.CT, tc.Tag)
	opened, err := cipher.Open(nil, tc.IV, wire, tc.AAD)
	if len(tc.IV) != aesgcmsiv.NonceSize {
		checkAESGCMSIVInvalidNonce(t, cipher, tc, err)
		return
	}
	if tc.Result == "invalid" {
		if !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("Open with invalid ciphertext/tag: %v, want ErrOpenFailed", err)
		}
		return
	}
	if err != nil || !bytes.Equal(opened, tc.Msg) {
		t.Fatalf("Open = (%x, %v), want (%x, nil)", opened, err, tc.Msg)
	}
	if got := cipher.Seal(nil, tc.IV, tc.Msg, tc.AAD); !bytes.Equal(got, wire) {
		t.Fatalf("Seal = %x, want %x", got, wire)
	}
}

func checkAESGCMSIVInvalidNonce(t *testing.T, cipher pqc.AEAD, tc *aeadCase, openErr error) {
	t.Helper()
	if tc.Result != "invalid" {
		t.Fatal("wrong nonce length in a non-invalid vector")
	}
	if !errors.Is(openErr, pqc.ErrInvalidInput) {
		t.Fatalf("Open with wrong nonce length: %v, want ErrInvalidInput", openErr)
	}
	defer func() {
		if recover() == nil {
			t.Error("Seal did not panic with wrong nonce length")
		}
	}()
	cipher.Seal(nil, tc.IV, tc.Msg, tc.AAD)
}

func TestAESGCMSIVInvalidNonceSize(t *testing.T) {
	// Wycheproof has no nonce-length negatives at the pinned revision.
	checkAESGCMSIV(t, &aeadCase{
		testCase: testCase{Result: "invalid"},
		Key:      make(hexBytes, aesgcmsiv.KeySize),
		IV:       make(hexBytes, aesgcmsiv.NonceSize-1),
	})
}

func TestAEGIS256Vectors(t *testing.T) {
	zeroized := false
	full := runVectors(t, vectorFile{"aegis256_test.json", 472}, func(g *aeadGroup) []aeadCase { return g.Tests },
		func(t *testing.T, g *aeadGroup, tc *aeadCase) {
			if checkAEGIS256(t, g.TagSize, tc) {
				zeroized = true
			}
		})
	if full && !zeroized {
		t.Fatal("no invalid AEGIS-256 vector verified zeroization of nonempty plaintext")
	}
}

func checkAEGIS256(t *testing.T, tagBits int, tc *aeadCase) bool {
	t.Helper()
	if tagBits != 128 && tagBits != 256 {
		t.Fatalf("unsupported AEGIS-256 group tag size: %d bits", tagBits)
	}
	if len(tc.Key) != aegis256.KeySize || len(tc.IV) != aegis256.NonceSize {
		checkAEGIS256InvalidLengths(t, tc)
		return false
	}

	key := [aegis256.KeySize]byte(tc.Key)
	nonce := [aegis256.NonceSize]byte(tc.IV)
	cipher := aegis256.NewCipher(&key)
	defer cipher.Clear()
	sealed := sealAEGIS256(t, &cipher, &nonce, tc)
	got := aegisSeal{ct: sealed[:len(tc.Msg)], rawTag: sealed[len(tc.Msg):]}
	got.tag = got.rawTag
	if tagBits == 128 {
		folded := foldAEGISTag(got.rawTag)
		got.tag = folded[:]
	}
	open := func(dst, wire []byte) ([]byte, error) {
		return cipher.OpenRaw256(dst, &nonce, wire, tc.AAD)
	}
	if tc.Result == "valid" {
		checkAEGIS256Valid(t, tc, &got)
		opened, err := open(nil, sealed)
		if err != nil || !bytes.Equal(opened, tc.Msg) {
			t.Fatalf("OpenRaw256 = (%x, %v), want (%x, nil)", opened, err, tc.Msg)
		}
		return false
	}
	return checkAEGIS256Invalid(t, tc, &got, open)
}

func sealAEGIS256(t *testing.T, cipher *aegis256.Cipher, nonce *[aegis256.NonceSize]byte, tc *aeadCase) []byte {
	t.Helper()
	sealed, err := cipher.SealRaw256(nil, nonce, tc.Msg, tc.AAD)
	if err != nil {
		t.Fatalf("SealRaw256: %v", err)
	}
	if len(sealed) != len(tc.Msg)+aegis256.TagSize256 {
		t.Fatalf("SealRaw256 output length = %d, want %d", len(sealed), len(tc.Msg)+aegis256.TagSize256)
	}
	return sealed
}

type aegisSeal struct {
	ct, rawTag, tag []byte
}

func foldAEGISTag(rawTag []byte) [16]byte {
	// RFC 10032 §4.5 folds the two halves of the 256-bit tag.
	var tag [16]byte
	for i := range tag {
		tag[i] = rawTag[i] ^ rawTag[len(tag)+i]
	}
	return tag
}

func checkAEGIS256Valid(t *testing.T, tc *aeadCase, got *aegisSeal) {
	t.Helper()
	if !bytes.Equal(got.ct, tc.CT) || !bytes.Equal(got.tag, tc.Tag) {
		t.Fatalf("SealRaw256 (with %d-bit tag) = (%x, %x), want (%x, %x)", len(got.tag)*8, got.ct, got.tag, tc.CT, tc.Tag)
	}
}

func checkAEGIS256Invalid(t *testing.T, tc *aeadCase, got *aegisSeal, open func(dst, wire []byte) ([]byte, error)) bool {
	t.Helper()
	if len(tc.Tag) != len(got.tag) {
		// A 256-bit raw tag in a 128-bit group can be valid for the raw API.
		if len(tc.Tag) != aegis256.TagSize256 || !bytes.Equal(tc.Tag, got.rawTag) {
			_, err := open(nil, slices.Concat(tc.CT, tc.Tag))
			if !errors.Is(err, pqc.ErrOpenFailed) {
				t.Fatalf("OpenRaw256 with wrong tag length: %v, want ErrOpenFailed", err)
			}
		}
		return false
	}
	if slices.Contains(tc.Flags, "InvalidTagSize") {
		t.Fatalf("InvalidTagSize vector has the expected %d-byte tag", len(got.tag))
	}
	if bytes.Equal(got.tag, tc.Tag) && bytes.Equal(got.ct, tc.CT) {
		t.Fatal("invalid ciphertext and tag match SealRaw256 output")
	}
	return checkAEGIS256Zeroization(t, tc.CT, got.rawCandidate(tc.Tag), open)
}

func (s *aegisSeal) rawCandidate(tag []byte) []byte {
	if len(tag) == aegis256.TagSize256 {
		return tag
	}
	// Apply the folded tag's difference to one half of the raw tag. A
	// changed ciphertext alone has zero tag difference and is still rejected.
	for i := range s.tag {
		s.rawTag[i] ^= tag[i] ^ s.tag[i]
	}
	return s.rawTag
}

func checkAEGIS256Zeroization(t *testing.T, ct, tag []byte, open func(dst, wire []byte) ([]byte, error)) bool {
	t.Helper()
	backing := bytes.Repeat([]byte{0xaa}, len(ct))
	_, err := open(backing[:0], slices.Concat(ct, tag))
	if !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("OpenRaw256 with invalid ciphertext/tag: %v, want ErrOpenFailed", err)
	}
	for i, b := range backing {
		if b != 0 {
			t.Fatalf("OpenRaw256 left byte %d of the destination uncleared: %02x", i, b)
		}
	}
	return len(backing) > 0
}

func checkAEGIS256InvalidLengths(t *testing.T, tc *aeadCase) {
	t.Helper()
	if tc.Result != "invalid" {
		t.Fatal("wrong key or nonce length in a non-invalid vector")
	}
	cipher, err := aegis256.New(tc.Key)
	if len(tc.Key) != aegis256.KeySize {
		if !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("New with wrong key length: %v, want ErrInvalidKey", err)
		}
		return
	}
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	defer cipher.Destroy()
	_, err = cipher.Open(nil, tc.IV, slices.Concat(tc.CT, tc.Tag), tc.AAD)
	if !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Open with wrong nonce length: %v, want ErrInvalidInput", err)
	}
}

func TestAEGIS256RawTagAndInvalidSizes(t *testing.T) {
	// The pinned suite only has 128-bit tags and no length negatives.
	// Use the first AEGIS-256 known answer in RFC 10032 for the raw-tag case.
	decode := func(t *testing.T, s string) hexBytes {
		t.Helper()
		b, err := hex.DecodeString(s)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	valid := aeadCase{
		testCase: testCase{Result: "valid"},
		Key:      decode(t, "1001000000000000000000000000000000000000000000000000000000000000"),
		IV:       decode(t, "1000020000000000000000000000000000000000000000000000000000000000"),
		Msg:      make(hexBytes, 16),
		CT:       decode(t, "754fc3d8c973246dcc6d741412a4b236"),
		Tag:      decode(t, "1181a1d18091082bf0266f66297d167d2e68b845f61a3b0527d31fc7b7b89f13"),
	}
	t.Run("raw tag", func(t *testing.T) { checkAEGIS256(t, 256, &valid) })

	invalid := valid
	invalid.Result = "invalid"
	t.Run("key size", func(t *testing.T) {
		tc := invalid
		tc.Key = tc.Key[:len(tc.Key)-1]
		checkAEGIS256(t, 256, &tc)
	})
	t.Run("nonce size", func(t *testing.T) {
		tc := invalid
		tc.IV = tc.IV[:len(tc.IV)-1]
		checkAEGIS256(t, 256, &tc)
	})
	t.Run("truncated tag", func(t *testing.T) {
		tc := invalid
		tc.Tag = tc.Tag[:len(tc.Tag)-1]
		checkAEGIS256(t, 256, &tc)
	})
	t.Run("full raw tag in folded group", func(t *testing.T) {
		checkAEGIS256(t, 128, &invalid)
	})
	t.Run("modified raw tag", func(t *testing.T) {
		tc := invalid
		tc.Tag = slices.Clone(tc.Tag)
		tc.Tag[0] ^= 1
		checkAEGIS256(t, 256, &tc)
	})
	t.Run("modified ciphertext with unchanged folded tag", func(t *testing.T) {
		tc := invalid
		tc.CT = slices.Clone(tc.CT)
		tc.CT[0] ^= 1
		tc.Tag = decode(t, "3fe91994768b332ed7f570a19ec5896e")
		checkAEGIS256(t, 128, &tc)
	})
}
