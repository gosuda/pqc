package statecore

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	var wrapKey [WrapKeySize]byte
	// An invalid scheme or malformed wire blob must not precede runtime rejection.
	if _, err := SealKeyBlob(wrapKey[:], BlobHeader{}, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("SealKeyBlob: err = %v, want ErrUnsupportedSuite", err)
	}
	if _, err := SealKeyBlob(nil, BlobHeader{}, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Errorf("SealKeyBlob without wrap key: err = %v, want ErrInvalidInput", err)
	}
	if _, _, _, err := OpenKeyBlob(nil, wrapKey[:], SchemeLMS); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("OpenKeyBlob: err = %v, want ErrUnsupportedSuite", err)
	}
	if _, _, _, err := OpenKeyBlob(nil, nil, SchemeLMS); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Errorf("OpenKeyBlob without wrap key: err = %v, want ErrInvalidKey", err)
	}
}

func TestBlobCoreSealOpenRoundTrip(t *testing.T) {
	wrapKey := bytes.Repeat([]byte{0x42}, WrapKeySize)
	var keyID [32]byte
	keyID[0] = 0xAA
	keyID[31] = 0x55
	hdr := BlobHeader{SchemeID: SchemeLMS, ParamID: 0x01005004, KeyID: keyID}
	pt := []byte("stateful-secret-material")

	blob, err := SealKeyBlob(wrapKey, hdr, pt)
	if err != nil {
		t.Fatalf("SealKeyBlob: %v", err)
	}
	gotParam, gotKeyID, gotPT, err := OpenKeyBlob(blob, wrapKey, SchemeLMS)
	if err != nil || gotParam != hdr.ParamID || gotKeyID != keyID || !bytes.Equal(gotPT, pt) {
		t.Fatalf("OpenKeyBlob mismatch: param=%#x keyID=%x pt=%q err=%v", gotParam, gotKeyID, gotPT, err)
	}
}

func TestBlobCoreRejections(t *testing.T) {
	wrapKey := bytes.Repeat([]byte{0x42}, WrapKeySize)
	hdr := BlobHeader{SchemeID: SchemeLMS, ParamID: 0x01005004}
	blob, err := SealKeyBlob(wrapKey, hdr, []byte("secret"))
	if err != nil {
		t.Fatalf("SealKeyBlob: %v", err)
	}
	if _, _, _, err := OpenKeyBlob(blob, wrapKey, SchemeXMSS); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("scheme mismatch err = %v, want ErrSuiteMismatch", err)
	}
	if _, _, _, err := OpenKeyBlob(blob, wrapKey[:16], SchemeLMS); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("short wrapKey err = %v, want ErrInvalidKey", err)
	}
	if _, _, _, err := OpenKeyBlob(blob[:blobHeaderSize+blobTagSize], wrapKey, SchemeLMS); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("truncated blob err = %v, want ErrOpenFailed", err)
	}
	badMagic := append([]byte(nil), blob...)
	badMagic[0] ^= 0x01
	if _, _, _, err := OpenKeyBlob(badMagic, wrapKey, SchemeLMS); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("bad magic err = %v, want ErrOpenFailed", err)
	}
	if _, err := SealKeyBlob(wrapKey, BlobHeader{SchemeID: 0x9999}, []byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown scheme seal err = %v, want ErrInvalidInput", err)
	}
}
