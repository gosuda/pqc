package x509key

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestMarshalTLVCanonical(t *testing.T) {
	for _, size := range []int{0, 1, 127, 128, 255, 256, 65536} {
		body := bytes.Repeat([]byte{0x5A}, size)
		tlv, err := marshalTLV(derTagOctetString, body)
		if err != nil {
			t.Fatalf("marshalTLV(len=%d) err = %v", size, err)
		}
		got, err := readExactTLV(tlv, derTagOctetString)
		if err != nil || !bytes.Equal(got, body) {
			t.Fatalf("readExactTLV(len=%d) = (len=%d, %v)", size, len(got), err)
		}
	}
}

func TestMarshalTLVInvalidOrOversizeReturnsErrInvalidKey(t *testing.T) {
	for _, badLen := range []int{-1, derCoreMaxLen - 5, derCoreMaxLen} {
		if out, err := marshalTLVWithLen(derTagOctetString, nil, badLen); out != nil || !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("marshalTLVWithLen(len=%d) = (%v, %v), want (nil, ErrInvalidKey)", badLen, out, err)
		}
	}
}

func TestPrivateTagMarshalPropagatesErrorAndClearsRaw(t *testing.T) {
	sentinel := errors.New("export failed")
	if out, err := privateTag(derTagImplicit0).marshal(nil, sentinel); out != nil || !errors.Is(err, sentinel) {
		t.Fatalf("privateTag.marshal error = (%v, %v), want (nil, %v)", out, err, sentinel)
	}
	raw := []byte{1, 2, 3, 4}
	tlv, err := privateTag(derTagImplicit0).marshal(raw, nil)
	if err != nil || !bytes.Equal(tlv, []byte{derTagImplicit0, 4, 1, 2, 3, 4}) {
		t.Fatalf("privateTag.marshal valid = (%x, %v)", tlv, err)
	}
	for i, b := range raw {
		if b != 0 {
			t.Fatalf("privateTag.marshal did not clear raw[%d] = %#x", i, b)
		}
	}
}
