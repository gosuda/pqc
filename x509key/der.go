package x509key

import "gosuda.org/pqc"

const (
	derTagInteger     byte = 0x02
	derTagBitString   byte = 0x03
	derTagOctetString byte = 0x04
	derTagOID         byte = 0x06
	derTagSequence    byte = 0x30
	derTagImplicit0   byte = 0x80
	derTagImplicit1   byte = 0x81
	derTagAttributes  byte = 0xA0
)

// readTLV reads one strict canonical DER Tag-Length-Value from src.
// Rejects indefinite lengths, non-minimal length encodings, and truncated values.
func readTLV(src []byte) (tag byte, val, rest []byte, err error) {
	if len(src) < 2 {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	tag = src[0]
	b1 := src[1]
	if b1 < 0x80 {
		l := int(b1)
		if len(src)-2 < l {
			return 0, nil, nil, pqc.ErrInvalidKey
		}
		return tag, src[2 : 2+l], src[2+l:], nil
	}
	numBytes := int(b1 & 0x7F)
	if numBytes == 0 || numBytes > 4 || len(src)-2 < numBytes {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	if src[2] == 0 {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	var l int
	for i := range numBytes {
		l = (l << 8) | int(src[2+i])
	}
	if l < 0x80 || len(src)-2-numBytes < l {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	start := 2 + numBytes
	return tag, src[start : start+l], src[start+l:], nil
}

// readExactTLV reads a single strict canonical DER TLV expecting exactTag and zero trailing bytes.
func readExactTLV(src []byte, exactTag byte) ([]byte, error) {
	tag, val, rest, err := readTLV(src)
	if err != nil || tag != exactTag || len(rest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	return val, nil
}

// readSmallNonNegInt parses a canonical DER INTEGER in [0, 127].
func readSmallNonNegInt(src []byte) (val int, rest []byte, err error) {
	tag, body, rest, err := readTLV(src)
	if err != nil || tag != derTagInteger || len(body) != 1 || body[0]&0x80 != 0 {
		return 0, nil, pqc.ErrInvalidKey
	}
	return int(body[0]), rest, nil
}

// appendDERLength appends a minimal canonical DER length for n >= 0.
func appendDERLength(dst []byte, n int) []byte {
	switch {
	case n < 0x80:
		return append(dst, byte(n))
	case n < 0x100:
		return append(dst, 0x81, byte(n))
	case n < 0x10000:
		return append(dst, 0x82, byte(n>>8), byte(n))
	case n < 0x1000000:
		return append(dst, 0x83, byte(n>>16), byte(n>>8), byte(n))
	default:
		return append(dst, 0x84, byte(n>>24), byte(n>>16), byte(n>>8), byte(n))
	}
}

// marshalTLV encodes a canonical DER TLV with tag and body.
func marshalTLV(tag byte, body []byte) []byte {
	out := make([]byte, 0, 5+len(body))
	out = append(out, tag)
	out = appendDERLength(out, len(body))
	return append(out, body...)
}
