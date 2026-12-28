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
	span, ok := parseDERHeaderSpanCore(src)
	if !ok {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	return span.Tag, src[span.ValStart:span.ValEnd], src[span.NextOffset:], nil
}

// readExactTLV reads a single strict canonical DER TLV expecting exactTag and zero trailing bytes.
func readExactTLV(src []byte, exactTag byte) ([]byte, error) {
	valStart, valEnd, ok := parseDERExactTLVCore(src, exactTag)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	return src[valStart:valEnd], nil
}

// readSmallNonNegInt parses a canonical DER INTEGER in [0, 127].
func readSmallNonNegInt(src []byte) (val int, rest []byte, err error) {
	v, nextOff, ok := parseDERSmallNonNegIntAtCore(src, 0, len(src))
	if !ok {
		return 0, nil, pqc.ErrInvalidKey
	}
	return v, src[nextOff:], nil
}

// appendDERLength appends a minimal canonical DER length for n >= 0.
func appendDERLength(dst []byte, n int) []byte {
	var buf [5]byte
	written, ok := encodeDERLengthCore(&buf, n)
	if !ok {
		return dst
	}
	return append(dst, buf[:written]...)
}

// marshalTLV encodes a canonical DER TLV with tag and body.
func marshalTLV(tag byte, body []byte) []byte {
	var hdr [6]byte
	hdrLen, totalLen, ok := encodeDERTLVHeaderCore(&hdr, tag, len(body))
	if !ok {
		out := make([]byte, 0, 5+len(body))
		out = append(out, tag)
		out = appendDERLength(out, len(body))
		return append(out, body...)
	}
	out := make([]byte, 0, totalLen)
	out = append(out, hdr[:hdrLen]...)
	return append(out, body...)
}
