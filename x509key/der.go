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

// marshalTLV encodes a canonical DER TLV with tag and body.
func marshalTLV(tag byte, body []byte) ([]byte, error) {
	return marshalTLVWithLen(tag, body, len(body))
}

func marshalTLVWithLen(tag byte, body []byte, bodyLen int) ([]byte, error) {
	var hdr [6]byte
	hdrLen, totalLen, ok := encodeDERTLVHeaderCore(&hdr, tag, bodyLen)
	if !ok || bodyLen != len(body) {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, 0, totalLen)
	out = append(out, hdr[:hdrLen]...)
	return append(out, body...), nil
}
