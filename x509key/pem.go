package x509key

import (
	"bytes"
	"encoding/base64"
	"slices"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	pemTypePublicKey  = "PUBLIC KEY"
	pemTypePrivateKey = "PRIVATE KEY"
)

// MarshalPublicPEM encodes pk as one PEM PUBLIC KEY block, with LF endings.
func (c Codec[P, S]) MarshalPublicPEM(pk P) ([]byte, error) {
	der, err := c.MarshalSPKI(pk)
	if err != nil {
		return nil, err
	}
	return encodeKeyPEM(der, pemTypePublicKey), nil
}

// ParsePublicPEM parses one PEM PUBLIC KEY block with no headers or extra text.
func (c Codec[P, S]) ParsePublicPEM(text []byte) (P, error) {
	var zero P
	if err := c.ready(); err != nil {
		return zero, err
	}
	der, err := decodeKeyPEM(text, pemTypePublicKey, maxSPKIDER)
	if err != nil {
		return zero, err
	}
	return c.ParseSPKI(der)
}

// MarshalPrivatePEM encodes sk as one PEM PRIVATE KEY block using Canonical
// material. The caller owns and clears the returned private key bytes.
func (c Codec[P, S]) MarshalPrivatePEM(sk S) ([]byte, error) {
	return c.MarshalPrivatePEMWithOptions(sk, PrivateOptions{})
}

// MarshalPrivatePEMWithOptions encodes sk as one PEM PRIVATE KEY block using
// the requested material. The caller owns and clears the returned bytes.
func (c Codec[P, S]) MarshalPrivatePEMWithOptions(sk S, opts PrivateOptions) ([]byte, error) {
	der, err := c.MarshalPKCS8WithOptions(sk, opts)
	if err != nil {
		return nil, err
	}
	return encodePrivatePEM(der), nil
}

//go:noinline
func encodePrivatePEM(der []byte) []byte {
	defer subtleext.ClearBytes(der)
	var out []byte
	secretmem.Do(func() {
		out = encodeKeyPEM(der, pemTypePrivateKey)
	})
	return out
}

// ParsePrivatePEM parses one PEM PRIVATE KEY block with no headers or extra
// text. It does not retain or clear text.
func (c Codec[P, S]) ParsePrivatePEM(text []byte) (S, error) {
	var zero S
	if err := c.ready(); err != nil {
		return zero, err
	}
	var der []byte
	var err error
	secretmem.Do(func() {
		der, err = decodeKeyPEM(text, pemTypePrivateKey, maxPKCS8DER)
	})
	if err != nil {
		return zero, err
	}
	defer clearPrivateDER(der)
	return c.ParsePKCS8(der)
}

//go:noinline
func clearPrivateDER(der []byte) {
	subtleext.ClearBytes(der)
}

// Encode straight into the returned buffer. Growing an intermediate buffer
// could leave discarded copies of a private key.
func encodeKeyPEM(der []byte, label string) []byte {
	const rawPerLine = 48 // 64 base64 characters.
	header := "-----BEGIN " + label + "-----\n"
	footer := "-----END " + label + "-----\n"
	enc := base64.StdEncoding
	lines := (len(der) + rawPerLine - 1) / rawPerLine
	var text []byte
	text = slices.Grow(text, len(header)+enc.EncodedLen(len(der))+lines+len(footer))
	text = append(text, header...)
	for len(der) > rawPerLine {
		text = enc.AppendEncode(text, der[:rawPerLine])
		text = append(text, '\n')
		der = der[rawPerLine:]
	}
	text = enc.AppendEncode(text, der)
	text = append(text, '\n')
	return append(text, footer...)
}

func pemBody(text []byte, label string) ([]byte, bool) {
	begin, rest, ok := bytes.Cut(bytes.TrimSpace(text), []byte{'\n'})
	if !ok || string(bytes.TrimSuffix(begin, []byte{'\r'})) != "-----BEGIN "+label+"-----" {
		return nil, false
	}
	return bytes.CutSuffix(rest, []byte("\n-----END "+label+"-----"))
}

// pemBodySize accepts LF and CRLF, not bare CR. The base64 decoder checks
// that the remaining bytes are in the alphabet.
func pemBodySize(body []byte) (int, bool) {
	cr := bytes.Count(body, []byte{'\r'})
	if cr != 0 && cr != bytes.Count(body, []byte("\r\n")) {
		return 0, false
	}
	return len(body) - cr - bytes.Count(body, []byte{'\n'}), true
}

// Base64 padding leaves either two or four unused bits in the last digit.
// The decoder checks syntax; require those bits to be zero as well.
func canonicalPEMPadding(body []byte) bool {
	body = bytes.TrimRight(body, "\r\n")
	head, padded := bytes.CutSuffix(body, []byte{'='})
	if !padded {
		return true
	}
	head = bytes.TrimRight(head, "\r\n")
	alphabet := "AEIMQUYcgkosw048"
	if prev, twoPadding := bytes.CutSuffix(head, []byte{'='}); twoPadding {
		head = bytes.TrimRight(prev, "\r\n")
		alphabet = "AQgw"
	}
	return len(head) != 0 && bytes.IndexByte([]byte(alphabet), head[len(head)-1]) >= 0
}

//go:noinline
func decodeKeyPEM(text []byte, label string, maxDER int) ([]byte, error) {
	if len(text) > 2*maxDER {
		return nil, pqc.ErrInvalidKey
	}
	body, ok := pemBody(text, label)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	// The LF in the footer separator was consumed by pemBody.
	body = bytes.TrimSuffix(body, []byte{'\r'})
	size, ok := pemBodySize(body)
	enc := base64.StdEncoding
	if !ok || size == 0 || enc.DecodedLen(size) > maxDER || !canonicalPEMPadding(body) {
		return nil, pqc.ErrInvalidKey
	}
	der, err := enc.AppendDecode(nil, body)
	if err != nil {
		subtleext.ClearBytes(der)
		return nil, pqc.ErrInvalidKey
	}
	return der, nil
}
