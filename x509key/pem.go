package x509key

import (
	"bytes"
	"encoding/pem"
	"strings"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	pemTypePublicKey  = "PUBLIC KEY"
	pemTypePrivateKey = "PRIVATE KEY"
)

// MarshalPublicKeyPEM encodes pub as a PEM "PUBLIC KEY" block.
func MarshalPublicKeyPEM(pub any) ([]byte, error) {
	der, err := MarshalPKIXPublicKey(pub)
	if err != nil {
		return nil, err
	}
	return pem.EncodeToMemory(&pem.Block{Type: pemTypePublicKey, Bytes: der}), nil
}

func validStrictSinglePEM(pemBytes []byte, wantType string) bool {
	trimmed := bytes.TrimSpace(pemBytes)
	begin := "-----BEGIN " + wantType + "-----"
	end := "\n-----END " + wantType + "-----"
	if !bytes.HasPrefix(trimmed, []byte(begin+"\n")) && !bytes.HasPrefix(trimmed, []byte(begin+"\r\n")) {
		return false
	}
	if !bytes.HasSuffix(trimmed, []byte(end)) {
		return false
	}
	return bytes.Count(trimmed, []byte("-----BEGIN ")) == 1 && bytes.Count(trimmed, []byte("-----END ")) == 1
}

// ParsePublicKeyPEM strictly decodes a single PEM "PUBLIC KEY" block with no preamble or trailing data.
func ParsePublicKeyPEM(pemBytes []byte) (any, error) {
	if !validStrictSinglePEM(pemBytes, pemTypePublicKey) {
		return nil, pqc.ErrInvalidKey
	}
	blk, rest := pem.Decode(pemBytes)
	if blk == nil || blk.Type != pemTypePublicKey || len(blk.Headers) != 0 || strings.TrimSpace(string(rest)) != "" {
		return nil, pqc.ErrInvalidKey
	}
	return ParsePKIXPublicKey(blk.Bytes)
}

// MarshalPrivateKeyPEM encodes priv as a PEM "PRIVATE KEY" block.
//
//go:noinline
func MarshalPrivateKeyPEM(priv any) ([]byte, error) {
	der, err := MarshalPKCS8PrivateKey(priv)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(der)
	return pem.EncodeToMemory(&pem.Block{Type: pemTypePrivateKey, Bytes: der}), nil
}

// ParsePrivateKeyPEM strictly decodes a single PEM "PRIVATE KEY" block with no preamble or trailing data.
//
//go:noinline
func ParsePrivateKeyPEM(pemBytes []byte) (any, error) {
	if !validStrictSinglePEM(pemBytes, pemTypePrivateKey) {
		return nil, pqc.ErrInvalidKey
	}
	blk, rest := pem.Decode(pemBytes)
	if blk != nil {
		defer subtleext.ClearBytes(blk.Bytes)
	}
	if blk == nil || blk.Type != pemTypePrivateKey || len(blk.Headers) != 0 || strings.TrimSpace(string(rest)) != "" {
		return nil, pqc.ErrInvalidKey
	}
	return ParsePKCS8PrivateKey(blk.Bytes)
}
