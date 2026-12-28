package x509key_test

import (
	"testing"

	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/x509key"
)

const maxFuzzInput = 65536

func destroyIfClosable(v any) {
	if d, ok := v.(interface{ Destroy() }); ok {
		d.Destroy()
	}
}

func makeSeedKeys(f *testing.F) (*x448.PrivateKey, *mlkem.PrivateKey) {
	f.Helper()
	var xSeed [x448.SeedSize]byte
	for i := range xSeed {
		xSeed[i] = byte(i + 1)
	}
	xsk, err := x448.NewPrivateKey(xSeed[:])
	if err != nil {
		f.Fatalf("x448.NewPrivateKey: %v", err)
	}
	var mSeed [mlkem.SeedSize]byte
	for i := range mSeed {
		mSeed[i] = byte(i + 3)
	}
	msk, err := mlkem.NewPrivateKey(mlkem.MLKEM512(), mSeed[:])
	if err != nil {
		xsk.Destroy()
		f.Fatalf("mlkem.NewPrivateKey: %v", err)
	}
	return xsk, msk
}

func seedPKIXCorpus(f *testing.F) {
	f.Helper()
	xsk, msk := makeSeedKeys(f)
	defer xsk.Destroy()
	defer msk.Destroy()

	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated DER SEQUENCE.
	f.Add([]byte{0x30, 0x05, 0x30, 0x03})
	// Oversized 4-byte DER length prefix.
	f.Add([]byte{0x30, 0x84, 0xff, 0xff, 0xff, 0xff, 0x00})
	// Non-canonical indefinite length.
	f.Add([]byte{0x30, 0x80, 0x06, 0x03, 0x2a, 0x03, 0x04, 0x00, 0x00})
	// Unknown OID with unused-bits BIT STRING.
	f.Add([]byte{0x30, 0x0c, 0x30, 0x05, 0x06, 0x03, 0x2a, 0x03, 0x04, 0x03, 0x03, 0x01, 0xaa, 0xbb})

	if der, err := x509key.MarshalPKIXPublicKey(xsk.PublicKey()); err == nil {
		f.Add(der)
	}
	if der, err := x509key.MarshalPKIXPublicKey(msk.PublicKey()); err == nil {
		f.Add(der)
	}
	if pemBytes, err := x509key.MarshalPublicKeyPEM(xsk.PublicKey()); err == nil {
		f.Add(pemBytes)
	}
}

func seedPKCS8Corpus(f *testing.F) {
	f.Helper()
	xsk, msk := makeSeedKeys(f)
	defer xsk.Destroy()
	defer msk.Destroy()

	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated PKCS#8 envelope.
	f.Add([]byte{0x30, 0x06, 0x02, 0x01, 0x00})
	// Oversized ASN.1 length prefix.
	f.Add([]byte{0x30, 0x84, 0x7f, 0xff, 0xff, 0xff, 0x02, 0x01, 0x00})
	// Invalid PKCS#8 version (v2).
	f.Add([]byte{0x30, 0x0b, 0x02, 0x01, 0x02, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x6f})
	// Forbidden [0] Attributes tag.
	f.Add([]byte{0x30, 0x10, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x6f, 0x04, 0x00, 0xa0, 0x02, 0x05, 0x00})

	if der, err := x509key.MarshalPKCS8PrivateKey(xsk); err == nil {
		f.Add(der)
	}
	if der, err := x509key.MarshalPKCS8PrivateKey(msk); err == nil {
		f.Add(der)
	}
	if pemBytes, err := x509key.MarshalPrivateKeyPEM(xsk); err == nil {
		f.Add(pemBytes)
	}
}

func FuzzParsePublicKeyPKIX(f *testing.F) {
	seedPKIXCorpus(f)
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = x509key.ParsePKIXPublicKey(data)
		_, _ = x509key.ParsePublicKeyPEM(data)
	})
}

func FuzzParsePrivateKeyPKCS8(f *testing.F) {
	seedPKCS8Corpus(f)
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		if k, err := x509key.ParsePKCS8PrivateKey(data); err == nil {
			destroyIfClosable(k)
		}
		if k, err := x509key.ParsePrivateKeyPEM(data); err == nil {
			destroyIfClosable(k)
		}
	})
}
