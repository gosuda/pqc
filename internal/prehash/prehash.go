package prehash

import (
	"crypto/fips140"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
)

// OIDSize is the fixed DER length of every NIST CSOR hashAlgs OID used in FIPS 204 and FIPS 205.
const OIDSize = 11

var oidPrefix = [10]byte{0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02}

var oidFinalByte = [13]byte{
	pqc.PreHashNone:       0x00,
	pqc.PreHashSHA224:     0x04,
	pqc.PreHashSHA256:     0x01,
	pqc.PreHashSHA384:     0x02,
	pqc.PreHashSHA512:     0x03,
	pqc.PreHashSHA512_224: 0x05,
	pqc.PreHashSHA512_256: 0x06,
	pqc.PreHashSHA3_224:   0x07,
	pqc.PreHashSHA3_256:   0x08,
	pqc.PreHashSHA3_384:   0x09,
	pqc.PreHashSHA3_512:   0x0A,
	pqc.PreHashSHAKE128:   0x0B,
	pqc.PreHashSHAKE256:   0x0C,
}

// OID returns the 11-byte DER-encoded NIST CSOR OID for ph.
func OID(ph pqc.PreHash) ([OIDSize]byte, error) {
	var out [OIDSize]byte
	if ph == pqc.PreHashNone || int(ph) >= len(oidFinalByte) {
		return out, pqc.ErrUnsupportedHash
	}
	copy(out[:10], oidPrefix[:])
	out[10] = oidFinalByte[ph]
	return out, nil
}

// Sum computes the normative FIPS 204/205 pre-hash digest of msg into dst and returns the populated subslice.
func Sum(dst *[64]byte, ph pqc.PreHash, msg []byte) ([]byte, error) {
	switch ph {
	case pqc.PreHashSHA224, pqc.PreHashSHA256, pqc.PreHashSHA384, pqc.PreHashSHA512,
		pqc.PreHashSHA512_224, pqc.PreHashSHA512_256:
		return sumSHA2(dst, ph, msg)
	case pqc.PreHashSHA3_224, pqc.PreHashSHA3_256, pqc.PreHashSHA3_384, pqc.PreHashSHA3_512,
		pqc.PreHashSHAKE128, pqc.PreHashSHAKE256:
		return sumSHA3(dst, ph, msg)
	default:
		return nil, pqc.ErrUnsupportedHash
	}
}

func sumSHA2(dst *[64]byte, ph pqc.PreHash, msg []byte) ([]byte, error) {
	switch ph {
	case pqc.PreHashSHA224:
		s := sha256.Sum224(msg)
		copy(dst[:28], s[:])
		return dst[:28], nil
	case pqc.PreHashSHA256:
		s := sha256.Sum256(msg)
		copy(dst[:32], s[:])
		return dst[:32], nil
	case pqc.PreHashSHA384:
		s := sha512.Sum384(msg)
		copy(dst[:48], s[:])
		return dst[:48], nil
	case pqc.PreHashSHA512:
		s := sha512.Sum512(msg)
		copy(dst[:64], s[:])
		return dst[:64], nil
	case pqc.PreHashSHA512_224:
		s := sha512.Sum512_224(msg)
		copy(dst[:28], s[:])
		return dst[:28], nil
	case pqc.PreHashSHA512_256:
		s := sha512.Sum512_256(msg)
		copy(dst[:32], s[:])
		return dst[:32], nil
	default:
		return nil, pqc.ErrUnsupportedHash
	}
}

func sumSHA3(dst *[64]byte, ph pqc.PreHash, msg []byte) ([]byte, error) {
	switch ph {
	case pqc.PreHashSHA3_224:
		s := sha3.Sum224(msg)
		copy(dst[:28], s[:])
		return dst[:28], nil
	case pqc.PreHashSHA3_256:
		s := sha3.Sum256(msg)
		copy(dst[:32], s[:])
		return dst[:32], nil
	case pqc.PreHashSHA3_384:
		s := sha3.Sum384(msg)
		copy(dst[:48], s[:])
		return dst[:48], nil
	case pqc.PreHashSHA3_512:
		s := sha3.Sum512(msg)
		copy(dst[:64], s[:])
		return dst[:64], nil
	case pqc.PreHashSHAKE128:
		if fips140.Enabled() {
			s := sha3.NewSHAKE128()
			_, _ = s.Write(msg)
			_, _ = s.Read(dst[:32])
			return dst[:32], nil
		}
		s := keccak.NewSHAKE128()
		s.Write(msg)
		s.Read(dst[:32])
		s.Zeroize()
		return dst[:32], nil
	case pqc.PreHashSHAKE256:
		if fips140.Enabled() {
			s := sha3.NewSHAKE256()
			_, _ = s.Write(msg)
			_, _ = s.Read(dst[:64])
			return dst[:64], nil
		}
		keccak.SumSHAKE256(dst[:64], msg)
		return dst[:64], nil
	default:
		return nil, pqc.ErrUnsupportedHash
	}
}
