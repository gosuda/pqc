package hpke

import (
	"crypto/fips140"
	"crypto/hkdf"
	"crypto/sha256"
	"crypto/sha3"
	"crypto/sha512"
	"encoding/binary"
	"hash"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

const turboSHAKEDomainSep uint8 = 0x1F

// KDF identifies an RFC 9180bis / draft-ietf-hpke-pq Key Derivation Function.
type KDF struct {
	id uint16
}

type kdfOp struct {
	ver    string
	sid    []byte
	salt   []byte
	ikm    []byte
	label  string
	ctx    []byte
	length uint16
}

// HKDFSHA256 returns the HKDF-SHA256 KDF (0x0001).
func HKDFSHA256() KDF { return KDF{id: pqc.KDFIDHKDFSHA256} }

// HKDFSHA384 returns the HKDF-SHA384 KDF (0x0002).
func HKDFSHA384() KDF { return KDF{id: pqc.KDFIDHKDFSHA384} }

// HKDFSHA512 returns the HKDF-SHA512 KDF (0x0003).
func HKDFSHA512() KDF { return KDF{id: pqc.KDFIDHKDFSHA512} }

// SHAKE128 returns the one-stage SHAKE128 KDF (0x0010).
func SHAKE128() KDF { return KDF{id: pqc.KDFIDSHAKE128} }

// SHAKE256 returns the one-stage SHAKE256 KDF (0x0011).
func SHAKE256() KDF { return KDF{id: pqc.KDFIDSHAKE256} }

// TurboSHAKE128 returns the one-stage TurboSHAKE128 KDF (0x0012).
func TurboSHAKE128() KDF { return KDF{id: pqc.KDFIDTurboSHAKE128} }

// TurboSHAKE256 returns the one-stage TurboSHAKE256 KDF (0x0013).
func TurboSHAKE256() KDF { return KDF{id: pqc.KDFIDTurboSHAKE256} }

// NewKDF returns the KDF for id, or ErrUnsupportedSuite if unknown.
func NewKDF(id uint16) (KDF, error) {
	k := KDF{id: id}
	if !k.valid() {
		return KDF{}, pqc.ErrUnsupportedSuite
	}
	return k, nil
}

func (k KDF) valid() bool { return k.Size() > 0 }

// ID returns the 16-bit RFC 9180bis KDF identifier.
func (k KDF) ID() uint16 { return k.id }

// OneStage reports whether k is a one-stage XOF KDF (SHAKE or TurboSHAKE).
func (k KDF) OneStage() bool {
	switch k.id {
	case pqc.KDFIDSHAKE128, pqc.KDFIDSHAKE256, pqc.KDFIDTurboSHAKE128, pqc.KDFIDTurboSHAKE256:
		return true
	default:
		return false
	}
}

// Size returns the digest / exporter secret size Nh in bytes.
func (k KDF) Size() int {
	switch k.id {
	case pqc.KDFIDHKDFSHA256, pqc.KDFIDSHAKE128, pqc.KDFIDTurboSHAKE128:
		return 32
	case pqc.KDFIDHKDFSHA384:
		return 48
	case pqc.KDFIDHKDFSHA512, pqc.KDFIDSHAKE256, pqc.KDFIDTurboSHAKE256:
		return 64
	default:
		return 0
	}
}

func (k KDF) hashFunc() func() hash.Hash {
	switch k.id {
	case pqc.KDFIDHKDFSHA256:
		return sha256.New
	case pqc.KDFIDHKDFSHA384:
		return sha512.New384
	case pqc.KDFIDHKDFSHA512:
		return sha512.New
	default:
		return nil
	}
}

func (k KDF) labeledExtract(op kdfOp) ([]byte, error) {
	hf := k.hashFunc()
	if hf == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	labeledIKM := make([]byte, 0, len(op.ver)+len(op.sid)+len(op.label)+len(op.ikm))
	labeledIKM = append(labeledIKM, op.ver...)
	labeledIKM = append(labeledIKM, op.sid...)
	labeledIKM = append(labeledIKM, op.label...)
	labeledIKM = append(labeledIKM, op.ikm...)
	defer subtleext.ClearBytes(labeledIKM)
	return hkdf.Extract(hf, labeledIKM, op.salt)
}

func (k KDF) labeledExpand(op kdfOp) ([]byte, error) {
	hf := k.hashFunc()
	if hf == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	if int(op.length) > 255*k.Size() {
		return nil, pqc.ErrInvalidInput
	}
	labeledInfo := make([]byte, 0, 2+len(op.ver)+len(op.sid)+len(op.label)+len(op.ctx))
	labeledInfo = binary.BigEndian.AppendUint16(labeledInfo, op.length)
	labeledInfo = append(labeledInfo, op.ver...)
	labeledInfo = append(labeledInfo, op.sid...)
	labeledInfo = append(labeledInfo, op.label...)
	labeledInfo = append(labeledInfo, op.ctx...)
	return hkdf.Expand(hf, op.ikm, string(labeledInfo), int(op.length))
}

func labeledDeriveStdSHAKE(s *sha3.SHAKE, op kdfOp, labelLenBuf, outLenBuf [2]byte) []byte {
	defer s.Reset()
	_, _ = s.Write(op.ikm)
	_, _ = s.Write([]byte(op.ver))
	_, _ = s.Write(op.sid)
	_, _ = s.Write(labelLenBuf[:])
	_, _ = s.Write([]byte(op.label))
	_, _ = s.Write(outLenBuf[:])
	_, _ = s.Write(op.ctx)
	out := make([]byte, op.length)
	_, _ = s.Read(out)
	return out
}

func (k KDF) labeledDeriveFIPS(op kdfOp, labelLenBuf, outLenBuf [2]byte) ([]byte, bool) {
	switch k.id {
	case pqc.KDFIDSHAKE128:
		return labeledDeriveStdSHAKE(sha3.NewSHAKE128(), op, labelLenBuf, outLenBuf), true
	case pqc.KDFIDSHAKE256:
		return labeledDeriveStdSHAKE(sha3.NewSHAKE256(), op, labelLenBuf, outLenBuf), true
	default:
		return nil, false
	}
}

func (k KDF) labeledDerive(op kdfOp) ([]byte, error) {
	labelLen, err := toUint16Len(len(op.label))
	if err != nil {
		return nil, err
	}
	var labelLenBuf, outLenBuf [2]byte
	binary.BigEndian.PutUint16(labelLenBuf[:], labelLen)
	binary.BigEndian.PutUint16(outLenBuf[:], op.length)

	if fips140.Enabled() {
		if out, ok := k.labeledDeriveFIPS(op, labelLenBuf, outLenBuf); ok {
			return out, nil
		}
	}

	var s keccak.Sponge
	switch k.id {
	case pqc.KDFIDSHAKE128:
		s = keccak.NewSHAKE128()
	case pqc.KDFIDSHAKE256:
		s = keccak.NewSHAKE256()
	case pqc.KDFIDTurboSHAKE128:
		s = keccak.NewTurboSHAKE128(turboSHAKEDomainSep)
	case pqc.KDFIDTurboSHAKE256:
		s = keccak.NewTurboSHAKE256(turboSHAKEDomainSep)
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
	defer s.Zeroize()

	out := make([]byte, op.length)
	s.Write(op.ikm)
	s.Write([]byte(op.ver))
	s.Write(op.sid)
	s.Write(labelLenBuf[:])
	s.Write([]byte(op.label))
	s.Write(outLenBuf[:])
	s.Write(op.ctx)
	s.Read(out)
	return out, nil
}
