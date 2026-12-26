package pqc

import "encoding/binary"

// WireVersion is the canonical binary format version for GPQC and GPQK headers.
const WireVersion uint8 = 0x01

const (
	fixedHeaderSize = 9
	keyHeaderSize   = 8
)

// Kind identifies the high-level wire packet family in FixedHeader.
type Kind uint8

// Packet Kind constants for GPQC FixedHeader.
const (
	KindSecretBox    Kind = 0x01
	KindSecretStream Kind = 0x02
	KindSealBox      Kind = 0x03
	KindSealStream   Kind = 0x04
	KindAuthBox      Kind = 0x05
	KindAuthStream   Kind = 0x06
	KindAuthBoxPSK   Kind = 0x07
)

// Flags carries bit flags in FixedHeader. Bits 2..7 are reserved and must be zero.
type Flags uint8

// FixedHeader bit flags.
const (
	FlagNone              Flags = 0x00
	FlagProvisionalSpec   Flags = 0x01
	FlagEphemeralDelegate Flags = 0x02
	FlagReservedMask      Flags = 0xFC
)

// KeyKind identifies the purpose of a GPQK serialized key.
type KeyKind uint8

// KeyKind constants for GPQK serialized box keys.
const (
	KeyKindSealPK         KeyKind = 0x01
	KeyKindSealSK         KeyKind = 0x02
	KeyKindAuthVK         KeyKind = 0x03
	KeyKindAuthSK         KeyKind = 0x04
	KeyKindSymKey         KeyKind = 0x05
	KeyKindAuthRecipPK    KeyKind = 0x06
	KeyKindAuthRecipSK    KeyKind = 0x07
	KeyKindAuthPSK        KeyKind = 0x08
	KeyKindAuthPSKRecipPK KeyKind = 0x09
	KeyKindAuthPSKRecipSK KeyKind = 0x0A
)

// SuiteID uniquely identifies an immutable cryptographic profile.
type SuiteID uint16

// Registered SuiteID constants across Tier 1 root and Tier 2 conservative suites.
const (
	// Symmetric secretbox suites (0x0001..0x0005).
	SuiteSecretBoxAEGIS256CMT        SuiteID = 0x0001
	SuiteSecretBoxXChaCha20CTX       SuiteID = 0x0002
	SuiteSecretBoxAES256GCMCTX       SuiteID = 0x0003
	SuiteSecretBoxAES256GCMSIVCTX    SuiteID = 0x0004
	SuiteSecretBoxAES256GCMSIVDetCTX SuiteID = 0x0005

	// Root serial cascaded sealbox suites (0x0111..0x0114).
	SuiteSealBoxX448MLKEM1024AEGIS256  SuiteID = 0x0111
	SuiteSealBoxP384MLKEM1024AES256GCM SuiteID = 0x0112
	SuiteSealBoxP521MLKEM1024AEGIS256  SuiteID = 0x0113
	SuiteSealBoxX448MLKEM1024XChaCha   SuiteID = 0x0114

	// Conservative ISO-frozen serial cascaded sealbox suites (0x0191..0x0193).
	SuiteSealBoxX448Frodo976          SuiteID = 0x0191
	SuiteSealBoxX448SNTRUP761Frodo976 SuiteID = 0x0192
	SuiteSealBoxX448McEliece460896    SuiteID = 0x0193

	// Root serial cascaded authbox suites (0x0211..0x0213).
	SuiteAuthBoxMLDSA87Ed448X448MLKEM1024 SuiteID = 0x0211
	SuiteAuthBoxMLDSA87Ed448P384MLKEM1024 SuiteID = 0x0212
	SuiteAuthBoxMLDSA87Ed448P521MLKEM1024 SuiteID = 0x0213

	// Root serial cascaded authbox/psk suites (0x0291..0x0292).
	SuiteAuthBoxPSKX448MLKEM1024AEGIS256  SuiteID = 0x0291
	SuiteAuthBoxPSKP384MLKEM1024AES256GCM SuiteID = 0x0292

	// Conservative 3-stage Category 5 provisional HQC-5 suites (0x8111..0x8212).
	SuiteSealBoxX448MLKEM1024HQC5              SuiteID = 0x8111
	SuiteSealBoxX448SNTRUP1013HQC5             SuiteID = 0x8112
	SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5  SuiteID = 0x8211
	SuiteAuthBoxMLDSA87Ed448X448SNTRUP1013HQC5 SuiteID = 0x8212
)

// AEADID identifies the symmetric CMT-4 AEAD construction bound to a suite.
type AEADID uint16

// Committing AEADID constants.
const (
	AEADNone                 AEADID = 0x0000
	AEADAEGIS256CMT          AEADID = 0x0001
	AEADXChaCha20Poly1305CTX AEADID = 0x0002
	AEADAES256GCMCTX         AEADID = 0x0003
	AEADAES256GCMSIVCTX      AEADID = 0x0004
	AEADAES256GCMSIVDetCTX   AEADID = 0x0005
)

// ClassicalKEMID identifies the Stage 0 classical ECDH/DH KEM in a serial cascaded IES suite.
type ClassicalKEMID uint8

// Stage 0 classical KEM identifiers for serial cascaded suites.
const (
	ClassicalKEMNone ClassicalKEMID = 0
	ClassicalKEMX448 ClassicalKEMID = 1
	ClassicalKEMP384 ClassicalKEMID = 2
	ClassicalKEMP521 ClassicalKEMID = 3
)

// String returns the canonical Stage 0 algorithm name used in KDF domain separation.
func (c ClassicalKEMID) String() string {
	switch c {
	case ClassicalKEMX448:
		return "X448"
	case ClassicalKEMP384:
		return "P-384"
	case ClassicalKEMP521:
		return "P-521"
	default:
		return "classical-kem-invalid"
	}
}

// PublicKeySize returns the encoded public key size in bytes, or 0 for invalid values.
func (c ClassicalKEMID) PublicKeySize() int {
	switch c {
	case ClassicalKEMX448:
		return 56
	case ClassicalKEMP384:
		return 97
	case ClassicalKEMP521:
		return 133
	default:
		return 0
	}
}

// SeedSize returns the derived Stage 0 seed/IKM size in bytes, or 0 for invalid values.
func (c ClassicalKEMID) SeedSize() int {
	switch c {
	case ClassicalKEMX448:
		return 56
	case ClassicalKEMP384:
		return 48
	case ClassicalKEMP521:
		return 66
	default:
		return 0
	}
}

// SigAlgID identifies a digital signature algorithm bound to a suite.
type SigAlgID uint16

// StageKEM describes a post-quantum KEM stage (Stage 1 or Stage 2) composed into a cascaded IES suite.
type StageKEM struct {
	Name              string
	SeedSize          int
	PublicKeySize     int
	CiphertextSize    int
	SharedKeySize     int
	ValidatePublicKey func(pk []byte) error
	DerivePublicKey   func(seed []byte) ([]byte, error)
	ExpandPrivateKey  func(seed []byte) (any, error)
	DestroyPrivateKey func(sk any)
	Encapsulate       func(pk []byte) (ss, ct []byte, err error)
	Decapsulate       func(sk any, ct []byte) ([]byte, error)
}

// HPKE KEM, KDF, and Signature algorithm identifiers.
const (
	KEMIDNone          uint16 = 0x0000
	KEMIDMLKEM512      uint16 = 0x0040
	KEMIDMLKEM768      uint16 = 0x0041
	KEMIDMLKEM1024     uint16 = 0x0042
	KEMIDMLKEM768P256  uint16 = 0x0050
	KEMIDMLKEM1024P384 uint16 = 0x0051
	KEMIDXWing         uint16 = 0x647A

	KDFIDNone          uint16 = 0x0000
	KDFIDHKDFSHA256    uint16 = 0x0001
	KDFIDHKDFSHA384    uint16 = 0x0002
	KDFIDHKDFSHA512    uint16 = 0x0003
	KDFIDSHAKE128      uint16 = 0x0010
	KDFIDSHAKE256      uint16 = 0x0011
	KDFIDTurboSHAKE128 uint16 = 0x0012
	KDFIDTurboSHAKE256 uint16 = 0x0013

	SigIDNone            SigAlgID = 0x0000
	SigIDMLDSA44         SigAlgID = 0x0001
	SigIDMLDSA65         SigAlgID = 0x0002
	SigIDMLDSA87         SigAlgID = 0x0003
	SigIDMLDSA65Ed25519  SigAlgID = 0x0011
	SigIDMLDSA87Ed448    SigAlgID = 0x0012
	SigIDSLHDSASHA2128s  SigAlgID = 0x0021
	SigIDSLHDSASHA2128f  SigAlgID = 0x0022
	SigIDSLHDSASHA2192s  SigAlgID = 0x0023
	SigIDSLHDSASHA2192f  SigAlgID = 0x0024
	SigIDSLHDSASHA2256s  SigAlgID = 0x0025
	SigIDSLHDSASHA2256f  SigAlgID = 0x0026
	SigIDSLHDSASHAKE128s SigAlgID = 0x0027
	SigIDSLHDSASHAKE128f SigAlgID = 0x0028
	SigIDSLHDSASHAKE192s SigAlgID = 0x0029
	SigIDSLHDSASHAKE192f SigAlgID = 0x002A
	SigIDSLHDSASHAKE256s SigAlgID = 0x002B
	SigIDSLHDSASHAKE256f SigAlgID = 0x002C
	SigIDLMSHSS          SigAlgID = 0x0031
	SigIDXMSSMT          SigAlgID = 0x0032
)

// SuiteSpec defines immutable wire and size metadata for a vetted suite without linking algorithm code.
type SuiteSpec struct {
	ID            SuiteID
	Name          string
	SingleKind    Kind
	StreamKind    Kind
	ClassicalKEM  ClassicalKEMID
	StageCount    uint8
	KDFAlgID      uint16
	AEAD          AEADID
	SigAlgID      SigAlgID
	RequiredFlags Flags
	SymKeySize    int
	EncOrSaltSize int
	KEMPKSize     int
	KEMSKSize     int
	SigPKSize     int
	SigSKSize     int
	SigSize       int
	TagSize       int
}

// SupportsKind reports whether s is valid for wire kind k.
func (s SuiteSpec) SupportsKind(k Kind) bool {
	if k == 0 {
		return false
	}
	return k == s.SingleKind || k == s.StreamKind
}

// PacketInfo summarizes the validated 9-byte GPQC fixed header of a wire packet.
type PacketInfo struct {
	Version uint8
	Kind    Kind
	SuiteID SuiteID
	Flags   Flags
	Spec    SuiteSpec
}

// KeyInfo summarizes the validated 8-byte GPQK key header of a serialized box key.
type KeyInfo struct {
	Version uint8
	KeyKind KeyKind
	SuiteID SuiteID
	Spec    SuiteSpec
}

func hasMagic4(b []byte, minLen int, magic string) bool {
	return len(b) >= minLen && string(b[:4]) == magic
}

func validatePacketFlags(flags Flags, kind Kind, spec SuiteSpec) error {
	if flags&FlagReservedMask != 0 {
		return ErrOpenFailed
	}
	if (flags & spec.RequiredFlags) != spec.RequiredFlags {
		return ErrOpenFailed
	}
	allowed := spec.RequiredFlags
	if kind == KindAuthStream {
		allowed |= FlagEphemeralDelegate
	}
	if flags&^allowed != 0 {
		return ErrOpenFailed
	}
	return nil
}

// InspectPacket parses and validates the 9-byte GPQC fixed header prefix of wireBytes
// without decrypting or linking any suite algorithm code.
func InspectPacket(wireBytes []byte) (PacketInfo, error) {
	if !hasMagic4(wireBytes, fixedHeaderSize, "GPQC") {
		return PacketInfo{}, ErrOpenFailed
	}
	if wireBytes[4] != WireVersion {
		return PacketInfo{}, ErrUnsupportedSuite
	}
	kind := Kind(wireBytes[5])
	suiteID := SuiteID(binary.BigEndian.Uint16(wireBytes[6:8]))
	flags := Flags(wireBytes[8])

	spec, ok := LookupSuiteSpec(suiteID)
	if !ok || !spec.SupportsKind(kind) {
		return PacketInfo{}, ErrUnsupportedSuite
	}
	if err := validatePacketFlags(flags, kind, spec); err != nil {
		return PacketInfo{}, err
	}
	return PacketInfo{
		Version: wireBytes[4],
		Kind:    kind,
		SuiteID: suiteID,
		Flags:   flags,
		Spec:    spec,
	}, nil
}

// InspectKey parses and validates the 8-byte GPQK header prefix of gpqkBytes
// without linking any suite algorithm code.
func InspectKey(gpqkBytes []byte) (KeyInfo, error) {
	if !hasMagic4(gpqkBytes, keyHeaderSize, "GPQK") || gpqkBytes[4] != WireVersion {
		return KeyInfo{}, ErrInvalidKey
	}
	kind := KeyKind(gpqkBytes[5])
	if kind < KeyKindSealPK || kind > KeyKindAuthPSKRecipSK {
		return KeyInfo{}, ErrInvalidKey
	}
	suiteID := SuiteID(binary.BigEndian.Uint16(gpqkBytes[6:8]))
	spec, ok := LookupSuiteSpec(suiteID)
	if !ok {
		return KeyInfo{}, ErrUnsupportedSuite
	}
	if !keyKindMatchesSpec(kind, spec) {
		return KeyInfo{}, ErrInvalidKey
	}
	return KeyInfo{
		Version: gpqkBytes[4],
		KeyKind: kind,
		SuiteID: suiteID,
		Spec:    spec,
	}, nil
}

func keyKindMatchesSpec(kind KeyKind, spec SuiteSpec) bool {
	switch kind {
	case KeyKindSymKey:
		return spec.SingleKind == KindSecretBox
	case KeyKindSealPK, KeyKindSealSK:
		return spec.SingleKind == KindSealBox
	case KeyKindAuthVK, KeyKindAuthSK, KeyKindAuthRecipPK, KeyKindAuthRecipSK:
		return spec.SingleKind == KindAuthBox
	case KeyKindAuthPSK, KeyKindAuthPSKRecipPK, KeyKindAuthPSKRecipSK:
		return spec.SingleKind == KindAuthBoxPSK
	default:
		return false
	}
}

var suiteTable = [21]SuiteSpec{
	{
		ID: SuiteSecretBoxAEGIS256CMT, Name: "SecretBox-AEGIS256-CMT",
		SingleKind: KindSecretBox, StreamKind: KindSecretStream,
		AEAD: AEADAEGIS256CMT, SymKeySize: 32, EncOrSaltSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSecretBoxXChaCha20CTX, Name: "SecretBox-XChaCha20Poly1305-CTX",
		SingleKind: KindSecretBox, StreamKind: KindSecretStream,
		AEAD: AEADXChaCha20Poly1305CTX, SymKeySize: 32, EncOrSaltSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSecretBoxAES256GCMCTX, Name: "SecretBox-AES256GCM-CTX",
		SingleKind: KindSecretBox, StreamKind: KindSecretStream,
		AEAD: AEADAES256GCMCTX, SymKeySize: 32, EncOrSaltSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSecretBoxAES256GCMSIVCTX, Name: "SecretBox-AES256GCMSIV-CTX",
		SingleKind: KindSecretBox, StreamKind: KindSecretStream,
		AEAD: AEADAES256GCMSIVCTX, SymKeySize: 32, EncOrSaltSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSecretBoxAES256GCMSIVDetCTX, Name: "SecretBox-AES256GCMSIV-Det-CTX",
		SingleKind: KindSecretBox,
		AEAD:       AEADAES256GCMSIVDetCTX, SymKeySize: 32, EncOrSaltSize: 0, TagSize: 48,
	},
	// Root serial cascaded sealbox suites (high-strength classical curves only).
	{
		ID: SuiteSealBoxX448MLKEM1024AEGIS256, Name: "SealBox-X448-MLKEM1024-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 1656, KEMPKSize: 1624, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxP384MLKEM1024AES256GCM, Name: "SealBox-P384-MLKEM1024-AES256GCM-CTX",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMP384, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAES256GCMCTX,
		EncOrSaltSize: 1713, KEMPKSize: 1665, KEMSKSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSealBoxP521MLKEM1024AEGIS256, Name: "SealBox-P521-MLKEM1024-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMP521, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 1733, KEMPKSize: 1701, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxX448MLKEM1024XChaCha, Name: "SealBox-X448-MLKEM1024-XChaCha20Poly1305-CTX",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADXChaCha20Poly1305CTX,
		EncOrSaltSize: 1672, KEMPKSize: 1624, KEMSKSize: 32, TagSize: 48,
	},
	// Root serial cascaded authbox suites (ML-DSA-87+Ed448).
	{
		ID: SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, Name: "AuthBox-MLDSA87Ed448-X448-MLKEM1024-AEGIS256-CMT",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 1656, KEMPKSize: 1624, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448P384MLKEM1024, Name: "AuthBox-MLDSA87Ed448-P384-MLKEM1024-AES256GCM-CTX",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		ClassicalKEM: ClassicalKEMP384, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAES256GCMCTX,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 1713, KEMPKSize: 1665, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 48,
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, Name: "AuthBox-MLDSA87Ed448-P521-MLKEM1024-AEGIS256-CMT",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		ClassicalKEM: ClassicalKEMP521, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 1733, KEMPKSize: 1701, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
	},
	// Root serial cascaded authbox/psk suites.
	{
		ID: SuiteAuthBoxPSKX448MLKEM1024AEGIS256, Name: "AuthBoxPSK-X448-MLKEM1024-AEGIS256-CMT",
		SingleKind:   KindAuthBoxPSK,
		ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, EncOrSaltSize: 1656, KEMPKSize: 1624, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxPSKP384MLKEM1024AES256GCM, Name: "AuthBoxPSK-P384-MLKEM1024-AES256GCM-CTX",
		SingleKind:   KindAuthBoxPSK,
		ClassicalKEM: ClassicalKEMP384, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAES256GCMCTX,
		SymKeySize: 32, EncOrSaltSize: 1713, KEMPKSize: 1665, KEMSKSize: 32, TagSize: 48,
	},
	// Conservative 3-stage Category 5 provisional HQC-5 suites.
	{
		ID: SuiteSealBoxX448MLKEM1024HQC5, Name: "SealBox-X448-MLKEM1024-HQC5-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 16109, KEMPKSize: 8861, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxX448SNTRUP1013HQC5, Name: "SealBox-X448-SNTRUP1013-HQC5-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 15996, KEMPKSize: 8916, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5, Name: "AuthBox-MLDSA87Ed448-X448-MLKEM1024-HQC5-AEGIS256-CMT",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 16109, KEMPKSize: 8861, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448X448SNTRUP1013HQC5, Name: "AuthBox-MLDSA87Ed448-X448-SNTRUP1013-HQC5-AEGIS256-CMT",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 15996, KEMPKSize: 8916, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
	},
	// Conservative ISO-frozen serial cascaded suites.
	{
		ID: SuiteSealBoxX448Frodo976, Name: "SealBox-X448-FrodoKEM976SHAKE-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 15880, KEMPKSize: 15688, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxX448SNTRUP761Frodo976, Name: "SealBox-X448-SNTRUP761-FrodoKEM976SHAKE-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 16951, KEMPKSize: 16846, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxX448McEliece460896, Name: "SealBox-X448-McEliece460896-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 244, KEMPKSize: 524216, KEMSKSize: 32, TagSize: 32,
	},
}

// LookupSuiteSpec returns the immutable specification for id.
func LookupSuiteSpec(id SuiteID) (SuiteSpec, bool) {
	for i := range suiteTable {
		if suiteTable[i].ID == id {
			return suiteTable[i], true
		}
	}
	return SuiteSpec{}, false
}

// AllSuiteSpecs returns a fresh copy of all registered immutable suite specifications.
func AllSuiteSpecs() []SuiteSpec {
	out := make([]SuiteSpec, len(suiteTable))
	copy(out, suiteTable[:])
	return out
}
