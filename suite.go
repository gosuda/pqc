package pqc

// WireVersion is the canonical binary format version for v2 StartHeader and KeyHeader prefixes.
const WireVersion uint8 = 0x02

const (
	startHeaderSize = 2
	keyHeaderSize   = 2
	minSuiteByte    = 0x01
	maxSuiteByte    = 0xEF
)

// Family identifies the protocol family of a registered SuiteSpec.
type Family uint8

// Protocol family constants for registered v2 suites.
const (
	FamilySecretBox Family = 1
	FamilyCascade   Family = 2
	FamilySealBox   Family = 3
	FamilyAuthBox   Family = 4
)

// Mode identifies the per-family operating mode encoded in the low nibble of StartHeader Byte 0.
type Mode uint8

// Wire mode nibble constants scoped by protocol Family.
const (
	ModeSingle         Mode = 0x0 // SecretBox, SealBox (anonymous), AuthBox
	ModeStream         Mode = 0x1 // SecretBox (rejected on 0x05), SealBox (anonymous), AuthBox
	ModeSinglePSK      Mode = 0x2 // SealBox PSK single-shot
	ModeStreamPSK      Mode = 0x3 // SealBox PSK OAE2 stream
	ModeStreamDelegate Mode = 0x2 // AuthBox OAE2 stream with ephemeral signing delegation
	ModeXX             Mode = 0x0 // Cascade XX (2-RTT)
	ModeIK             Mode = 0x1 // Cascade IK (1-RTT and XX resumption)
)

// KeyKind identifies the purpose of a serialized v2 key in the low nibble of KeyHeader Byte 0.
type KeyKind uint8

// KeyKind constants for serialized v2 keys.
const (
	KeyKindSymKey          KeyKind = 0x1
	KeyKindSealPK          KeyKind = 0x2
	KeyKindSealSK          KeyKind = 0x3
	KeyKindAuthVK          KeyKind = 0x4
	KeyKindAuthSK          KeyKind = 0x5
	KeyKindAuthRecipPK     KeyKind = 0x6
	KeyKindAuthRecipSK     KeyKind = 0x7
	KeyKindCascadeStaticPK KeyKind = 0x8
	KeyKindCascadeStaticSK KeyKind = 0x9
)

// SuiteID uniquely identifies an immutable cryptographic profile.
type SuiteID uint16

// Registered v2 SuiteID constants (wire-encoded in 0x01..0xEF).
const (
	// Symmetric secretbox suites (0x01..0x05).
	SuiteSecretBoxAEGIS256CMT        SuiteID = 0x0001
	SuiteSecretBoxXAES256GCMCTX      SuiteID = 0x0002
	SuiteSecretBoxXChaCha20CTX       SuiteID = 0x0003
	SuiteSecretBoxAES256GCMSIVDetCTX SuiteID = 0x0005

	// Interactive CascadePQS v2 session suites (0x11..0x32).
	SuiteCascadeP521MLKEM1024AES256GCM         SuiteID = 0x0011
	SuiteCascadeDecaf448MLKEM1024AES256GCM     SuiteID = 0x0012
	SuiteCascadeDecaf448MLKEM1024AEGIS256      SuiteID = 0x0021
	SuiteCascadeDecaf448SNTRUP1277AEGIS256     SuiteID = 0x0022
	SuiteCascadeDecaf448MLKEM1024HQC5AEGIS256  SuiteID = 0x0031
	SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256 SuiteID = 0x0032

	// Serial cascaded sealbox suites (0x41..0x48).
	SuiteSealBoxX448MLKEM1024AEGIS256   SuiteID = 0x0041
	SuiteSealBoxP521MLKEM1024XAES256GCM SuiteID = 0x0042
	SuiteSealBoxX448SNTRUP1277AEGIS256  SuiteID = 0x0043
	SuiteSealBoxX448MLKEM1024HQC5       SuiteID = 0x0044
	SuiteSealBoxX448SNTRUP1277HQC5      SuiteID = 0x0045
	SuiteSealBoxX448Frodo976            SuiteID = 0x0046
	SuiteSealBoxX448SNTRUP761Frodo976   SuiteID = 0x0047
	SuiteSealBoxX448McEliece460896      SuiteID = 0x0048

	// Serial cascaded authbox suites (0x81..0x85).
	SuiteAuthBoxMLDSA87Ed448X448MLKEM1024      SuiteID = 0x0081
	SuiteAuthBoxMLDSA87P521MLKEM1024           SuiteID = 0x0082
	SuiteAuthBoxMLDSA87Ed448P521MLKEM1024      SuiteID = 0x0083
	SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5  SuiteID = 0x0084
	SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277HQC5 SuiteID = 0x0085
)

// AEADID identifies the symmetric AEAD construction bound to a suite.
type AEADID uint16

// Symmetric AEAD identifiers.
const (
	AEADNone                 AEADID = 0x0000
	AEADAEGIS256CMT          AEADID = 0x0001
	AEADXChaCha20Poly1305CTX AEADID = 0x0002
	// AEADAES256GCMCTX is retained temporarily for v1 cascade until Phase 4 replaces cascade in-place.
	AEADAES256GCMCTX       AEADID = 0x0003
	AEADAES256GCMSIVDetCTX AEADID = 0x0005
	AEADXAES256GCMCTX      AEADID = 0x0006
	AEADAES256GCM          AEADID = 0x0007
)

// ClassicalKEMID identifies the Stage 0 classical ECDH/DH/CPace group in a cascaded suite.
type ClassicalKEMID uint8

// Stage 0 classical KEM identifiers for cascaded suites.
const (
	ClassicalKEMNone ClassicalKEMID = 0
	ClassicalKEMX448 ClassicalKEMID = 1
	// ClassicalKEMP384 is retained temporarily for v1 cascade until Phase 4 replaces cascade in-place.
	ClassicalKEMP384     ClassicalKEMID = 2
	ClassicalKEMP521     ClassicalKEMID = 3
	ClassicalKEMDecaf448 ClassicalKEMID = 4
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
	case ClassicalKEMDecaf448:
		return "decaf448"
	default:
		return "classical-kem-invalid"
	}
}

// PublicKeySize returns the encoded public key size in bytes, or 0 for invalid values.
func (c ClassicalKEMID) PublicKeySize() int {
	switch c {
	case ClassicalKEMX448, ClassicalKEMDecaf448:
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
	case ClassicalKEMDecaf448:
		return 112
	default:
		return 0
	}
}

// SigAlgID identifies a digital signature algorithm bound to a suite.
type SigAlgID uint16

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

// SuiteSpec defines immutable wire, size, and security metadata for a vetted suite
// without linking algorithm code.
type SuiteSpec struct {
	ID            SuiteID
	Name          string
	Family        Family
	ClassicalKEM  ClassicalKEMID
	StageCount    uint8
	KDFAlgID      uint16
	AEAD          AEADID
	SigAlgID      SigAlgID
	SymKeySize    int
	EncOrSaltSize int
	KEMPKSize     int
	KEMSKSize     int
	SigPKSize     int
	SigSKSize     int
	SigSize       int
	TagSize       int
	Security      Security
}

// SupportsMode reports whether s accepts wire mode m for its protocol family.
func (s SuiteSpec) SupportsMode(m Mode) bool {
	switch s.Family {
	case FamilySecretBox:
		return m == ModeSingle || (m == ModeStream && s.ID != SuiteSecretBoxAES256GCMSIVDetCTX)
	case FamilySealBox:
		return m <= ModeStreamPSK
	case FamilyAuthBox:
		return m <= ModeStreamDelegate
	case FamilyCascade:
		return m <= ModeIK
	default:
		return false
	}
}

// PacketInfo summarizes the validated 2-byte v2 StartHeader of a wire packet.
type PacketInfo struct {
	Version uint8
	Family  Family
	Mode    Mode
	SuiteID SuiteID
	Spec    SuiteSpec
}

// KeyInfo summarizes the validated 2-byte v2 KeyHeader of a serialized key.
type KeyInfo struct {
	Version uint8
	Family  Family
	KeyKind KeyKind
	SuiteID SuiteID
	Spec    SuiteSpec
}

// InspectPacket parses and validates the 2-byte v2 StartHeader prefix of wireBytes
// without decrypting or linking any suite algorithm code.
func InspectPacket(wireBytes []byte) (PacketInfo, error) {
	if len(wireBytes) < startHeaderSize {
		return PacketInfo{}, ErrOpenFailed
	}
	ver := wireBytes[0] >> 4
	mode := Mode(wireBytes[0] & 0x0F)
	suiteByte := wireBytes[1]

	if ver != WireVersion {
		return PacketInfo{}, ErrUnsupportedSuite
	}
	if suiteByte < minSuiteByte || suiteByte > maxSuiteByte {
		return PacketInfo{}, ErrUnsupportedSuite
	}
	suiteID := SuiteID(suiteByte)
	spec, ok := LookupSuiteSpec(suiteID)
	if !ok {
		return PacketInfo{}, ErrUnsupportedSuite
	}
	if !spec.SupportsMode(mode) {
		return PacketInfo{}, ErrOpenFailed
	}
	return PacketInfo{
		Version: ver,
		Family:  spec.Family,
		Mode:    mode,
		SuiteID: suiteID,
		Spec:    spec,
	}, nil
}

// InspectKey parses and validates the 2-byte v2 KeyHeader prefix of keyBytes
// without linking any suite algorithm code.
func InspectKey(keyBytes []byte) (KeyInfo, error) {
	if len(keyBytes) < keyHeaderSize {
		return KeyInfo{}, ErrInvalidKey
	}
	ver := keyBytes[0] >> 4
	kind := KeyKind(keyBytes[0] & 0x0F)
	suiteByte := keyBytes[1]

	if ver != WireVersion {
		return KeyInfo{}, ErrInvalidKey
	}
	if kind < KeyKindSymKey || kind > KeyKindCascadeStaticSK {
		return KeyInfo{}, ErrInvalidKey
	}
	if suiteByte < minSuiteByte || suiteByte > maxSuiteByte {
		return KeyInfo{}, ErrUnsupportedSuite
	}
	suiteID := SuiteID(suiteByte)
	spec, ok := LookupSuiteSpec(suiteID)
	if !ok {
		return KeyInfo{}, ErrUnsupportedSuite
	}
	if !keyKindMatchesSpec(kind, spec) {
		return KeyInfo{}, ErrInvalidKey
	}
	return KeyInfo{
		Version: ver,
		Family:  spec.Family,
		KeyKind: kind,
		SuiteID: suiteID,
		Spec:    spec,
	}, nil
}

func keyKindMatchesSpec(kind KeyKind, spec SuiteSpec) bool {
	switch kind {
	case KeyKindSymKey:
		return spec.Family == FamilySecretBox
	case KeyKindSealPK, KeyKindSealSK:
		return spec.Family == FamilySealBox
	case KeyKindAuthVK, KeyKindAuthSK, KeyKindAuthRecipPK, KeyKindAuthRecipSK:
		return spec.Family == FamilyAuthBox
	case KeyKindCascadeStaticPK, KeyKindCascadeStaticSK:
		return spec.Family == FamilyCascade
	default:
		return false
	}
}

const (
	boxAttrs            = AttrINTCTXT | AttrCMT4
	detBoxAttrs         = AttrINTCTXT | AttrCMT4 | AttrMRAE | AttrDAE
	authBoxAttrs        = AttrINTCTXT | AttrCMT4 | AttrEUFCMA | AttrSUFCMA | AttrBUFF | AttrKCIResistant
	cascadeFIPSAttrs    = AttrINTCTXT | AttrSessionCommit | AttrForwardSecrecy | AttrPCS | AttrDeniable | AttrKCIResistant
	cascadePAKEAESAttrs = cascadeFIPSAttrs | AttrPAKE
	cascadeAEGISAttrs   = cascadePAKEAESAttrs | AttrCMT4
)

var suiteTable = [23]SuiteSpec{
	// Symmetric secretbox suites (0x01..0x05).
	{
		ID: SuiteSecretBoxAEGIS256CMT, Name: "SecretBox-AEGIS256-CMT",
		Family: FamilySecretBox, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, EncOrSaltSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionSymmetric, Attrs: boxAttrs,
		},
	},
	{
		ID: SuiteSecretBoxXAES256GCMCTX, Name: "SecretBox-XAES256GCM-CTX",
		Family: FamilySecretBox, AEAD: AEADXAES256GCMCTX,
		SymKeySize: 32, EncOrSaltSize: 24, TagSize: 48,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSDelegated, Status: StatusFinal,
			Assumptions: AssumptionSymmetric, Attrs: boxAttrs,
		},
	},
	{
		ID: SuiteSecretBoxXChaCha20CTX, Name: "SecretBox-XChaCha20Poly1305-CTX",
		Family: FamilySecretBox, AEAD: AEADXChaCha20Poly1305CTX,
		SymKeySize: 32, EncOrSaltSize: 24, TagSize: 48,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionSymmetric, Attrs: boxAttrs,
		},
	},
	{
		ID: SuiteSecretBoxAES256GCMSIVDetCTX, Name: "SecretBox-AES256GCMSIV-Det-CTX",
		Family: FamilySecretBox, AEAD: AEADAES256GCMSIVDetCTX,
		SymKeySize: 32, EncOrSaltSize: 0, TagSize: 48,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionSymmetric, Attrs: detBoxAttrs,
		},
	},
	// Interactive CascadePQS v2 session suites (0x11..0x32).
	{
		ID: SuiteCascadeP521MLKEM1024AES256GCM, Name: "Cascade-P521-MLKEM1024-AES256GCM",
		Family: FamilyCascade, ClassicalKEM: ClassicalKEMP521, StageCount: 2,
		KDFAlgID: KDFIDHKDFSHA512, AEAD: AEADAES256GCM,
		SymKeySize: 32, KEMPKSize: 1701, KEMSKSize: 32, TagSize: 16,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 0,
			ConstantTime: true, FIPS: FIPSDelegated, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       cascadeFIPSAttrs,
		},
	},
	{
		ID: SuiteCascadeDecaf448MLKEM1024AES256GCM, Name: "Cascade-Decaf448-MLKEM1024-AES256GCM",
		Family: FamilyCascade, ClassicalKEM: ClassicalKEMDecaf448, StageCount: 2,
		KDFAlgID: KDFIDHKDFSHA512, AEAD: AEADAES256GCM,
		SymKeySize: 32, KEMPKSize: 1624, KEMSKSize: 32, TagSize: 16,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 0,
			ConstantTime: true, FIPS: FIPSHybrid, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       cascadePAKEAESAttrs,
		},
	},
	{
		ID: SuiteCascadeDecaf448MLKEM1024AEGIS256, Name: "Cascade-Decaf448-MLKEM1024-AEGIS256-CMT",
		Family: FamilyCascade, ClassicalKEM: ClassicalKEMDecaf448, StageCount: 2,
		KDFAlgID: KDFIDHKDFSHA512, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, KEMPKSize: 1624, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       cascadeAEGISAttrs,
		},
	},
	{
		ID: SuiteCascadeDecaf448SNTRUP1277AEGIS256, Name: "Cascade-Decaf448-SNTRUP1277-AEGIS256-CMT",
		Family: FamilyCascade, ClassicalKEM: ClassicalKEMDecaf448, StageCount: 2,
		KDFAlgID: KDFIDHKDFSHA512, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, KEMPKSize: 2123, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       cascadeAEGISAttrs,
		},
	},
	{
		ID: SuiteCascadeDecaf448MLKEM1024HQC5AEGIS256, Name: "Cascade-Decaf448-MLKEM1024-HQC5-AEGIS256-CMT",
		Family: FamilyCascade, ClassicalKEM: ClassicalKEMDecaf448, StageCount: 3,
		KDFAlgID: KDFIDHKDFSHA512, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, KEMPKSize: 8861, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionCode | AssumptionSymmetric,
			Attrs:       cascadeAEGISAttrs,
		},
	},
	{
		ID: SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256, Name: "Cascade-Decaf448-SNTRUP1277-HQC5-AEGIS256-CMT",
		Family: FamilyCascade, ClassicalKEM: ClassicalKEMDecaf448, StageCount: 3,
		KDFAlgID: KDFIDHKDFSHA512, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, KEMPKSize: 9360, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionCode | AssumptionSymmetric,
			Attrs:       cascadeAEGISAttrs,
		},
	},
	// Serial cascaded sealbox suites (0x41..0x48).
	{
		ID: SuiteSealBoxX448MLKEM1024AEGIS256, Name: "SealBox-X448-MLKEM1024-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 1656, KEMPKSize: 1624, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxP521MLKEM1024XAES256GCM, Name: "SealBox-P521-MLKEM1024-XAES256GCM-CTX",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMP521, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADXAES256GCMCTX,
		EncOrSaltSize: 1749, KEMPKSize: 1701, KEMSKSize: 32, TagSize: 48,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSDelegated, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxX448SNTRUP1277AEGIS256, Name: "SealBox-X448-SNTRUP1277-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 1935, KEMPKSize: 2123, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxX448MLKEM1024HQC5, Name: "SealBox-X448-MLKEM1024-HQC5-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 16109, KEMPKSize: 8861, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionCode | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxX448SNTRUP1277HQC5, Name: "SealBox-X448-SNTRUP1277-HQC5-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 16388, KEMPKSize: 9360, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionCode | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxX448Frodo976, Name: "SealBox-X448-FrodoKEM976SHAKE-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 15880, KEMPKSize: 15688, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category3, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 192, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionUnstructuredLattice | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxX448SNTRUP761Frodo976, Name: "SealBox-X448-SNTRUP761-FrodoKEM976SHAKE-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 16951, KEMPKSize: 16846, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category3, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 128, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionUnstructuredLattice | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	{
		ID: SuiteSealBoxX448McEliece460896, Name: "SealBox-X448-McEliece460896-AEGIS256-CMT",
		Family: FamilySealBox, ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 244, KEMPKSize: 524216, KEMSKSize: 32, TagSize: 32,
		Security: Security{
			Category: Category3, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 192, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionCode | AssumptionSymmetric,
			Attrs:       boxAttrs,
		},
	},
	// Serial cascaded authbox suites (0x81..0x85).
	{
		ID: SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, Name: "AuthBox-MLDSA87Ed448-X448-MLKEM1024-AEGIS256-CMT",
		Family: FamilyAuthBox, ClassicalKEM: ClassicalKEMX448, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 1656, KEMPKSize: 1624, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       authBoxAttrs,
		},
	},
	{
		ID: SuiteAuthBoxMLDSA87P521MLKEM1024, Name: "AuthBox-MLDSA87-P521-MLKEM1024-XAES256GCM-CTX",
		Family: FamilyAuthBox, ClassicalKEM: ClassicalKEMP521, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADXAES256GCMCTX,
		SigAlgID:      SigIDMLDSA87,
		EncOrSaltSize: 1749, KEMPKSize: 1701, KEMSKSize: 32,
		SigPKSize: 2592, SigSKSize: 32, SigSize: 4627, TagSize: 48,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 256, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: authBoxFIPSMode, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       authBoxAttrs,
		},
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, Name: "AuthBox-MLDSA87Ed448-P521-MLKEM1024-XAES256GCM-CTX",
		Family: FamilyAuthBox, ClassicalKEM: ClassicalKEMP521, StageCount: 2,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADXAES256GCMCTX,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 1749, KEMPKSize: 1701, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 48,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: authBoxHybridFIPSMode, Status: StatusFinal,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionSymmetric,
			Attrs:       authBoxAttrs,
		},
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5, Name: "AuthBox-MLDSA87Ed448-X448-MLKEM1024-HQC5-AEGIS256-CMT",
		Family: FamilyAuthBox, ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 16109, KEMPKSize: 8861, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionCode | AssumptionSymmetric,
			Attrs:       authBoxAttrs,
		},
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277HQC5, Name: "AuthBox-MLDSA87Ed448-X448-SNTRUP1277-HQC5-AEGIS256-CMT",
		Family: FamilyAuthBox, ClassicalKEM: ClassicalKEMX448, StageCount: 3,
		KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 16388, KEMPKSize: 9360, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 32,
		Security: Security{
			Category: Category5, IND: INDCCA3, Reject: RejectExplicit,
			ClassicalBits: 224, SymmetricBits: 256, CommitBits: 128,
			ConstantTime: true, FIPS: FIPSNone, Status: StatusProvisional,
			Assumptions: AssumptionECC | AssumptionStructuredLattice | AssumptionCode | AssumptionSymmetric,
			Attrs:       authBoxAttrs,
		},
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
