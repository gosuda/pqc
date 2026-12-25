package pqc

// WireVersion is the canonical binary format version for GPQC and GPQK headers.
const WireVersion uint8 = 0x01

// Kind identifies the high-level wire packet family in FixedHeader.
type Kind uint8

const (
	KindSecretBox    Kind = 0x01
	KindSecretStream Kind = 0x02
	KindSealBox      Kind = 0x03
	KindSealStream   Kind = 0x04
	KindAuthBox      Kind = 0x05
	KindAuthStream   Kind = 0x06
	KindAuthBoxPSK   Kind = 0x07
	KindExpSession   Kind = 0x08
)

// Flags carries bit flags in FixedHeader. Bits 2..7 are reserved and must be zero.
type Flags uint8

const (
	FlagNone              Flags = 0x00
	FlagProvisionalSpec   Flags = 0x01
	FlagEphemeralDelegate Flags = 0x02
	FlagReservedMask      Flags = 0xFC
)

// KeyKind identifies the purpose of a GPQK serialized key.
type KeyKind uint8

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

const (
	SuiteSecretBoxAEGIS256CMT        SuiteID = 0x0001
	SuiteSecretBoxXChaCha20CTX       SuiteID = 0x0002
	SuiteSecretBoxAES256GCMCTX       SuiteID = 0x0003
	SuiteSecretBoxAES256GCMSIVCTX    SuiteID = 0x0004
	SuiteSecretBoxAES256GCMSIVDetCTX SuiteID = 0x0005

	SuiteSealBoxXWingAEGIS256      SuiteID = 0x0101
	SuiteSealBoxXWingXChaCha       SuiteID = 0x0102
	SuiteSealBoxXWingAES256GCM     SuiteID = 0x0103
	SuiteSealBoxMLKEM768P256AESGCM SuiteID = 0x0104
	SuiteSealBoxMLKEM1024P384AES   SuiteID = 0x0105

	SuiteSealBoxFrodo976X448AEGIS         SuiteID = 0x0181
	SuiteSealBoxSNTRUP761Frodo976X448     SuiteID = 0x0182
	SuiteAuthBoxMLDSA65Ed25519XWing       SuiteID = 0x0201
	SuiteAuthBoxMLDSA87Ed448MLKEM1024     SuiteID = 0x0202
	SuiteAuthBoxPSKXWingAEGIS256          SuiteID = 0x0281
	SuiteSealBoxSNTRUP761HQC192Draft2025  SuiteID = 0x8101
	SuiteSealBoxSNTRUP1013HQC256Draft2025 SuiteID = 0x8102
	SuiteSealBoxSNTRUP1277HQC256Draft2025 SuiteID = 0x8103
	SuiteAuthBoxSNTRUP761HQC192Draft2025  SuiteID = 0x8201
)

// AEADID identifies the symmetric CMT-4 AEAD construction bound to a suite.
type AEADID uint16

const (
	AEADNone                 AEADID = 0x0000
	AEADAEGIS256CMT          AEADID = 0x0001
	AEADXChaCha20Poly1305CTX AEADID = 0x0002
	AEADAES256GCMCTX         AEADID = 0x0003
	AEADAES256GCMSIVCTX      AEADID = 0x0004
	AEADAES256GCMSIVDetCTX   AEADID = 0x0005
)

// HPKE KEM, KDF, and Signature algorithm identifiers.
const (
	KEMIDNone                      uint16 = 0x0000
	KEMIDMLKEM512                  uint16 = 0x0040
	KEMIDMLKEM768                  uint16 = 0x0041
	KEMIDMLKEM1024                 uint16 = 0x0042
	KEMIDMLKEM768P256              uint16 = 0x0050
	KEMIDMLKEM1024P384             uint16 = 0x0051
	KEMIDXWing                     uint16 = 0x647A
	KEMIDSNTRUP761HQC192Draft2025  uint16 = 0xFF01
	KEMIDSNTRUP1013HQC256Draft2025 uint16 = 0xFF02
	KEMIDSNTRUP1277HQC256Draft2025 uint16 = 0xFF03
	KEMIDFrodo976SHAKEX448         uint16 = 0xFF10
	KEMIDSNTRUP761Frodo976X448     uint16 = 0xFF11
	KEMIDMcEliece460896X448        uint16 = 0xFF20

	KDFIDNone          uint16 = 0x0000
	KDFIDHKDFSHA256    uint16 = 0x0001
	KDFIDHKDFSHA384    uint16 = 0x0002
	KDFIDHKDFSHA512    uint16 = 0x0003
	KDFIDSHAKE128      uint16 = 0x0010
	KDFIDSHAKE256      uint16 = 0x0011
	KDFIDTurboSHAKE128 uint16 = 0x0012
	KDFIDTurboSHAKE256 uint16 = 0x0013

	SigIDNone            uint16 = 0x0000
	SigIDMLDSA44         uint16 = 0x0001
	SigIDMLDSA65         uint16 = 0x0002
	SigIDMLDSA87         uint16 = 0x0003
	SigIDMLDSA65Ed25519  uint16 = 0x0011
	SigIDMLDSA87Ed448    uint16 = 0x0012
	SigIDSLHDSASHA2128s  uint16 = 0x0021
	SigIDSLHDSASHA2128f  uint16 = 0x0022
	SigIDSLHDSASHA2192s  uint16 = 0x0023
	SigIDSLHDSASHA2192f  uint16 = 0x0024
	SigIDSLHDSASHA2256s  uint16 = 0x0025
	SigIDSLHDSASHA2256f  uint16 = 0x0026
	SigIDSLHDSASHAKE128s uint16 = 0x0027
	SigIDSLHDSASHAKE128f uint16 = 0x0028
	SigIDSLHDSASHAKE192s uint16 = 0x0029
	SigIDSLHDSASHAKE192f uint16 = 0x002A
	SigIDSLHDSASHAKE256s uint16 = 0x002B
	SigIDSLHDSASHAKE256f uint16 = 0x002C
	SigIDLMSHSS          uint16 = 0x0031
	SigIDXMSSMT          uint16 = 0x0032
)

// SuiteSpec defines immutable wire and size metadata for a vetted suite without linking algorithm code.
type SuiteSpec struct {
	ID            SuiteID
	Name          string
	SingleKind    Kind
	StreamKind    Kind
	KEMAlgID      uint16
	KDFAlgID      uint16
	AEAD          AEADID
	SigAlgID      uint16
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

var suiteTable = [19]SuiteSpec{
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
	{
		ID: SuiteSealBoxXWingAEGIS256, Name: "SealBox-XWing-SHAKE256-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDXWing, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 1120, KEMPKSize: 1216, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxXWingXChaCha, Name: "SealBox-XWing-SHAKE256-XChaCha20Poly1305-CTX",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDXWing, KDFAlgID: KDFIDSHAKE256, AEAD: AEADXChaCha20Poly1305CTX,
		EncOrSaltSize: 1120, KEMPKSize: 1216, KEMSKSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSealBoxXWingAES256GCM, Name: "SealBox-XWing-HKDFSHA256-AES256GCM-CTX",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDXWing, KDFAlgID: KDFIDHKDFSHA256, AEAD: AEADAES256GCMCTX,
		EncOrSaltSize: 1120, KEMPKSize: 1216, KEMSKSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSealBoxMLKEM768P256AESGCM, Name: "SealBox-MLKEM768P256-HKDFSHA256-AES256GCM-CTX",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDMLKEM768P256, KDFAlgID: KDFIDHKDFSHA256, AEAD: AEADAES256GCMCTX,
		EncOrSaltSize: 1153, KEMPKSize: 1249, KEMSKSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSealBoxMLKEM1024P384AES, Name: "SealBox-MLKEM1024P384-HKDFSHA384-AES256GCM-CTX",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDMLKEM1024P384, KDFAlgID: KDFIDHKDFSHA384, AEAD: AEADAES256GCMCTX,
		EncOrSaltSize: 1665, KEMPKSize: 1665, KEMSKSize: 32, TagSize: 48,
	},
	{
		ID: SuiteSealBoxFrodo976X448AEGIS, Name: "SealBox-Frodo976SHAKE-X448-SHAKE256-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDFrodo976SHAKEX448, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 15848, KEMPKSize: 15688, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxSNTRUP761Frodo976X448, Name: "SealBox-SNTRUP761-Frodo976SHAKE-X448-SHAKE256-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDSNTRUP761Frodo976X448, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		EncOrSaltSize: 16887, KEMPKSize: 16846, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxMLDSA65Ed25519XWing, Name: "AuthBox-MLDSA65Ed25519-XWing-SHAKE256-AEGIS256-CMT",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		KEMAlgID: KEMIDXWing, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA65Ed25519,
		EncOrSaltSize: 1120, KEMPKSize: 1216, KEMSKSize: 32,
		SigPKSize: 1984, SigSKSize: 32, SigSize: 3373, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxMLDSA87Ed448MLKEM1024, Name: "AuthBox-MLDSA87Ed448-MLKEM1024P384-HKDFSHA384-AES256GCM-CTX",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		KEMAlgID: KEMIDMLKEM1024P384, KDFAlgID: KDFIDHKDFSHA384, AEAD: AEADAES256GCMCTX,
		SigAlgID:      SigIDMLDSA87Ed448,
		EncOrSaltSize: 1665, KEMPKSize: 1665, KEMSKSize: 32,
		SigPKSize: 2649, SigSKSize: 32, SigSize: 4741, TagSize: 48,
	},
	{
		ID: SuiteAuthBoxPSKXWingAEGIS256, Name: "AuthBoxPSK-XWing-SHAKE256-AEGIS256-CMT",
		SingleKind: KindAuthBoxPSK,
		KEMAlgID:   KEMIDXWing, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SymKeySize: 32, EncOrSaltSize: 1120, KEMPKSize: 1216, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxSNTRUP761HQC192Draft2025, Name: "SealBox-SNTRUP761-HQC192Draft2025-X448-SHAKE256-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDSNTRUP761HQC192Draft2025, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 10073, KEMPKSize: 5728, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxSNTRUP1013HQC256Draft2025, Name: "SealBox-SNTRUP1013-HQC256Draft2025-X448-SHAKE256-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDSNTRUP1013HQC256Draft2025, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 15932, KEMPKSize: 8916, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteSealBoxSNTRUP1277HQC256Draft2025, Name: "SealBox-SNTRUP1277-HQC256Draft2025-X448-SHAKE256-AEGIS256-CMT",
		SingleKind: KindSealBox, StreamKind: KindSealStream,
		KEMAlgID: KEMIDSNTRUP1277HQC256Draft2025, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 16324, KEMPKSize: 9360, KEMSKSize: 32, TagSize: 32,
	},
	{
		ID: SuiteAuthBoxSNTRUP761HQC192Draft2025, Name: "AuthBox-MLDSA65Ed25519-SNTRUP761-HQC192Draft2025-X448-SHAKE256-AEGIS256-CMT",
		SingleKind: KindAuthBox, StreamKind: KindAuthStream,
		KEMAlgID: KEMIDSNTRUP761HQC192Draft2025, KDFAlgID: KDFIDSHAKE256, AEAD: AEADAEGIS256CMT,
		SigAlgID:      SigIDMLDSA65Ed25519,
		RequiredFlags: FlagProvisionalSpec,
		EncOrSaltSize: 10073, KEMPKSize: 5728, KEMSKSize: 32,
		SigPKSize: 1984, SigSKSize: 32, SigSize: 3373, TagSize: 32,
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
