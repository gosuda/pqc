package cascade

import (
	"crypto/ecdh"
	"crypto/rand"
	"crypto/subtle"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
)

// Profile defines a validated 2-stage or 3-stage serial cascaded IES suite.
type Profile struct {
	Spec      pqc.SuiteSpec
	Classical pqc.ClassicalKEMID
	AEAD      pqc.AEADID
	Stages    []pqc.KEM
}

func validateProfileStagesCount(prof Profile) error {
	if len(prof.Stages) != 1 && len(prof.Stages) != 2 {
		return pqc.ErrUnsupportedSuite
	}
	if prof.Spec.StageCount != 0 && int(prof.Spec.StageCount) != 1+len(prof.Stages) {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

func validateProfileMetadata(prof Profile) error {
	if prof.Spec.ID == 0 || prof.Spec.KEMSKSize != 32 {
		return pqc.ErrUnsupportedSuite
	}
	if prof.Classical != pqc.ClassicalKEMX448 && prof.Classical != pqc.ClassicalKEMP521 {
		return pqc.ErrUnsupportedSuite
	}
	if prof.Spec.ClassicalKEM != 0 && prof.Spec.ClassicalKEM != prof.Classical {
		return pqc.ErrSuiteMismatch
	}
	return validateProfileStagesCount(prof)
}

func validateProfileAEAD(prof Profile) (int, error) {
	if prof.Spec.AEAD != prof.AEAD {
		return 0, pqc.ErrSuiteMismatch
	}
	tagSize, err := boxaead.TagSize(prof.AEAD)
	if err != nil || tagSize != prof.Spec.TagSize {
		return 0, pqc.ErrSuiteMismatch
	}
	if _, err := boxaead.NonceSize(prof.AEAD); err != nil {
		return 0, pqc.ErrSuiteMismatch
	}
	return tagSize, nil
}

func validateStageKEM(st pqc.KEM) error {
	if policy.IsNil(st) || st.Name() == "" || st.SeedSize() < 32 || st.PublicKeySize() <= 0 || st.CiphertextSize() <= 0 || st.SharedKeySize() < 24 {
		return pqc.ErrInvalidInput
	}
	return nil
}

// ValidateProfile checks that prof has consistent classical, PQ stage, AEAD, and wire-size metadata.
func ValidateProfile(prof Profile) error {
	if err := validateProfileMetadata(prof); err != nil {
		return err
	}
	tagSize, err := validateProfileAEAD(prof)
	if err != nil {
		return err
	}
	pkTotal := prof.Classical.PublicKeySize()
	encTotal := prof.Classical.PublicKeySize()
	for _, st := range prof.Stages {
		if err := validateStageKEM(st); err != nil {
			return err
		}
		pkTotal += st.PublicKeySize()
		encTotal += st.CiphertextSize() + tagSize
	}
	if pkTotal != prof.Spec.KEMPKSize || encTotal != prof.Spec.EncOrSaltSize {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// CloneProfile returns a deep copy of prof with an isolated Stages slice.
func CloneProfile(prof Profile) Profile {
	cp := prof
	cp.Stages = append([]pqc.KEM(nil), prof.Stages...)
	return cp
}

// PublicKey holds parsed recipient stage public keys and the precomputed 32-byte pkHash.
type PublicKey struct {
	Profile  Profile
	Raw      []byte
	PKHash   [32]byte
	x448PK   *x448.PublicKey
	ecdhPK   *ecdh.PublicKey
	StagePKs [][]byte
}

func parseClassicalPublicKey(pk *PublicKey, classical pqc.ClassicalKEMID, pk0Bytes []byte) error {
	switch classical {
	case pqc.ClassicalKEMX448:
		xpk, err := x448.ImportPublicKey(pk0Bytes)
		if err != nil {
			return pqc.ErrInvalidKey
		}
		pk.x448PK = xpk
		return nil
	case pqc.ClassicalKEMP521:
		epk, err := ecdh.P521().NewPublicKey(pk0Bytes)
		if err != nil {
			return pqc.ErrInvalidKey
		}
		pk.ecdhPK = epk
		return nil
	default:
		return pqc.ErrUnsupportedSuite
	}
}

// ParsePublicKey validates raw recipient public key bytes and precomputes pkHash.
func ParsePublicKey(prof Profile, raw []byte) (*PublicKey, error) {
	if err := ValidateProfile(prof); err != nil {
		return nil, err
	}
	if len(raw) != prof.Spec.KEMPKSize {
		return nil, pqc.ErrInvalidKey
	}
	buf := make([]byte, len(raw))
	copy(buf, raw)

	pk0Len := prof.Classical.PublicKeySize()
	pk0Bytes := buf[:pk0Len]
	pk := &PublicKey{
		Profile:  CloneProfile(prof),
		Raw:      buf,
		StagePKs: make([][]byte, len(prof.Stages)),
	}
	if err := parseClassicalPublicKey(pk, prof.Classical, pk0Bytes); err != nil {
		return nil, err
	}

	parts := make([][]byte, 0, 1+len(prof.Stages))
	parts = append(parts, pk0Bytes)
	off := pk0Len
	for i, st := range prof.Stages {
		end := off + st.PublicKeySize()
		stagePK := buf[off:end]
		if err := st.ValidatePublicKey(stagePK); err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.StagePKs[i] = stagePK
		parts = append(parts, stagePK)
		off = end
	}
	pk.PKHash = ComputePKHash(uint16(prof.Spec.ID), parts...)
	return pk, nil
}

// Equal reports whether pk and other represent the same suite and public key bytes.
func (pk *PublicKey) Equal(other *PublicKey) bool {
	if pk == nil || other == nil {
		return false
	}
	if pk.Profile.Spec.ID != other.Profile.Spec.ID {
		return false
	}
	return subtle.ConstantTimeCompare(pk.Raw, other.Raw) == 1
}

// PrivateKey holds a 32-byte master seed and expanded classical + PQ stage private keys.
type PrivateKey struct {
	Profile    Profile
	masterSeed [32]byte
	x448SK     *x448.PrivateKey
	ecdhSK     *ecdh.PrivateKey
	stageSKs   []pqc.KEMDecapsulator
	pub        *PublicKey // zeroize:public
	destroyed  bool
}

// GeneratePrivateKey generates a fresh 32-byte master seed and expands all stage keys.
func GeneratePrivateKey(prof Profile) (*PrivateKey, error) {
	if err := ValidateProfile(prof); err != nil {
		return nil, err
	}
	var seed [32]byte
	_, _ = rand.Read(seed[:])
	sk, err := ExpandPrivateKey(prof, seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

func expandClassicalStage(sk *PrivateKey, prof Profile) ([]byte, error) {
	stageSeed0 := DeriveStageSeed(uint16(prof.Spec.ID), 0, prof.Classical.String(), sk.masterSeed[:], prof.Classical.SeedSize())
	defer subtleext.ClearBytes(stageSeed0)

	switch prof.Classical {
	case pqc.ClassicalKEMX448:
		xsk, err := x448.ImportSeed(stageSeed0)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		sk.x448SK = xsk
		return xsk.PublicKey().ExportRaw()
	case pqc.ClassicalKEMP521:
		esk, err := deriveECDHKeyPair(prof.Classical, stageSeed0)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		sk.ecdhSK = esk
		return esk.PublicKey().Bytes(), nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func expandPQStages(sk *PrivateKey, prof Profile, rawPK []byte) ([]byte, error) {
	for i, st := range prof.Stages {
		stageSeed := DeriveStageSeed(uint16(prof.Spec.ID), uint8(i+1), st.Name(), sk.masterSeed[:], st.SeedSize())
		stageSK, err := st.ExpandPrivateKey(stageSeed)
		subtleext.ClearBytes(stageSeed)
		if err != nil || stageSK == nil {
			return nil, pqc.ErrInvalidKey
		}
		stagePK := stageSK.PublicKey()
		if len(stagePK) != st.PublicKeySize() {
			stageSK.Destroy()
			return nil, pqc.ErrInvalidKey
		}
		sk.stageSKs[i] = stageSK
		rawPK = append(rawPK, stagePK...)
	}
	return rawPK, nil
}

// ExpandPrivateKey deterministically derives all stage keypairs from a 32-byte master seed.
func ExpandPrivateKey(prof Profile, masterSeed []byte) (*PrivateKey, error) {
	if err := ValidateProfile(prof); err != nil {
		return nil, err
	}
	if len(masterSeed) != 32 {
		return nil, pqc.ErrInvalidKey
	}

	sk := &PrivateKey{
		Profile:  CloneProfile(prof),
		stageSKs: make([]pqc.KEMDecapsulator, len(prof.Stages)),
	}
	copy(sk.masterSeed[:], masterSeed)

	pk0Bytes, err := expandClassicalStage(sk, prof)
	if err != nil {
		sk.Destroy()
		return nil, err
	}
	rawPK := make([]byte, 0, prof.Spec.KEMPKSize)
	rawPK = append(rawPK, pk0Bytes...)
	rawPK, err = expandPQStages(sk, prof, rawPK)
	if err != nil {
		sk.Destroy()
		return nil, err
	}
	pub, err := ParsePublicKey(prof, rawPK)
	if err != nil {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	sk.pub = pub
	return sk, nil
}

// PublicKey returns the cached recipient public key, or nil if sk is nil or destroyed.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil || sk.destroyed {
		return nil
	}
	return sk.pub
}

// MasterSeed copies the 32-byte master seed into a stack array.
func (sk *PrivateKey) MasterSeed() ([32]byte, error) {
	var out [32]byte
	if sk == nil || sk.destroyed {
		return out, pqc.ErrKeyDestroyed
	}
	copy(out[:], sk.masterSeed[:])
	return out, nil
}

// Equal reports whether sk and other hold the same suite and master seed.
func (sk *PrivateKey) Equal(other *PrivateKey) bool {
	if sk == nil || other == nil || sk.destroyed || other.destroyed {
		return false
	}
	if sk.Profile.Spec.ID != other.Profile.Spec.ID {
		return false
	}
	return subtleext.Equal32(&sk.masterSeed, &other.masterSeed) == 1
}

// Destroy wipes the master seed and destroys every expanded stage private key.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	subtleext.Clear32(&sk.masterSeed)
	if sk.x448SK != nil {
		sk.x448SK.Destroy()
		sk.x448SK = nil
	}
	sk.ecdhSK = nil
	for i := range sk.stageSKs {
		if sk.stageSKs[i] != nil {
			sk.stageSKs[i].Destroy()
			sk.stageSKs[i] = nil
		}
	}
	sk.stageSKs = nil
	sk.destroyed = true
}

// HeaderParams carries domain and framing inputs bound into h_0 (and optional PSK).
type HeaderParams struct {
	Header2   []byte
	UserAAD   []byte
	ChunkSize []byte // 4-byte BE chunk size for STREAM; nil for single-shot
	SenderVK  []byte // raw sender verifying key for authbox; nil otherwise
	PSK       []byte // >=32-byte PSK for sealbox PSK modes; nil otherwise
}

// SealResult holds the sealed CascadedEnc header and final DEM/stream state.
// Callers must wipe DEMKey, DEMNonce, and call State.Destroy().
type SealResult struct {
	Enc            []byte // zeroize:public
	State          State
	DEMKey         [32]byte
	DEMNonce       []byte
	TranscriptHash [32]byte
}

// Destroy wipes secret material inside r.
func (r *SealResult) Destroy() {
	if r == nil {
		return
	}
	subtleext.Clear32(&r.DEMKey)
	subtleext.ClearBytes(r.DEMNonce)
	r.DEMNonce = nil
	subtleext.Clear32(&r.TranscriptHash)
	r.State.Destroy()
}

// OpenResult holds the recovered final DEM/stream state after opening CascadedEnc.
// Callers must wipe DEMKey, DEMNonce, and call State.Destroy().
type OpenResult struct {
	State          State
	DEMKey         [32]byte
	DEMNonce       []byte
	TranscriptHash [32]byte
}

// Destroy wipes secret material inside r.
func (r *OpenResult) Destroy() {
	if r == nil {
		return
	}
	subtleext.Clear32(&r.DEMKey)
	subtleext.ClearBytes(r.DEMNonce)
	r.DEMNonce = nil
	subtleext.Clear32(&r.TranscriptHash)
	r.State.Destroy()
}
