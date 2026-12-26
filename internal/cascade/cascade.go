package cascade

import (
	"crypto/ecdh"
	"crypto/hkdf"
	"crypto/rand"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/binary"
	"hash"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/x448"
)

// Profile defines a validated 2-stage or 3-stage serial cascaded IES suite.
type Profile struct {
	Spec      pqc.SuiteSpec
	Classical pqc.ClassicalKEMID
	AEAD      pqc.AEADID
	Stages    []pqc.StageKEM
}

// ValidateProfile checks that prof has consistent classical, PQ stage, AEAD, and wire-size metadata.
func ValidateProfile(prof Profile) error {
	if prof.Spec.ID == 0 || prof.Spec.KEMSKSize != 32 {
		return pqc.ErrUnsupportedSuite
	}
	if prof.Classical.PublicKeySize() == 0 || prof.Classical.SeedSize() == 0 {
		return pqc.ErrUnsupportedSuite
	}
	if prof.Spec.ClassicalKEM != 0 && prof.Spec.ClassicalKEM != prof.Classical {
		return pqc.ErrSuiteMismatch
	}
	if len(prof.Stages) != 1 && len(prof.Stages) != 2 {
		return pqc.ErrUnsupportedSuite
	}
	if prof.Spec.StageCount != 0 && int(prof.Spec.StageCount) != 1+len(prof.Stages) {
		return pqc.ErrSuiteMismatch
	}
	if prof.Spec.AEAD != prof.AEAD {
		return pqc.ErrSuiteMismatch
	}
	tagSize, err := boxaead.TagSize(prof.AEAD)
	if err != nil || tagSize != prof.Spec.TagSize {
		return pqc.ErrSuiteMismatch
	}
	if _, err := boxaead.NonceSize(prof.AEAD); err != nil {
		return pqc.ErrSuiteMismatch
	}
	pkTotal := prof.Classical.PublicKeySize()
	encTotal := prof.Classical.PublicKeySize()
	for _, st := range prof.Stages {
		if st.Name == "" || st.SeedSize < 32 || st.PublicKeySize <= 0 || st.CiphertextSize <= 0 || st.SharedKeySize < 24 {
			return pqc.ErrInvalidInput
		}
		if st.DerivePublicKey == nil || st.ExpandPrivateKey == nil || st.DestroyPrivateKey == nil ||
			st.Encapsulate == nil || st.Decapsulate == nil {
			return pqc.ErrInvalidInput
		}
		pkTotal += st.PublicKeySize
		encTotal += st.CiphertextSize + tagSize
	}
	if pkTotal != prof.Spec.KEMPKSize || encTotal != prof.Spec.EncOrSaltSize {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// CloneProfile returns a deep copy of prof with an isolated Stages slice.
func CloneProfile(prof Profile) Profile {
	cp := prof
	cp.Stages = append([]pqc.StageKEM(nil), prof.Stages...)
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
	switch prof.Classical {
	case pqc.ClassicalKEMX448:
		xpk, err := x448.NewPublicKey(pk0Bytes)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.x448PK = xpk
	case pqc.ClassicalKEMP384:
		epk, err := ecdh.P384().NewPublicKey(pk0Bytes)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.ecdhPK = epk
	case pqc.ClassicalKEMP521:
		epk, err := ecdh.P521().NewPublicKey(pk0Bytes)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.ecdhPK = epk
	default:
		return nil, pqc.ErrUnsupportedSuite
	}

	parts := make([][]byte, 0, 1+len(prof.Stages))
	parts = append(parts, pk0Bytes)
	off := pk0Len
	for i, st := range prof.Stages {
		end := off + st.PublicKeySize
		pk.StagePKs[i] = buf[off:end]
		parts = append(parts, pk.StagePKs[i])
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
	stageSKs   []any
	pub        *PublicKey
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
		stageSKs: make([]any, len(prof.Stages)),
	}
	copy(sk.masterSeed[:], masterSeed)

	// Stage 0 classical key derivation.
	stageSeed0 := DeriveStageSeed(uint16(prof.Spec.ID), 0, prof.Classical.String(), sk.masterSeed[:], prof.Classical.SeedSize())
	defer subtleext.ClearBytes(stageSeed0)

	var pk0Bytes []byte
	switch prof.Classical {
	case pqc.ClassicalKEMX448:
		xsk, err := x448.NewPrivateKey(stageSeed0)
		if err != nil {
			sk.Destroy()
			return nil, pqc.ErrInvalidKey
		}
		sk.x448SK = xsk
		pk0Bytes = xsk.PublicKey().Bytes()
	case pqc.ClassicalKEMP384, pqc.ClassicalKEMP521:
		esk, err := deriveECDHKeyPair(prof.Classical, stageSeed0)
		if err != nil {
			sk.Destroy()
			return nil, pqc.ErrInvalidKey
		}
		sk.ecdhSK = esk
		pk0Bytes = esk.PublicKey().Bytes()
	default:
		sk.Destroy()
		return nil, pqc.ErrUnsupportedSuite
	}

	rawPK := make([]byte, 0, prof.Spec.KEMPKSize)
	rawPK = append(rawPK, pk0Bytes...)

	for i, st := range prof.Stages {
		stageSeed := DeriveStageSeed(uint16(prof.Spec.ID), uint8(i+1), st.Name, sk.masterSeed[:], st.SeedSize)
		stagePK, err := st.DerivePublicKey(stageSeed)
		if err != nil || len(stagePK) != st.PublicKeySize {
			subtleext.ClearBytes(stageSeed)
			sk.Destroy()
			return nil, pqc.ErrInvalidKey
		}
		stageSK, err := st.ExpandPrivateKey(stageSeed)
		subtleext.ClearBytes(stageSeed)
		if err != nil {
			sk.Destroy()
			return nil, pqc.ErrInvalidKey
		}
		sk.stageSKs[i] = stageSK
		rawPK = append(rawPK, stagePK...)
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
	for i, stageSK := range sk.stageSKs {
		if stageSK != nil && i < len(sk.Profile.Stages) && sk.Profile.Stages[i].DestroyPrivateKey != nil {
			sk.Profile.Stages[i].DestroyPrivateKey(stageSK) // zeroize:callback-destroy
		}
		sk.stageSKs[i] = nil
	}
	sk.stageSKs = nil
	if sk.pub != nil {
		subtleext.Clear32(&sk.pub.PKHash)
	}
	sk.destroyed = true
}

// HeaderParams carries domain and framing inputs bound into h_0 (and optional PSK).
type HeaderParams struct {
	Header9   []byte
	UserAAD   []byte
	ChunkSize []byte // 4-byte BE chunk size for STREAM; nil for single-shot
	SenderVK  []byte // raw sender verifying key for authbox; nil otherwise
	PSK       []byte // 32-byte PSK for authbox/psk; nil otherwise
	PSKID     []byte // out-of-band PSK ID for authbox/psk; nil otherwise
}

// SealResult holds the sealed CascadedEnc header and final DEM/stream state.
// Callers must wipe DEMKey, DEMNonce, and call State.Destroy().
type SealResult struct {
	Enc            []byte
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

// SealHeader executes the 2-stage or 3-stage serial cascaded header envelope.
func SealHeader(pub *PublicKey, params HeaderParams) (SealResult, error) {
	if pub == nil {
		return SealResult{}, pqc.ErrInvalidKey
	}
	prof := pub.Profile
	nonceLen, err := boxaead.NonceSize(prof.AEAD)
	if err != nil {
		return SealResult{}, err
	}

	epk0, ss0, err := stage0Encap(pub)
	if err != nil {
		return SealResult{}, err
	}
	defer subtleext.ClearBytes(ss0)

	var st State
	if len(params.PSK) > 0 {
		st = InitPSK(uint16(prof.Spec.ID), params.Header9, pub.PKHash, epk0, params.UserAAD, params.PSK, params.PSKID)
	} else {
		st = Init(uint16(prof.Spec.ID), params.Header9, pub.PKHash, epk0, params.UserAAD, params.ChunkSize, params.SenderVK)
	}

	h0 := st.TranscriptHash()
	k0, n0 := st.AdvanceStage(nil, ss0, nonceLen)
	defer subtleext.Clear32(&k0)
	defer subtleext.ClearBytes(n0)

	ss1, ct1, err := prof.Stages[0].Encapsulate(pub.StagePKs[0])
	if err != nil {
		st.Destroy()
		return SealResult{}, err
	}
	defer subtleext.ClearBytes(ss1)

	k1, n1 := st.AdvanceStage(ct1, ss1, nonceLen)

	var env0 []byte
	var finalKey [32]byte
	var finalNonce []byte

	if len(prof.Stages) == 1 {
		env0, err = boxaead.SealSingle(boxaead.Op{
			AEADID: prof.AEAD,
			Key:    &k0,
			Nonce:  n0,
			AAD:    h0[:],
		}, nil, ct1)
		if err != nil {
			subtleext.Clear32(&k1)
			subtleext.ClearBytes(n1)
			st.Destroy()
			return SealResult{}, err
		}
		finalKey = k1
		finalNonce = n1
	} else {
		defer subtleext.Clear32(&k1)
		defer subtleext.ClearBytes(n1)
		h1 := st.TranscriptHash()

		ss2, ct2, err := prof.Stages[1].Encapsulate(pub.StagePKs[1])
		if err != nil {
			st.Destroy()
			return SealResult{}, err
		}
		defer subtleext.ClearBytes(ss2)

		k2, n2 := st.AdvanceStage(ct2, ss2, nonceLen)

		env1, err := boxaead.SealSingle(boxaead.Op{
			AEADID: prof.AEAD,
			Key:    &k1,
			Nonce:  n1,
			AAD:    h1[:],
		}, nil, ct2)
		if err != nil {
			subtleext.Clear32(&k2)
			subtleext.ClearBytes(n2)
			st.Destroy()
			return SealResult{}, err
		}
		inner0 := make([]byte, 0, len(ct1)+len(env1))
		inner0 = append(inner0, ct1...)
		inner0 = append(inner0, env1...)
		env0, err = boxaead.SealSingle(boxaead.Op{
			AEADID: prof.AEAD,
			Key:    &k0,
			Nonce:  n0,
			AAD:    h0[:],
		}, nil, inner0)
		subtleext.ClearBytes(inner0)
		subtleext.ClearBytes(env1)
		if err != nil {
			subtleext.Clear32(&k2)
			subtleext.ClearBytes(n2)
			st.Destroy()
			return SealResult{}, err
		}
		finalKey = k2
		finalNonce = n2
	}

	if len(params.PSK) > 0 {
		subtleext.Clear32(&finalKey)
		subtleext.ClearBytes(finalNonce)
		finalKey, finalNonce = st.MixPSKFinal(params.PSK, params.PSKID, nonceLen)
	}

	enc := make([]byte, 0, prof.Spec.EncOrSaltSize)
	enc = append(enc, epk0...)
	enc = append(enc, env0...)
	if len(enc) != prof.Spec.EncOrSaltSize {
		subtleext.Clear32(&finalKey)
		subtleext.ClearBytes(finalNonce)
		st.Destroy()
		return SealResult{}, pqc.ErrInvalidInput
	}
	return SealResult{
		Enc:            enc,
		State:          st,
		DEMKey:         finalKey,
		DEMNonce:       finalNonce,
		TranscriptHash: st.TranscriptHash(),
	}, nil
}

// OpenHeader decrypts and validates a 2-stage or 3-stage CascadedEnc header envelope.
// Every stage failure wipes intermediates and returns uniform pqc.ErrOpenFailed.
func OpenHeader(sk *PrivateKey, enc []byte, params HeaderParams) (OpenResult, error) {
	if sk == nil || sk.destroyed {
		return OpenResult{}, pqc.ErrKeyDestroyed
	}
	prof := sk.Profile
	if len(enc) != prof.Spec.EncOrSaltSize {
		return OpenResult{}, pqc.ErrOpenFailed
	}
	nonceLen, err := boxaead.NonceSize(prof.AEAD)
	if err != nil {
		return OpenResult{}, pqc.ErrOpenFailed
	}
	tagSize := prof.Spec.TagSize
	pk0Len := prof.Classical.PublicKeySize()
	epk0 := enc[:pk0Len]
	env0 := enc[pk0Len:]

	ss0, err := stage0Decap(sk, epk0)
	if err != nil {
		return OpenResult{}, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(ss0)

	var st State
	if len(params.PSK) > 0 {
		st = InitPSK(uint16(prof.Spec.ID), params.Header9, sk.pub.PKHash, epk0, params.UserAAD, params.PSK, params.PSKID)
	} else {
		st = Init(uint16(prof.Spec.ID), params.Header9, sk.pub.PKHash, epk0, params.UserAAD, params.ChunkSize, params.SenderVK)
	}

	h0 := st.TranscriptHash()
	k0, n0 := st.AdvanceStage(nil, ss0, nonceLen)
	defer subtleext.Clear32(&k0)
	defer subtleext.ClearBytes(n0)

	inner0, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: prof.AEAD,
		Key:    &k0,
		Nonce:  n0,
		AAD:    h0[:],
	}, nil, env0)
	if err != nil {
		st.Destroy()
		return OpenResult{}, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(inner0)

	ct1Len := prof.Stages[0].CiphertextSize
	var finalKey [32]byte
	var finalNonce []byte

	if len(prof.Stages) == 1 {
		if len(inner0) != ct1Len {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}
		ss1, err := prof.Stages[0].Decapsulate(sk.stageSKs[0], inner0)
		if err != nil {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}
		defer subtleext.ClearBytes(ss1)
		finalKey, finalNonce = st.AdvanceStage(inner0, ss1, nonceLen)
	} else {
		ct2Len := prof.Stages[1].CiphertextSize
		if len(inner0) != ct1Len+ct2Len+tagSize {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}
		ct1 := inner0[:ct1Len]
		env1 := inner0[ct1Len:]

		ss1, err := prof.Stages[0].Decapsulate(sk.stageSKs[0], ct1)
		if err != nil {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}
		defer subtleext.ClearBytes(ss1)

		k1, n1 := st.AdvanceStage(ct1, ss1, nonceLen)
		defer subtleext.Clear32(&k1)
		defer subtleext.ClearBytes(n1)
		h1 := st.TranscriptHash()

		ct2, err := boxaead.OpenSingle(boxaead.Op{
			AEADID: prof.AEAD,
			Key:    &k1,
			Nonce:  n1,
			AAD:    h1[:],
		}, nil, env1)
		if err != nil {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}
		defer subtleext.ClearBytes(ct2)
		if len(ct2) != ct2Len {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}

		ss2, err := prof.Stages[1].Decapsulate(sk.stageSKs[1], ct2)
		if err != nil {
			st.Destroy()
			return OpenResult{}, pqc.ErrOpenFailed
		}
		defer subtleext.ClearBytes(ss2)
		finalKey, finalNonce = st.AdvanceStage(ct2, ss2, nonceLen)
	}

	if len(params.PSK) > 0 {
		subtleext.Clear32(&finalKey)
		subtleext.ClearBytes(finalNonce)
		finalKey, finalNonce = st.MixPSKFinal(params.PSK, params.PSKID, nonceLen)
	}

	return OpenResult{
		State:          st,
		DEMKey:         finalKey,
		DEMNonce:       finalNonce,
		TranscriptHash: st.TranscriptHash(),
	}, nil
}

func stage0Encap(pub *PublicKey) (epk0, ss0 []byte, err error) {
	switch pub.Profile.Classical {
	case pqc.ClassicalKEMX448:
		eph, err := x448.GenerateKey()
		if err != nil {
			return nil, nil, err
		}
		defer eph.Destroy()
		var ss [x448.SharedKeySize]byte
		var ecdhErr error
		secretmem.Do(func() {
			ecdhErr = eph.ECDHTo(ss[:], pub.x448PK)
		})
		if ecdhErr != nil {
			subtleext.Clear56(&ss)
			return nil, nil, ecdhErr
		}
		outSS := make([]byte, x448.SharedKeySize)
		copy(outSS, ss[:])
		subtleext.Clear56(&ss)
		return eph.PublicKey().Bytes(), outSS, nil
	case pqc.ClassicalKEMP384:
		return ecdhStage0Encap(ecdh.P384(), pub.ecdhPK)
	case pqc.ClassicalKEMP521:
		return ecdhStage0Encap(ecdh.P521(), pub.ecdhPK)
	default:
		return nil, nil, pqc.ErrUnsupportedSuite
	}
}

func ecdhStage0Encap(curve ecdh.Curve, remote *ecdh.PublicKey) ([]byte, []byte, error) {
	eph, err := curve.GenerateKey(rand.Reader)
	if err != nil {
		return nil, nil, err
	}
	ss, err := eph.ECDH(remote)
	if err != nil {
		return nil, nil, err
	}
	return eph.PublicKey().Bytes(), ss, nil
}

func stage0Decap(sk *PrivateKey, epk0 []byte) ([]byte, error) {
	switch sk.Profile.Classical {
	case pqc.ClassicalKEMX448:
		peer, err := x448.NewPublicKey(epk0)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		var ss [x448.SharedKeySize]byte
		var ecdhErr error
		secretmem.Do(func() {
			ecdhErr = sk.x448SK.ECDHTo(ss[:], peer)
		})
		if ecdhErr != nil {
			subtleext.Clear56(&ss)
			return nil, pqc.ErrOpenFailed
		}
		outSS := make([]byte, x448.SharedKeySize)
		copy(outSS, ss[:])
		subtleext.Clear56(&ss)
		return outSS, nil
	case pqc.ClassicalKEMP384:
		peer, err := ecdh.P384().NewPublicKey(epk0)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return sk.ecdhSK.ECDH(peer)
	case pqc.ClassicalKEMP521:
		peer, err := ecdh.P521().NewPublicKey(epk0)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return sk.ecdhSK.ECDH(peer)
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

// deriveECDHKeyPair implements RFC 9180 Section 7.1.3 DeriveKeyPair for P-384 and P-521.
func deriveECDHKeyPair(c pqc.ClassicalKEMID, ikm []byte) (*ecdh.PrivateKey, error) {
	var (
		curve   ecdh.Curve
		hFunc   func() hash.Hash
		kemID   uint16
		nsk     int
		bitmask byte
	)
	switch c {
	case pqc.ClassicalKEMP384:
		curve = ecdh.P384()
		hFunc = sha512.New384
		kemID = 0x0011
		nsk = 48
		bitmask = 0xFF
	case pqc.ClassicalKEMP521:
		curve = ecdh.P521()
		hFunc = sha512.New
		kemID = 0x0012
		nsk = 66
		bitmask = 0x01
	default:
		return nil, pqc.ErrUnsupportedSuite
	}

	var suiteID [5]byte
	suiteID[0], suiteID[1], suiteID[2] = 'K', 'E', 'M'
	binary.BigEndian.PutUint16(suiteID[3:5], kemID)

	// LabeledExtract(salt="", label="dkp_prk", ikm)
	const versionLabel = "HPKE-v1"
	const prkLabel = "dkp_prk"
	labeledIKM := make([]byte, 0, len(versionLabel)+len(suiteID)+len(prkLabel)+len(ikm))
	labeledIKM = append(labeledIKM, versionLabel...)
	labeledIKM = append(labeledIKM, suiteID[:]...)
	labeledIKM = append(labeledIKM, prkLabel...)
	labeledIKM = append(labeledIKM, ikm...)

	dkpPRK, err := hkdf.Extract(hFunc, labeledIKM, nil)
	subtleext.ClearBytes(labeledIKM)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(dkpPRK)

	// LabeledExpand(dkp_prk, "candidate", I2OSP(counter, 1), Nsk)
	const candLabel = "candidate"
	var infoBuf [2 + len(versionLabel) + 5 + len(candLabel) + 1]byte
	binary.BigEndian.PutUint16(infoBuf[0:2], uint16(nsk))
	off := 2
	off += copy(infoBuf[off:], versionLabel)
	off += copy(infoBuf[off:], suiteID[:])
	off += copy(infoBuf[off:], candLabel)

	for counter := range 256 {
		infoBuf[off] = byte(counter)
		cand, err := hkdf.Expand(hFunc, dkpPRK, string(infoBuf[:]), nsk)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		cand[0] &= bitmask
		sk, err := curve.NewPrivateKey(cand)
		subtleext.ClearBytes(cand)
		if err == nil {
			return sk, nil
		}
	}
	return nil, pqc.ErrInvalidKey
}
