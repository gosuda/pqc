package cascade

import (
	"crypto"
	"crypto/ecdh"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// GenerateIdentity generates a fresh static identity keypair for Default() suite 0x21.
func GenerateIdentity() (*Identity, error) {
	return Default().GenerateIdentity()
}

// GenerateIdentity generates a fresh static identity keypair for suite s.
func (s Suite) GenerateIdentity() (*Identity, error) {
	if support := s.Support(pqc.OpGenerateKey); !support.Allowed {
		return nil, support.Reason
	}
	var seed [masterSeedSize]byte
	defer subtleext.Clear32(&seed)
	_, _ = rand.Read(seed[:])
	return s.ImportIdentitySeed(seed[:])
}

// ImportIdentitySeed deterministically expands a 32-byte master seed into a static Identity
// for suite s using SHAKE256 stage-framed derivation.
func (s Suite) ImportIdentitySeed(seed []byte) (*Identity, error) {
	if support := s.Support(pqc.OpImportSeed); !support.Allowed {
		return nil, support.Reason
	}
	if len(seed) != masterSeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var master [masterSeedSize]byte
	copy(master[:], seed)
	defer subtleext.Clear32(&master)

	decafSK, p521SK, pk0, err := s.deriveStage0Identity(&master)
	if err != nil {
		return nil, err
	}
	stageSKs, err := s.derivePQIdentityStages(&master)
	if err != nil {
		if decafSK != nil {
			decafSK.Destroy()
		}
		return nil, err
	}
	pub, err := s.buildStaticPublicKey(pk0, stageSKs)
	if err != nil {
		if decafSK != nil {
			decafSK.Destroy()
		}
		destroyKEMSlice(stageSKs)
		return nil, err
	}
	s.dropExternalKeys(stageSKs)
	return &Identity{
		suite:      s.clone(),
		ok:         true,
		masterSeed: master,
		decafSK:    decafSK,
		p521SK:     p521SK,
		stageSKs:   stageSKs,
		pub:        pub,
	}, nil
}

func (s Suite) deriveStage0Identity(master *[masterSeedSize]byte) (*decaf448.Scalar, *ecdh.PrivateKey, []byte, error) {
	if s.isCPace() {
		return deriveDecaf448Identity(uint16(s.spec.ID), master)
	}
	return deriveP521Identity(uint16(s.spec.ID), master)
}

func deriveDecaf448Identity(suiteID uint16, master *[masterSeedSize]byte) (*decaf448.Scalar, *ecdh.PrivateKey, []byte, error) {
	var buf [decaf448.WideSeedLen]byte
	defer subtleext.ClearBytes(buf[:])
	for ctr := range uint32(maxIdentitySeedTries) {
		deriveIdentitySeed(identitySeedParams{
			StageLabel: "s0",
			SuiteID:    suiteID,
			MasterSeed: master,
			Counter:    ctr,
		}, buf[:])
		sc, err := decaf448.NewScalarFromUniformBytes(buf[:])
		subtleext.ClearBytes(buf[:])
		if err == nil {
			pk := sc.BasePublicKey().Bytes()
			return sc, nil, pk[:], nil
		}
	}
	return nil, nil, nil, pqc.ErrInvalidKey
}

func deriveP521Identity(suiteID uint16, master *[masterSeedSize]byte) (*decaf448.Scalar, *ecdh.PrivateKey, []byte, error) {
	var cand [66]byte
	defer subtleext.ClearBytes(cand[:])
	curve := ecdh.P521()
	for ctr := range uint32(maxIdentitySeedTries) {
		deriveIdentitySeed(identitySeedParams{
			StageLabel: "s0",
			SuiteID:    suiteID,
			MasterSeed: master,
			Counter:    ctr,
		}, cand[:])
		cand[0] &= 0x01
		sk, err := curve.NewPrivateKey(cand[:])
		subtleext.ClearBytes(cand[:])
		if err == nil {
			return nil, sk, sk.PublicKey().Bytes(), nil
		}
	}
	return nil, nil, nil, pqc.ErrInvalidKey
}

func (s Suite) dropExternalKeys(keys []pqc.KEMDecapsulator) {
	for i, stage := range s.stages {
		if !policy.BuiltinStage(stage) {
			keys[i].Destroy()
			keys[i] = nil
		}
	}
}

func (s Suite) derivePQIdentityStage(master *[masterSeedSize]byte, i int) (pqc.KEMDecapsulator, error) {
	labels := [2]string{"kem1", "kem2"}
	st := s.stages[i]
	seed := make([]byte, st.SeedSize())
	defer subtleext.ClearBytes(seed)
	deriveIdentitySeed(identitySeedParams{StageLabel: labels[i], SuiteID: uint16(s.spec.ID), MasterSeed: master}, seed)
	dk, err := st.ExpandPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	if policy.IsNil(dk) {
		return nil, pqc.ErrInvalidKey
	}
	return dk, nil
}

func (s Suite) derivePQIdentityStages(master *[masterSeedSize]byte) ([]pqc.KEMDecapsulator, error) {
	stageSKs := make([]pqc.KEMDecapsulator, len(s.stages))
	for i := range s.stages {
		dk, err := s.derivePQIdentityStage(master, i)
		if err != nil {
			destroyKEMSlice(stageSKs)
			return nil, err
		}
		stageSKs[i] = dk
	}
	return stageSKs, nil
}

func (s Suite) buildStaticPublicKey(pk0 []byte, stageSKs []pqc.KEMDecapsulator) (*StaticPublicKey, error) {
	raw := make([]byte, 0, s.spec.KEMPKSize)
	raw = append(raw, pk0...)
	for _, dk := range stageSKs {
		raw = append(raw, dk.PublicKey()...)
	}
	return s.parseStaticPublicKeyRaw(raw)
}

// ParseIdentity parses a 34-byte v3 KeyHeader-encoded static identity seed for suite s.
func (s Suite) ParseIdentity(encoded []byte) (*Identity, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawSeed, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindCascadeStaticSK, s.spec.ID)
	if err != nil {
		return nil, err
	}
	return s.ImportIdentitySeed(rawSeed)
}

// ParseStaticPublicKey parses a v3 KeyHeader-encoded static public key for suite s.
func (s Suite) ParseStaticPublicKey(encoded []byte) (*StaticPublicKey, error) {
	if err := s.Support(pqc.OpImportPublicKey).Reason; err != nil {
		return nil, err
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindCascadeStaticPK, s.spec.ID)
	if err != nil {
		return nil, err
	}
	return s.parseStaticPublicKeyRaw(raw)
}

func (s Suite) parseStaticPublicKeyRaw(raw []byte) (*StaticPublicKey, error) {
	if !s.valid() || len(raw) != s.spec.KEMPKSize {
		return nil, pqc.ErrInvalidKey
	}
	cp := make([]byte, len(raw))
	copy(cp, raw)
	pk0Len := s.pk0Size()

	pk := &StaticPublicKey{
		suite:    s.clone(),
		raw:      cp,
		stagePKs: make([][]byte, len(s.stages)),
	}
	if s.isCPace() {
		bp, err := decaf448.NewBasePoint(cp[:pk0Len])
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.decafPK = bp
	} else {
		p521, err := ecdh.P521().NewPublicKey(cp[:pk0Len])
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.p521PK = p521
	}

	off := pk0Len
	for i, st := range s.stages {
		end := off + st.PublicKeySize()
		if err := st.ValidatePublicKey(cp[off:end]); err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.stagePKs[i] = cp[off:end]
		off = end
	}
	return pk, nil
}

// Identity holds a static CascadePQS v3 identity keypair with concurrent-safe Destroy.
type Identity struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	ok    bool
	suite Suite
	// +checklocks:mu
	masterSeed [masterSeedSize]byte
	// +checklocks:mu
	decafSK *decaf448.Scalar
	// +checklocks:mu
	p521SK *ecdh.PrivateKey
	// +checklocks:mu
	stageSKs []pqc.KEMDecapsulator
	pub      *StaticPublicKey // zeroize:public
}

// PublicKey returns the immutable StaticPublicKey corresponding to id.
func (id *Identity) PublicKey() *StaticPublicKey {
	if id == nil {
		return nil
	}
	return id.pub
}

// ExportBinary encodes id as KeyHeader(2B, KeyKindCascadeStaticSK) || masterSeed(32B).
func (id *Identity) ExportBinary() ([]byte, error) {
	if id == nil || !id.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	id.mu.RLock()
	defer id.mu.RUnlock()
	if id.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindCascadeStaticSK,
		SuiteID: id.suite.spec.ID,
	})
	out := make([]byte, wire.KeyHeaderSize+masterSeedSize)
	copy(out[:wire.KeyHeaderSize], hdr[:])
	copy(out[wire.KeyHeaderSize:], id.masterSeed[:])
	return out, nil
}

// ExportSeed returns a fresh 32-byte copy of id's master seed.
func (id *Identity) ExportSeed() ([]byte, error) {
	if id == nil || !id.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	id.mu.RLock()
	defer id.mu.RUnlock()
	if id.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if !id.ok {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, masterSeedSize)
	copy(out, id.masterSeed[:])
	return out, nil
}

// Destroy wipes all static private key material from id. Repeated calls are idempotent.
//
//go:noinline
func (id *Identity) Destroy() {
	if id == nil {
		return
	}
	id.mu.Lock()
	defer id.mu.Unlock()
	if id.destroyed {
		return
	}
	subtleext.Clear32(&id.masterSeed)
	if id.decafSK != nil {
		id.decafSK.Destroy()
		id.decafSK = nil
	}
	id.p521SK = nil
	for i := range id.stageSKs {
		if id.stageSKs[i] != nil {
			id.stageSKs[i].Destroy()
			id.stageSKs[i] = nil
		}
	}
	id.stageSKs = nil
	id.ok = false
	id.destroyed = true
}

func (id *Identity) checkAlive() error {
	if id == nil || !id.suite.valid() {
		return pqc.ErrInvalidKey
	}
	id.mu.RLock()
	defer id.mu.RUnlock()
	if id.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !id.ok {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (id *Identity) dhStatic0(peerRaw []byte) ([]byte, error) {
	if id == nil {
		return nil, pqc.ErrInvalidKey
	}
	id.mu.RLock()
	defer id.mu.RUnlock()
	if id.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if !id.ok {
		return nil, pqc.ErrInvalidKey
	}
	if id.suite.isCPace() {
		bp, err := decaf448.NewBasePoint(peerRaw)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		ss, err := id.decafSK.DH(bp)
		if err != nil {
			return nil, err
		}
		out := make([]byte, decaf448.ElementSize)
		copy(out, ss[:])
		subtleext.Clear56(&ss)
		return out, nil
	}
	peerPK, err := ecdh.P521().NewPublicKey(peerRaw)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return id.p521SK.ECDH(peerPK)
}

func (id *Identity) decapsStaticStage(stageIdx int, ct []byte) ([]byte, error) {
	if id == nil {
		return nil, pqc.ErrInvalidKey
	}
	id.mu.RLock()
	if id.destroyed {
		id.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if !id.ok || stageIdx < 0 || stageIdx >= len(id.stageSKs) {
		id.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	if id.stageSKs[stageIdx] != nil {
		defer id.mu.RUnlock()
		return id.stageSKs[stageIdx].Decapsulate(ct)
	}
	// An injected stage can call Destroy. Materialize only this operation's
	// key from a snapshot so no identity lock spans the provider callback.
	master := id.masterSeed
	id.mu.RUnlock()
	defer subtleext.Clear32(&master)
	dk, err := id.suite.derivePQIdentityStage(&master, stageIdx)
	if err != nil {
		return nil, err
	}
	defer dk.Destroy()
	return dk.Decapsulate(ct)
}

// StaticPublicKey is an immutable CascadePQS v3 static public key bound to a Suite.
type StaticPublicKey struct {
	suite    Suite
	raw      []byte
	decafPK  decaf448.BasePoint
	p521PK   *ecdh.PublicKey
	stagePKs [][]byte
}

// MarshalBinary encodes pk as KeyHeader(2B, KeyKindCascadeStaticPK) || S_raw.
func (pk *StaticPublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the Wire v3 public key to dst.
func (pk *StaticPublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || len(pk.raw) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindCascadeStaticPK,
		SuiteID: pk.suite.spec.ID,
	})
	dst = growAppendBuf(dst, wire.KeyHeaderSize+len(pk.raw))
	dst = append(dst, hdr[:]...)
	return append(dst, pk.raw...), nil
}

// Equal reports whether x is a *StaticPublicKey with identical SuiteID and raw key bytes.
func (pk *StaticPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*StaticPublicKey)
	if !ok || pk == nil || other == nil || !pk.suite.valid() || !other.suite.valid() {
		return false
	}
	if pk.suite.spec.ID != other.suite.spec.ID || len(pk.raw) == 0 {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}
