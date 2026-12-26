package mceliece

import (
	"crypto"
	"crypto/ecdh"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/kemdet"
	"gosuda.org/pqc/conservative/internal/secretmem"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

func validateX25519PublicKey(pub *ecdh.PublicKey) error {
	var probe [32]byte
	probe[0] = 8
	sk, err := ecdh.X25519().NewPrivateKey(probe[:])
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ss, err := sk.ECDH(pub)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	subtleext.ClearBytes(ss)
	return nil
}

// Hybrid348864X25519PublicKey is an immutable Classic McEliece 348864 + X25519 public key.
type Hybrid348864X25519PublicKey struct {
	mcPK   *PublicKey
	x25PK  *ecdh.PublicKey
	ecRaw  [32]byte
	pkHash [64]byte
	raw    []byte
	ok     bool
}

// NewHybrid348864X25519PublicKey parses a 261,152-byte mceliece348864+X25519 public key.
// Rejects low-order X25519 points at parse time so Encapsulate never panics on wire inputs.
func NewHybrid348864X25519PublicKey(encoding []byte) (*Hybrid348864X25519PublicKey, error) {
	if len(encoding) != Hybrid348864X25519PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	mcPK, err := NewPublicKey(McEliece348864(), encoding[:mc348864PKLen])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	x25, err := ecdh.X25519().NewPublicKey(encoding[mc348864PKLen:])
	if err != nil || validateX25519PublicKey(x25) != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &Hybrid348864X25519PublicKey{mcPK: mcPK, x25PK: x25, raw: make([]byte, Hybrid348864X25519PublicKeySize), ok: true}
	copy(pk.ecRaw[:], encoding[mc348864PKLen:])
	copy(pk.raw, encoding)
	computeHybridPKHash(&pk.pkHash, hybrid348864Label, encoding[:mc348864PKLen])
	return pk, nil
}

// Bytes returns a fresh copy of the 261,152-byte public key.
func (pk *Hybrid348864X25519PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, len(pk.raw))
	copy(out, pk.raw)
	return out
}

// Equal reports whether pk and x represent the same hybrid public key.
func (pk *Hybrid348864X25519PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*Hybrid348864X25519PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// Encapsulate implements crypto.Encapsulator, returning (sharedKey, ciphertext).
func (pk *Hybrid348864X25519PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, Hybrid348864X25519CiphertextSize)
	if err := pk.EncapsulateTo(ss, ct); err != nil {
		panic(err)
	}
	return ss, ct
}

// EncapsulateTo writes the 32-byte shared secret and 128-byte ciphertext into caller buffers.
func (pk *Hybrid348864X25519PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	if len(sharedKey) != SharedKeySize || len(ciphertext) != Hybrid348864X25519CiphertextSize {
		return pqc.ErrShortBuffer
	}
	var ephSeed [32]byte
	_, _ = rand.Read(ephSeed[:])
	defer subtleext.Clear32(&ephSeed)
	var ssMC [SharedKeySize]byte
	if err := pk.mcPK.EncapsulateTo(ssMC[:], ciphertext[:mc348864CTLen]); err != nil {
		return err
	}
	defer subtleext.Clear32(&ssMC)
	return pk.finishEncapsX25519(sharedKey, ciphertext, &ssMC, &ephSeed)
}

// EncapsulateWithSeed implements conservative/internal/kemdet.Encapsulator for KATs.
func (pk *Hybrid348864X25519PublicKey) EncapsulateWithSeed(tok kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != Hybrid348864X25519EncapsSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssMC, ctMC, err := pk.mcPK.EncapsulateWithSeed(tok, seed[:EncapsSeedSize])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssMC)
	var ssMCBuf, ephSeed [32]byte
	copy(ssMCBuf[:], ssMC)
	copy(ephSeed[:], seed[EncapsSeedSize:])
	defer subtleext.Clear32(&ssMCBuf)
	defer subtleext.Clear32(&ephSeed)

	ct := make([]byte, Hybrid348864X25519CiphertextSize)
	ss := make([]byte, SharedKeySize)
	copy(ct[:mc348864CTLen], ctMC)
	if err := pk.finishEncapsX25519(ss, ct, &ssMCBuf, &ephSeed); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func (pk *Hybrid348864X25519PublicKey) finishEncapsX25519(sharedKey, ciphertext []byte, ssMC, ephSeed *[32]byte) error {
	if len(sharedKey) < SharedKeySize || len(ciphertext) < Hybrid348864X25519CiphertextSize {
		return pqc.ErrShortBuffer
	}
	ephSK, err := ecdh.X25519().NewPrivateKey(ephSeed[:])
	if err != nil {
		return pqc.ErrInvalidInput
	}
	xSS, err := ephSK.ECDH(pk.x25PK)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(xSS)

	ctMC, ctECDst := ciphertext[:mc348864CTLen], ciphertext[mc348864CTLen:Hybrid348864X25519CiphertextSize]
	copy(ctECDst, ephSK.PublicKey().Bytes())
	var ssOut [SharedKeySize]byte
	secretmem.Do(func() {
		combineMcElieceHybrid(&ssOut, mcHybridCombineIn{
			label: hybrid348864Label, ssMC: ssMC[:], ctMC: ctMC,
			ssEC: xSS, ctEC: ctECDst, pkHash: &pk.pkHash, pkEC: pk.ecRaw[:],
		})
	})
	copy(sharedKey, ssOut[:])
	subtleext.Clear32(&ssOut)
	return nil
}

// Hybrid348864X25519PrivateKey is a Classic McEliece 348864 + X25519 decapsulation key.
type Hybrid348864X25519PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	mcSK *PrivateKey
	// +checklocks:mu
	x25SK *ecdh.PrivateKey
	// +checklocks:mu
	x25Z [32]byte
	pub  *Hybrid348864X25519PublicKey
}

// GenerateHybrid348864X25519Key generates a Classic McEliece 348864 + X25519 keypair using ws.
func GenerateHybrid348864X25519Key(ws *Workspace) (*Hybrid348864X25519PrivateKey, error) {
	if ws == nil || ws.params.id != paramID348864 {
		return nil, pqc.ErrInvalidInput
	}
	var rootSeed [SeedSize]byte
	_, _ = rand.Read(rootSeed[:])
	defer subtleext.Clear32(&rootSeed)
	return NewHybrid348864X25519PrivateKeyFromSeed(ws, rootSeed[:])
}

// NewHybrid348864X25519PrivateKeyFromSeed deterministically derives a mceliece348864+X25519 keypair from a 32-byte seed.
func NewHybrid348864X25519PrivateKeyFromSeed(ws *Workspace, seed []byte) (*Hybrid348864X25519PrivateKey, error) {
	if ws == nil || ws.params.id != paramID348864 || len(seed) != SeedSize {
		return nil, pqc.ErrInvalidInput
	}
	var expanded [32 + 32 + 32]byte
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(skgenDomain))
	writeLP16(&xof, hybrid348864Label)
	xof.Write(seed)
	xof.Read(expanded[:])
	xof.Zeroize()
	defer subtleext.ClearBytes(expanded[:])

	mcSK, err := NewPrivateKeyFromSeedWithWorkspace(ws, expanded[:32])
	if err != nil {
		return nil, err
	}
	x25SK, err := ecdh.X25519().NewPrivateKey(expanded[32:64])
	if err != nil {
		mcSK.Destroy()
		return nil, err
	}
	var seedBuf, xZ [32]byte
	copy(seedBuf[:], seed)
	copy(xZ[:], expanded[64:96])

	rawPK := make([]byte, Hybrid348864X25519PublicKeySize)
	copy(rawPK[:mc348864PKLen], mcSK.PublicKey().raw)
	copy(rawPK[mc348864PKLen:], x25SK.PublicKey().Bytes())
	pub := &Hybrid348864X25519PublicKey{mcPK: mcSK.PublicKey(), x25PK: x25SK.PublicKey(), raw: rawPK, ok: true}
	copy(pub.ecRaw[:], rawPK[mc348864PKLen:])
	computeHybridPKHash(&pub.pkHash, hybrid348864Label, rawPK[:mc348864PKLen])

	sk := &Hybrid348864X25519PrivateKey{seed: seedBuf, mcSK: mcSK, x25SK: x25SK, x25Z: xZ, pub: pub}
	subtleext.Clear32(&seedBuf)
	subtleext.Clear32(&xZ)
	return sk, nil
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *Hybrid348864X25519PrivateKey) PublicKey() *Hybrid348864X25519PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Encapsulator implements crypto.Decapsulator.
func (sk *Hybrid348864X25519PrivateKey) Encapsulator() crypto.Encapsulator {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Bytes returns a fresh copy of the 32-byte root seed, or nil if destroyed.
func (sk *Hybrid348864X25519PrivateKey) Bytes() []byte {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return nil
	}
	out := make([]byte, SeedSize)
	copy(out, sk.seed[:])
	return out
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *Hybrid348864X25519PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*Hybrid348864X25519PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	var a, b [SeedSize]byte
	okA := sk.copySeedSnapshot(&a)
	okB := other.copySeedSnapshot(&b)
	eq := okA && okB && subtleext.Equal32(&a, &b) == 1
	subtleext.Clear32(&a)
	subtleext.Clear32(&b)
	return eq
}

func (sk *Hybrid348864X25519PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return false
	}
	*dst = sk.seed
	return true
}

// Decapsulate implements crypto.Decapsulator with constant-time X25519 implicit rejection.
func (sk *Hybrid348864X25519PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		return nil, err
	}
	return ss, nil
}

func decapX25519ImplicitReject(out *[32]byte, x25SK *ecdh.PrivateKey, z *[32]byte, ctEC []byte) {
	var ssRej [32]byte
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(x25519RejectDomain))
	writeLP16(&xof, hybrid348864Label)
	xof.Write(z[:])
	xof.Write(ctEC)
	xof.Read(ssRej[:])
	xof.Zeroize()

	var ssOK [32]byte
	var ok uint8
	if peer, err := ecdh.X25519().NewPublicKey(ctEC); err == nil {
		if raw, err := x25SK.ECDH(peer); err == nil && len(raw) == 32 {
			copy(ssOK[:], raw)
			subtleext.ClearBytes(raw)
			ok = 1
		}
	}
	*out = ssRej
	subtleext.Copy32(ok, out, &ssOK)
	subtleext.Clear32(&ssOK)
	subtleext.Clear32(&ssRej)
}

// DecapsulateTo writes the decapsulated 32-byte shared secret into sharedKey in constant time.
func (sk *Hybrid348864X25519PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || sk.mcSK == nil || sk.x25SK == nil {
		return pqc.ErrInvalidKey
	}
	if len(ciphertext) != Hybrid348864X25519CiphertextSize {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	var ssMC [SharedKeySize]byte
	if err := sk.mcSK.DecapsulateTo(ssMC[:], ciphertext[:mc348864CTLen]); err != nil {
		return err
	}
	defer subtleext.Clear32(&ssMC)

	ctMC, ctEC := ciphertext[:mc348864CTLen], ciphertext[mc348864CTLen:]
	x25Local, xZLocal := sk.x25SK, sk.x25Z
	defer subtleext.Clear32(&xZLocal)
	var ssEC, ssOut [SharedKeySize]byte
	secretmem.Do(func() {
		decapX25519ImplicitReject(&ssEC, x25Local, &xZLocal, ctEC)
		combineMcElieceHybrid(&ssOut, mcHybridCombineIn{
			label: hybrid348864Label, ssMC: ssMC[:], ctMC: ctMC,
			ssEC: ssEC[:], ctEC: ctEC, pkHash: &sk.pub.pkHash, pkEC: sk.pub.ecRaw[:],
		})
	})
	copy(sharedKey, ssOut[:])
	subtleext.Clear32(&ssEC)
	subtleext.Clear32(&ssOut)
	return nil
}

// Destroy wipes private key material and marks sk unusable.
func (sk *Hybrid348864X25519PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	subtleext.Clear32(&sk.seed)
	subtleext.Clear32(&sk.x25Z)
	sk.x25SK = nil
	if sk.mcSK != nil {
		sk.mcSK.Destroy()
		sk.mcSK = nil
	}
	sk.destroyed = true
}
