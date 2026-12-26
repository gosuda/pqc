package mceliece

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/kemdet"
	"gosuda.org/pqc/conservative/internal/secretmem"
	"gosuda.org/pqc/conservative/internal/subtleext"
	"gosuda.org/pqc/conservative/internal/x448"
)

const (
	// Hybrid460896X448PublicKeySize is mceliece460896 PK (524160B) || X448 PK (56B) = 524216B.
	Hybrid460896X448PublicKeySize = 524160 + x448.Size
	// Hybrid460896X448CiphertextSize is mceliece460896 CT (156B) || X448 EPK (56B) = 212B.
	Hybrid460896X448CiphertextSize = 156 + x448.Size
	// Hybrid460896X448EncapsSeedSize is 32B McEliece seed + 56B X448 ephemeral seed.
	Hybrid460896X448EncapsSeedSize = EncapsSeedSize + x448.Size

	// Hybrid348864X25519PublicKeySize is mceliece348864 PK (261120B) || X25519 PK (32B) = 261152B.
	Hybrid348864X25519PublicKeySize = 261120 + 32
	// Hybrid348864X25519CiphertextSize is mceliece348864 CT (96B) || X25519 EPK (32B) = 128B.
	Hybrid348864X25519CiphertextSize = 96 + 32
	// Hybrid348864X25519EncapsSeedSize is 32B McEliece seed + 32B X25519 ephemeral seed.
	Hybrid348864X25519EncapsSeedSize = EncapsSeedSize + 32

	hybrid460896Label  = "gosuda.pqc.kem.mceliece460896-x448.v1"
	hybrid348864Label  = "gosuda.pqc.kem.mceliece348864-x25519.v1"
	pkHashDomain       = "gosuda.pqc.pkhash.v1"
	combDomain         = "gosuda.pqc.comb.v1"
	skgenDomain        = "gosuda.pqc.skgen.v1"
	x25519RejectDomain = "gosuda.pqc.x25519.reject.v1"
	mc460896PKLen      = 524160
	mc460896CTLen      = 156
	mc348864PKLen      = 261120
	mc348864CTLen      = 96
)

func writeLP16(s *keccak.Sponge, label string) {
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(label)&0xFFFF))
	s.Write(lp[:])
	s.Write([]byte(label))
}

func computeHybridPKHash(out *[64]byte, label string, pkBytes []byte) {
	h := keccak.NewSHA3512()
	h.Write([]byte(pkHashDomain))
	var b [1]byte
	b[0] = 0x01
	h.Write(b[:])
	writeLP16(&h, label)
	h.Write(pkBytes)
	h.Read(out[:])
	h.Zeroize()
}

type mcHybridCombineIn struct {
	label  string
	ssMC   []byte
	ctMC   []byte
	ssEC   []byte
	ctEC   []byte
	pkHash *[64]byte
	pkEC   []byte
}

func combineMcElieceHybrid(out *[SharedKeySize]byte, in mcHybridCombineIn) {
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(combDomain))
	writeLP16(&xof, in.label)
	xof.Write(in.ssMC)
	xof.Write(in.ssEC)
	xof.Write(in.ctMC)
	xof.Write(in.ctEC)
	xof.Write(in.pkHash[:])
	xof.Write(in.pkEC)
	xof.Read(out[:])
	xof.Zeroize()
}

// Hybrid460896X448PublicKey is an immutable Classic McEliece 460896 + X448 public key.
type Hybrid460896X448PublicKey struct {
	mcPK   *PublicKey
	x448PK [x448.Size]byte
	pkHash [64]byte
	raw    []byte
	ok     bool
}

// NewHybrid460896X448PublicKey parses a 524,216-byte mceliece460896+X448 public key.
func NewHybrid460896X448PublicKey(encoding []byte) (*Hybrid460896X448PublicKey, error) {
	if len(encoding) != Hybrid460896X448PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	mcPK, err := NewPublicKey(McEliece460896(), encoding[:mc460896PKLen])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &Hybrid460896X448PublicKey{mcPK: mcPK, raw: make([]byte, Hybrid460896X448PublicKeySize), ok: true}
	copy(pk.x448PK[:], encoding[mc460896PKLen:])
	copy(pk.raw, encoding)
	computeHybridPKHash(&pk.pkHash, hybrid460896Label, encoding[:mc460896PKLen])
	return pk, nil
}

// Bytes returns a fresh copy of the 524,216-byte public key.
func (pk *Hybrid460896X448PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, len(pk.raw))
	copy(out, pk.raw)
	return out
}

// Equal reports whether pk and x represent the same hybrid public key.
func (pk *Hybrid460896X448PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*Hybrid460896X448PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// Encapsulate implements crypto.Encapsulator, returning (sharedKey, ciphertext).
func (pk *Hybrid460896X448PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, Hybrid460896X448CiphertextSize)
	if err := pk.EncapsulateTo(ss, ct); err != nil {
		panic(err)
	}
	return ss, ct
}

// EncapsulateTo writes the 32-byte shared secret and 212-byte ciphertext into caller buffers.
func (pk *Hybrid460896X448PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	if len(sharedKey) != SharedKeySize || len(ciphertext) != Hybrid460896X448CiphertextSize {
		return pqc.ErrShortBuffer
	}
	var ephSK [x448.Size]byte
	_, _ = rand.Read(ephSK[:])
	defer subtleext.Clear56(&ephSK)
	var ssMC [SharedKeySize]byte
	if err := pk.mcPK.EncapsulateTo(ssMC[:], ciphertext[:mc460896CTLen]); err != nil {
		return err
	}
	defer subtleext.Clear32(&ssMC)
	pk.finishEncapsX448(sharedKey, ciphertext, &ssMC, &ephSK)
	return nil
}

// EncapsulateWithSeed implements conservative/internal/kemdet.Encapsulator for KATs.
func (pk *Hybrid460896X448PublicKey) EncapsulateWithSeed(tok kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != Hybrid460896X448EncapsSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssMC, ctMC, err := pk.mcPK.EncapsulateWithSeed(tok, seed[:EncapsSeedSize])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssMC)
	var ssMCBuf [SharedKeySize]byte
	var ephSK [x448.Size]byte
	copy(ssMCBuf[:], ssMC)
	copy(ephSK[:], seed[EncapsSeedSize:])
	defer subtleext.Clear32(&ssMCBuf)
	defer subtleext.Clear56(&ephSK)

	ct := make([]byte, Hybrid460896X448CiphertextSize)
	ss := make([]byte, SharedKeySize)
	copy(ct[:mc460896CTLen], ctMC)
	pk.finishEncapsX448(ss, ct, &ssMCBuf, &ephSK)
	return ss, ct, nil
}

func (pk *Hybrid460896X448PublicKey) finishEncapsX448(sharedKey, ciphertext []byte, ssMC *[SharedKeySize]byte, ephSK *[x448.Size]byte) {
	if len(sharedKey) < SharedKeySize || len(ciphertext) < Hybrid460896X448CiphertextSize {
		return
	}
	ctMC, ctXDst := ciphertext[:mc460896CTLen], ciphertext[mc460896CTLen:Hybrid460896X448CiphertextSize]
	var ctX, ssX [x448.Size]byte
	var ssOut [SharedKeySize]byte
	secretmem.Do(func() {
		x448.ScalarBaseMult(&ctX, ephSK)
		x448.ScalarMult(&ssX, ephSK, &pk.x448PK)
		copy(ctXDst, ctX[:])
		combineMcElieceHybrid(&ssOut, mcHybridCombineIn{
			label: hybrid460896Label, ssMC: ssMC[:], ctMC: ctMC,
			ssEC: ssX[:], ctEC: ctX[:], pkHash: &pk.pkHash, pkEC: pk.x448PK[:],
		})
	})
	copy(sharedKey, ssOut[:])
	subtleext.Clear56(&ssX)
	subtleext.Clear32(&ssOut)
}

// Hybrid460896X448PrivateKey is a Classic McEliece 460896 + X448 decapsulation key.
type Hybrid460896X448PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	mcSK *PrivateKey
	// +checklocks:mu
	x448SK [x448.Size]byte
	// +checklocks:mu
	x448Z [32]byte
	pub   *Hybrid460896X448PublicKey
}

// GenerateHybrid460896X448Key generates a Classic McEliece 460896 + X448 keypair using ws.
func GenerateHybrid460896X448Key(ws *Workspace) (*Hybrid460896X448PrivateKey, error) {
	if ws == nil || ws.params.id != paramID460896 {
		return nil, pqc.ErrInvalidInput
	}
	var rootSeed [SeedSize]byte
	_, _ = rand.Read(rootSeed[:])
	defer subtleext.Clear32(&rootSeed)
	return NewHybrid460896X448PrivateKeyFromSeed(ws, rootSeed[:])
}

// NewHybrid460896X448PrivateKeyFromSeed deterministically derives a mceliece460896+X448 keypair from a 32-byte root seed.
func NewHybrid460896X448PrivateKeyFromSeed(ws *Workspace, seed []byte) (*Hybrid460896X448PrivateKey, error) {
	if ws == nil || ws.params.id != paramID460896 || len(seed) != SeedSize {
		return nil, pqc.ErrInvalidInput
	}
	var expanded [32 + x448.Size + 32]byte
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(skgenDomain))
	writeLP16(&xof, hybrid460896Label)
	xof.Write(seed)
	xof.Read(expanded[:])
	xof.Zeroize()
	defer subtleext.ClearBytes(expanded[:])

	mcSK, err := NewPrivateKeyFromSeedWithWorkspace(ws, expanded[:32])
	if err != nil {
		return nil, err
	}
	var xSK, xPK [x448.Size]byte
	var xZ, seedBuf [32]byte
	copy(seedBuf[:], seed)
	copy(xSK[:], expanded[32:32+x448.Size])
	copy(xZ[:], expanded[32+x448.Size:])
	secretmem.Do(func() {
		x448.ScalarBaseMult(&xPK, &xSK)
	})

	rawPK := make([]byte, Hybrid460896X448PublicKeySize)
	copy(rawPK[:mc460896PKLen], mcSK.PublicKey().raw)
	copy(rawPK[mc460896PKLen:], xPK[:])
	pub := &Hybrid460896X448PublicKey{mcPK: mcSK.PublicKey(), x448PK: xPK, raw: rawPK, ok: true}
	computeHybridPKHash(&pub.pkHash, hybrid460896Label, rawPK[:mc460896PKLen])

	sk := &Hybrid460896X448PrivateKey{seed: seedBuf, mcSK: mcSK, x448SK: xSK, x448Z: xZ, pub: pub}
	subtleext.Clear32(&seedBuf)
	subtleext.Clear56(&xSK)
	subtleext.Clear32(&xZ)
	return sk, nil
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *Hybrid460896X448PrivateKey) PublicKey() *Hybrid460896X448PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Encapsulator implements crypto.Decapsulator.
func (sk *Hybrid460896X448PrivateKey) Encapsulator() crypto.Encapsulator {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Bytes returns a fresh copy of the 32-byte root seed, or nil if destroyed.
func (sk *Hybrid460896X448PrivateKey) Bytes() []byte {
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
func (sk *Hybrid460896X448PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*Hybrid460896X448PrivateKey)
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

func (sk *Hybrid460896X448PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return false
	}
	*dst = sk.seed
	return true
}

// Decapsulate implements crypto.Decapsulator with constant-time X448 implicit rejection.
func (sk *Hybrid460896X448PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		return nil, err
	}
	return ss, nil
}

// DecapsulateTo writes the decapsulated 32-byte shared secret into sharedKey in constant time.
func (sk *Hybrid460896X448PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || sk.mcSK == nil {
		return pqc.ErrInvalidKey
	}
	if len(ciphertext) != Hybrid460896X448CiphertextSize {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	var ssMC [SharedKeySize]byte
	if err := sk.mcSK.DecapsulateTo(ssMC[:], ciphertext[:mc460896CTLen]); err != nil {
		return err
	}
	defer subtleext.Clear32(&ssMC)

	ctMC := ciphertext[:mc460896CTLen]
	var ctX, ssX [x448.Size]byte
	copy(ctX[:], ciphertext[mc460896CTLen:])
	xSKLocal, xZLocal := sk.x448SK, sk.x448Z
	defer func() {
		subtleext.Clear56(&ssX)
		subtleext.Clear56(&xSKLocal)
		subtleext.Clear32(&xZLocal)
	}()

	var ssOut [SharedKeySize]byte
	secretmem.Do(func() {
		x448.ScalarMultImplicitReject(&ssX, &xSKLocal, &ctX, x448.RejectContext{Label: hybrid460896Label, Z: &xZLocal})
		combineMcElieceHybrid(&ssOut, mcHybridCombineIn{
			label: hybrid460896Label, ssMC: ssMC[:], ctMC: ctMC,
			ssEC: ssX[:], ctEC: ctX[:], pkHash: &sk.pub.pkHash, pkEC: sk.pub.x448PK[:],
		})
	})
	copy(sharedKey, ssOut[:])
	subtleext.Clear32(&ssOut)
	return nil
}

// Destroy wipes private key material and marks sk unusable.
func (sk *Hybrid460896X448PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	subtleext.Clear32(&sk.seed)
	subtleext.Clear56(&sk.x448SK)
	subtleext.Clear32(&sk.x448Z)
	if sk.mcSK != nil {
		sk.mcSK.Destroy()
		sk.mcSK = nil
	}
	sk.destroyed = true
}
