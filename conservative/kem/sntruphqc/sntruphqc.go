package sntruphqc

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
	"gosuda.org/pqc/conservative/kem/hqc"
	"gosuda.org/pqc/conservative/kem/sntrup"
)

const (
	pkHashDomain = "gosuda.pqc.pkhash.v1"
	combDomain   = "gosuda.pqc.comb.v1"
	skgenDomain  = "gosuda.pqc.skgen.v1"
)

func writeLP16(s *keccak.Sponge, label string) {
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(label)&0xFFFF))
	s.Write(lp[:])
	s.Write([]byte(label))
}

func computePKHash(out *[64]byte, slot byte, label string, pkBytes []byte) {
	h := keccak.NewSHA3512()
	h.Write([]byte(pkHashDomain))
	var b [1]byte
	b[0] = slot
	h.Write(b[:])
	writeLP16(&h, label)
	h.Write(pkBytes)
	h.Read(out[:])
	h.Zeroize()
}

type combinerInputs struct {
	label    string
	ssSNTRUP []byte
	ssHQC    []byte
	ssX448   *[x448.Size]byte
	ctSNTRUP []byte
	ctHQC    []byte
	ctX448   *[x448.Size]byte
	pkHash1  *[64]byte
	pkHash2  *[64]byte
	pkX448   *[x448.Size]byte
}

func combineUniversal(out *[SharedKeySize]byte, in combinerInputs) {
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(combDomain))
	writeLP16(&xof, in.label)
	xof.Write(in.ssSNTRUP)
	xof.Write(in.ssHQC)
	xof.Write(in.ssX448[:])
	xof.Write(in.ctSNTRUP)
	xof.Write(in.ctHQC)
	xof.Write(in.ctX448[:])
	xof.Write(in.pkHash1[:])
	xof.Write(in.pkHash2[:])
	xof.Write(in.pkX448[:])
	xof.Read(out[:])
	xof.Zeroize()
}

// PublicKey is an immutable 3-way sntrup+HQC+X448 public key implementing crypto.Encapsulator.
type PublicKey struct {
	params  Parameters
	sntPK   *sntrup.PublicKey
	hqcPK   *hqc.PublicKey
	x448PK  [x448.Size]byte
	pkHash1 [64]byte
	pkHash2 [64]byte
	raw     [maxPKBytes]byte
	ok      bool
}

func splitThreeWayEncoding(params Parameters, encoding []byte) (sntEnc, hqcEnc, xEnc []byte, ok bool) {
	sntLen := params.sntrupP.PublicKeySize()
	hqcLen := params.hqcP.PublicKeySize()
	if sntLen <= 0 || hqcLen <= 0 || len(encoding) < sntLen {
		return nil, nil, nil, false
	}
	sntEnc = encoding[:sntLen]
	rem := encoding[sntLen:]
	if len(rem) < hqcLen {
		return nil, nil, nil, false
	}
	hqcEnc = rem[:hqcLen]
	rem = rem[hqcLen:]
	if len(rem) != x448.Size {
		return nil, nil, nil, false
	}
	return sntEnc, hqcEnc, rem, true
}

// NewPublicKey parses and validates a combined sntrup || HQC || X448 public key.
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	pkB := params.pkBytes
	if len(encoding) != pkB || pkB <= 0 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	sntEnc, hqcEnc, xEnc, ok := splitThreeWayEncoding(params, encoding)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	sntPK, err := sntrup.NewPublicKey(params.sntrupP, sntEnc)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	hqcPK, err := hqc.NewPublicKey(params.hqcP, hqcEnc)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, sntPK: sntPK, hqcPK: hqcPK, ok: true}
	copy(pk.x448PK[:], xEnc)
	copy(pk.raw[:pkB], encoding)
	computePKHash(&pk.pkHash1, 0x01, params.label, sntEnc)
	computePKHash(&pk.pkHash2, 0x02, params.label, hqcEnc)
	return pk, nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// Bytes returns a fresh copy of the combined public key encoding.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	pkB := pk.params.pkBytes
	if pkB <= 0 || pkB > maxPKBytes {
		return nil
	}
	out := make([]byte, pkB)
	copy(out, pk.raw[:pkB])
	return out
}

// Equal reports whether pk and x represent the same 3-way hybrid public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	pkB := pk.params.pkBytes
	if pk.params.id != other.params.id || pkB <= 0 || pkB > maxPKBytes {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:pkB], other.raw[:pkB]) == 1
}

// Encapsulate implements crypto.Encapsulator, returning (sharedKey, ciphertext).
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(ss, ct); err != nil {
		panic(err)
	}
	return ss, ct
}

func splitThreeWayCT(params Parameters, buf []byte) (ctSnt, ctHqc, ctX []byte, ok bool) {
	sntCTLen := params.sntrupP.CiphertextSize()
	hqcCTLen := params.hqcP.CiphertextSize()
	if sntCTLen <= 0 || hqcCTLen <= 0 || len(buf) < sntCTLen {
		return nil, nil, nil, false
	}
	ctSnt = buf[:sntCTLen]
	rem := buf[sntCTLen:]
	if len(rem) < hqcCTLen {
		return nil, nil, nil, false
	}
	return ctSnt, rem[:hqcCTLen], rem[hqcCTLen:], true
}

func (pk *PublicKey) encapTwoPQ(ssSnt *[sntrup.SharedKeySize]byte, ssHqc *[hqc.SharedKeySize]byte, ctSnt, ctHqc []byte) error {
	if err := pk.sntPK.EncapsulateTo(ssSnt[:], ctSnt); err != nil {
		return err
	}
	return pk.hqcPK.EncapsulateTo(ssHqc[:], ctHqc)
}

// EncapsulateTo writes the combined 32-byte shared secret and ciphertext into exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ctB := pk.params.ctBytes
	if len(sharedKey) != SharedKeySize || len(ciphertext) != ctB {
		return pqc.ErrShortBuffer
	}
	if ctB <= 0 || ctB > maxCTBytes {
		return pqc.ErrInvalidKey
	}
	var ctBuf [maxCTBytes]byte
	ctSnt, ctHqc, ctXDst, ok := splitThreeWayCT(pk.params, ctBuf[:ctB])
	if !ok {
		return pqc.ErrInvalidKey
	}
	var ssSnt [sntrup.SharedKeySize]byte
	var ssHqc [hqc.SharedKeySize]byte
	var ephSK, ctX, ssX [x448.Size]byte
	var ssOut [SharedKeySize]byte
	_, _ = rand.Read(ephSK[:])
	defer func() {
		subtleext.Clear32(&ssSnt)
		subtleext.Clear32(&ssHqc)
		subtleext.Clear56(&ephSK)
		subtleext.Clear56(&ssX)
		subtleext.Clear32(&ssOut)
	}()
	if err := pk.encapTwoPQ(&ssSnt, &ssHqc, ctSnt, ctHqc); err != nil {
		return err
	}
	secretmem.Do(func() {
		x448.ScalarBaseMult(&ctX, &ephSK)
		x448.ScalarMult(&ssX, &ephSK, &pk.x448PK)
		copy(ctXDst, ctX[:])
		combineUniversal(&ssOut, combinerInputs{
			label: pk.params.label, ssSNTRUP: ssSnt[:], ssHQC: ssHqc[:], ssX448: &ssX,
			ctSNTRUP: ctSnt, ctHQC: ctHqc, ctX448: &ctX,
			pkHash1: &pk.pkHash1, pkHash2: &pk.pkHash2, pkX448: &pk.x448PK,
		})
	})
	copy(ciphertext, ctBuf[:ctB])
	copy(sharedKey, ssOut[:])
	return nil
}

// EncapsulateWithSeed implements conservative/internal/kemdet.Encapsulator for deterministic KATs.
func (pk *PublicKey) EncapsulateWithSeed(tok kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != EncapsSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssSnt, ctSnt, err := pk.sntPK.EncapsulateWithSeed(tok, seed[:sntrup.EncapsSeedSize])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssSnt)

	hqcOff := sntrup.EncapsSeedSize
	ssHqc, ctHqc, err := pk.hqcPK.EncapsulateWithSeed(tok, seed[hqcOff:hqcOff+hqc.EncapsSeedSize])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssHqc)

	var ephSK, ctX, ssX [x448.Size]byte
	copy(ephSK[:], seed[hqcOff+hqc.EncapsSeedSize:])
	defer subtleext.Clear56(&ephSK)
	defer subtleext.Clear56(&ssX)

	x448.ScalarBaseMult(&ctX, &ephSK)
	x448.ScalarMult(&ssX, &ephSK, &pk.x448PK)

	ct := make([]byte, 0, pk.params.ctBytes)
	ct = append(ct, ctSnt...)
	ct = append(ct, ctHqc...)
	ct = append(ct, ctX[:]...)

	var ssOut [SharedKeySize]byte
	combineUniversal(&ssOut, combinerInputs{
		label:    pk.params.label,
		ssSNTRUP: ssSnt,
		ssHQC:    ssHqc,
		ssX448:   &ssX,
		ctSNTRUP: ctSnt,
		ctHQC:    ctHqc,
		ctX448:   &ctX,
		pkHash1:  &pk.pkHash1,
		pkHash2:  &pk.pkHash2,
		pkX448:   &pk.x448PK,
	})
	ss := make([]byte, SharedKeySize)
	copy(ss, ssOut[:])
	subtleext.Clear32(&ssOut)
	return ss, ct, nil
}

// PrivateKey is a 3-way sntrup+HQC+X448 decapsulation key derived from a 32-byte master root seed.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	sntSK *sntrup.PrivateKey
	// +checklocks:mu
	hqcSK *hqc.PrivateKey
	// +checklocks:mu
	x448SK [x448.Size]byte
	// +checklocks:mu
	x448Z [32]byte
	pub   *PublicKey
}

// GenerateKey generates a fresh random 3-way hybrid private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(params, seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

func buildPublicKey(params Parameters, sntPK *sntrup.PublicKey, hqcPK *hqc.PublicKey, xPK [x448.Size]byte) *PublicKey {
	sntPKBytes := sntPK.Bytes()
	hqcPKBytes := hqcPK.Bytes()
	pub := &PublicKey{params: params, sntPK: sntPK, hqcPK: hqcPK, x448PK: xPK, ok: true}
	rawOut := pub.raw[:0]
	rawOut = append(rawOut, sntPKBytes...)
	rawOut = append(rawOut, hqcPKBytes...)
	_ = append(rawOut, xPK[:]...)
	computePKHash(&pub.pkHash1, 0x01, params.label, sntPKBytes)
	computePKHash(&pub.pkHash2, 0x02, params.label, hqcPKBytes)
	return pub
}

// NewPrivateKey derives a 3-way hybrid private key from a 32-byte master root seed using
// SHAKE256("gosuda.pqc.skgen.v1" || LP16(label) || root_seed, 152).
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var expanded [32 + 32 + x448.Size + 32]byte
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(skgenDomain))
	writeLP16(&xof, params.label)
	xof.Write(seed)
	xof.Read(expanded[:])
	xof.Zeroize()
	defer subtleext.ClearBytes(expanded[:])

	sntSK, err := sntrup.NewPrivateKeyFromSeed(params.sntrupP, expanded[:32])
	if err != nil {
		return nil, err
	}
	hqcSK, err := hqc.NewPrivateKey(params.hqcP, expanded[32:64])
	if err != nil {
		sntSK.Destroy()
		return nil, err
	}

	var xSK, xPK [x448.Size]byte
	var xZ, seedBuf [32]byte
	copy(xSK[:], expanded[64:64+x448.Size])
	copy(xZ[:], expanded[64+x448.Size:])
	copy(seedBuf[:], seed)
	x448.ScalarBaseMult(&xPK, &xSK)

	sk := &PrivateKey{
		params: params, seed: seedBuf, sntSK: sntSK, hqcSK: hqcSK,
		x448SK: xSK, x448Z: xZ, pub: buildPublicKey(params, sntSK.PublicKey(), hqcSK.PublicKey(), xPK),
	}
	subtleext.Clear32(&seedBuf)
	subtleext.Clear56(&xSK)
	subtleext.Clear32(&xZ)
	return sk, nil
}

// Parameters returns the parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Encapsulator implements crypto.Decapsulator.
func (sk *PrivateKey) Encapsulator() crypto.Encapsulator {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Bytes returns a fresh copy of the 32-byte master root seed, or nil if destroyed.
func (sk *PrivateKey) Bytes() []byte {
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

// Decapsulate implements crypto.Decapsulator.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		return nil, err
	}
	return ss, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) validateDecapInputs(sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || sk.sntSK == nil || sk.hqcSK == nil {
		return pqc.ErrInvalidKey
	}
	ctB := sk.params.ctBytes
	if len(ciphertext) != ctB || ctB <= 0 || ctB > maxCTBytes {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	return nil
}

// DecapsulateTo decapsulates all three components in constant time (including unconditional
// X448 implicit rejection on low-order points) and combines them via Universal Kitchen-Sink Combiner.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.validateDecapInputs(sharedKey, ciphertext); err != nil {
		return err
	}
	ctB := sk.params.ctBytes
	if ctB <= 0 || ctB > maxCTBytes {
		return pqc.ErrInvalidCiphertext
	}
	var ctLocal [maxCTBytes]byte
	copy(ctLocal[:ctB], ciphertext)
	defer subtleext.ClearBytes(ctLocal[:])

	ctSnt, ctHqc, ctXSlice, ok := splitThreeWayCT(sk.params, ctLocal[:ctB])
	if !ok {
		return pqc.ErrInvalidCiphertext
	}
	var ctX, ssX [x448.Size]byte
	copy(ctX[:], ctXSlice)
	xSKLocal := sk.x448SK
	xZLocal := sk.x448Z
	var ssSnt [sntrup.SharedKeySize]byte
	var ssHqc [hqc.SharedKeySize]byte
	var ssOut [SharedKeySize]byte
	defer func() {
		subtleext.Clear32(&ssSnt)
		subtleext.Clear32(&ssHqc)
		subtleext.Clear56(&ssX)
		subtleext.Clear56(&xSKLocal)
		subtleext.Clear32(&xZLocal)
		subtleext.Clear32(&ssOut)
	}()

	if err := sk.sntSK.DecapsulateTo(ssSnt[:], ctSnt); err != nil {
		return err
	}
	if err := sk.hqcSK.DecapsulateTo(ssHqc[:], ctHqc); err != nil {
		return err
	}
	secretmem.Do(func() {
		x448.ScalarMultImplicitReject(&ssX, &xSKLocal, &ctX, x448.RejectContext{Label: sk.params.label, Z: &xZLocal})
		combineUniversal(&ssOut, combinerInputs{
			label: sk.params.label, ssSNTRUP: ssSnt[:], ssHQC: ssHqc[:], ssX448: &ssX,
			ctSNTRUP: ctSnt, ctHQC: ctHqc, ctX448: &ctX,
			pkHash1: &sk.pub.pkHash1, pkHash2: &sk.pub.pkHash2, pkX448: &sk.pub.x448PK,
		})
	})
	copy(sharedKey, ssOut[:])
	return nil
}

// Destroy wipes all private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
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
	if sk.sntSK != nil {
		sk.sntSK.Destroy()
		sk.sntSK = nil
	}
	if sk.hqcSK != nil {
		sk.hqcSK.Destroy()
		sk.hqcSK = nil
	}
	sk.destroyed = true
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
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
	idA, okA := sk.copySeedSnapshot(&a)
	idB, okB := other.copySeedSnapshot(&b)
	eq := okA && okB && idA == idB && subtleext.Equal32(&a, &b) == 1
	subtleext.Clear32(&a)
	subtleext.Clear32(&b)
	return eq
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) (uint8, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return 0, false
	}
	*dst = sk.seed
	return sk.params.id, true
}
