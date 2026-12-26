package frodohybrid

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
	"gosuda.org/pqc/conservative/internal/x448"
	"gosuda.org/pqc/conservative/kem/frodo"
	"gosuda.org/pqc/conservative/kem/sntrup"
)

// PublicKey is an immutable FrodoKEM hybrid public key implementing crypto.Encapsulator.
type PublicKey struct {
	params  Parameters
	sntPK   *sntrup.PublicKey
	frodoPK *frodo.PublicKey
	x25PK   *ecdh.PublicKey
	ecRaw   [x448.Size]byte
	pkHash1 [64]byte
	pkHash2 [64]byte
	raw     [maxPKBytes]byte
	ok      bool
}

func parsePKParts(params Parameters, encoding []byte) (sEnc, fEnc, ecEnc []byte, ok bool) {
	rem := encoding
	if params.hasSNTRUP {
		sLen := params.sntrupP.PublicKeySize()
		if sLen <= 0 || len(rem) < sLen {
			return nil, nil, nil, false
		}
		sEnc = rem[:sLen]
		rem = rem[sLen:]
	}
	fLen := params.frodoP.PublicKeySize()
	if fLen <= 0 || len(rem) < fLen {
		return nil, nil, nil, false
	}
	fEnc = rem[:fLen]
	rem = rem[fLen:]
	if len(rem) != params.ecSize {
		return nil, nil, nil, false
	}
	return sEnc, fEnc, rem, true
}

// NewPublicKey parses and validates a combined FrodoKEM hybrid public key.
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	pkB, ecSz := params.pkBytes, params.ecSize
	if len(encoding) != pkB || pkB <= 0 || pkB > maxPKBytes || ecSz <= 0 || ecSz > x448.Size {
		return nil, pqc.ErrInvalidKey
	}
	sEnc, fEnc, ecEnc, ok := parsePKParts(params, encoding)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, ok: true}
	if err := pk.initSubKeys(sEnc, fEnc, ecEnc); err != nil {
		return nil, err
	}
	copy(pk.ecRaw[:ecSz], ecEnc)
	copy(pk.raw[:pkB], encoding)
	return pk, nil
}

func (pk *PublicKey) initSubKeys(sEnc, fEnc, ecEnc []byte) error {
	p := pk.params
	if p.hasSNTRUP {
		sPK, err := sntrup.NewPublicKey(p.sntrupP, sEnc)
		if err != nil {
			return pqc.ErrInvalidKey
		}
		pk.sntPK = sPK
		computePKHash(&pk.pkHash1, 0x01, p.label, sEnc)
	}
	fPK, err := frodo.NewPublicKey(p.frodoP, fEnc)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	pk.frodoPK = fPK
	computePKHash(&pk.pkHash2, p.frodoSlot(), p.label, fEnc)
	if p.useX25519 {
		xPK, err := ecdh.X25519().NewPublicKey(ecEnc)
		if err != nil || validateX25519PublicKey(xPK) != nil {
			return pqc.ErrInvalidKey
		}
		pk.x25PK = xPK
	}
	return nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// Bytes returns a fresh copy of the public key encoding.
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

// Equal reports whether pk and x represent the same hybrid public key.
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

func (pk *PublicKey) encapsPQInto(ssSnt, ctSnt, ssFrodo, ctFrodo []byte) error {
	if pk.params.hasSNTRUP {
		if err := pk.sntPK.EncapsulateTo(ssSnt, ctSnt); err != nil {
			return err
		}
	}
	return pk.frodoPK.EncapsulateTo(ssFrodo, ctFrodo)
}

// EncapsulateTo writes the combined 32-byte shared secret and ciphertext into exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	if len(sharedKey) != SharedKeySize || len(ciphertext) != pk.params.ctBytes {
		return pqc.ErrShortBuffer
	}
	return pk.encapsToCore(sharedKey, ciphertext)
}

func (pk *PublicKey) encapsToCore(sharedKey, ciphertext []byte) error {
	p := pk.params
	var ctBuf [maxCTBytes]byte
	var ssSnt [sntrup.SharedKeySize]byte
	var ssFrodo [32]byte
	var ssEC, ctEC, ecSeed [x448.Size]byte
	var ssOut [SharedKeySize]byte
	defer func() {
		subtleext.Clear32(&ssSnt)
		subtleext.Clear32(&ssFrodo)
		subtleext.Clear56(&ssEC)
		subtleext.Clear56(&ecSeed)
		subtleext.Clear32(&ssOut)
	}()

	ctBufSlice, ok1 := sliceExact(ctBuf[:], p.ctBytes)
	ssFrodoSl, ok2 := sliceExact(ssFrodo[:], p.frodoP.SharedKeySize())
	ecSeedSl, ok3 := sliceExact(ecSeed[:], p.ecSize)
	ctSnt, ctFrodo, ctECOut, ok4 := splitEncapCTBuf(p, ctBufSlice)
	if !ok1 || !ok2 || !ok3 || !ok4 {
		return pqc.ErrInvalidKey
	}
	if err := pk.encapsPQInto(ssSnt[:], ctSnt, ssFrodoSl, ctFrodo); err != nil {
		return err
	}
	_, _ = rand.Read(ecSeedSl)
	if err := pk.encapsEC(&ssEC, &ctEC, ecSeedSl); err != nil {
		return err
	}
	pk.finishEncapToCombine(&ssOut, ctECOut, encapCombineSlices{
		ssSnt: &ssSnt, ssFrodo: ssFrodoSl, ssEC: &ssEC, ctEC: &ctEC, ctSnt: ctSnt, ctFrodo: ctFrodo,
	})
	copy(ciphertext, ctBufSlice)
	copy(sharedKey, ssOut[:])
	return nil
}

type encapCombineSlices struct {
	ssSnt   *[sntrup.SharedKeySize]byte
	ssFrodo []byte
	ssEC    *[x448.Size]byte
	ctEC    *[x448.Size]byte
	ctSnt   []byte
	ctFrodo []byte
}

func (pk *PublicKey) finishEncapToCombine(ssOut *[SharedKeySize]byte, ctECOut []byte, in encapCombineSlices) {
	p := pk.params
	ssECSl, ok1 := sliceExact(in.ssEC[:], p.ecSize)
	ctECSl, ok2 := sliceExact(in.ctEC[:], p.ecSize)
	pkECSl, ok3 := sliceExact(pk.ecRaw[:], p.ecSize)
	if !ok1 || !ok2 || !ok3 {
		return
	}
	copy(ctECOut, ctECSl)
	var sntSSSlice []byte
	if p.hasSNTRUP {
		sntSSSlice = in.ssSnt[:]
	}
	combineHybrid(ssOut, hybridCombineArgs{
		p: p, ssSnt: sntSSSlice, ssFrodo: in.ssFrodo, ssEC: ssECSl,
		ctSnt: in.ctSnt, ctFrodo: in.ctFrodo, ctEC: ctECSl,
		pkHash1: &pk.pkHash1, pkHash2: &pk.pkHash2, pkEC: pkECSl,
	})
}

// EncapsulateWithSeed implements conservative/internal/kemdet.Encapsulator for KATs.
func (pk *PublicKey) EncapsulateWithSeed(tok kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != pk.params.EncapsSeedSize() {
		return nil, nil, pqc.ErrInvalidInput
	}
	return pk.encapsDeterministic(tok, seed)
}

func (pk *PublicKey) encapsEC(ssEC, ctEC *[x448.Size]byte, ecSeed []byte) error {
	if pk.params.useX25519 {
		if len(ecSeed) < 32 {
			return pqc.ErrInvalidInput
		}
		ephSK, err := ecdh.X25519().NewPrivateKey(ecSeed[:32])
		if err != nil {
			return pqc.ErrInvalidInput
		}
		xSS, err := ephSK.ECDH(pk.x25PK)
		if err != nil {
			return pqc.ErrInvalidKey
		}
		copy(ssEC[:32], xSS)
		subtleext.ClearBytes(xSS)
		copy(ctEC[:32], ephSK.PublicKey().Bytes())
		return nil
	}
	if len(ecSeed) < x448.Size {
		return pqc.ErrInvalidInput
	}
	var ephSK [x448.Size]byte
	copy(ephSK[:], ecSeed[:x448.Size])
	x448.ScalarBaseMult(ctEC, &ephSK)
	x448.ScalarMult(ssEC, &ephSK, &pk.ecRaw)
	subtleext.Clear56(&ephSK)
	return nil
}

func (pk *PublicKey) encapsPQParts(tok kemdet.Token, seed []byte) (ssSnt, ctSnt, ssFrodo, ctFrodo, remSeed []byte, err error) {
	p := pk.params
	remSeed = seed
	if p.hasSNTRUP {
		if len(remSeed) < sntrup.EncapsSeedSize {
			return nil, nil, nil, nil, nil, pqc.ErrInvalidInput
		}
		ssSnt, ctSnt, err = pk.sntPK.EncapsulateWithSeed(tok, remSeed[:sntrup.EncapsSeedSize])
		if err != nil {
			return nil, nil, nil, nil, nil, err
		}
		remSeed = remSeed[sntrup.EncapsSeedSize:]
	}
	fSeedLen := p.frodoP.EncapsSeedSize()
	if fSeedLen <= 0 || len(remSeed) < fSeedLen {
		subtleext.ClearBytes(ssSnt)
		return nil, nil, nil, nil, nil, pqc.ErrInvalidInput
	}
	ssFrodo, ctFrodo, err = pk.frodoPK.EncapsulateWithSeed(tok, remSeed[:fSeedLen])
	if err != nil {
		subtleext.ClearBytes(ssSnt)
		return nil, nil, nil, nil, nil, err
	}
	return ssSnt, ctSnt, ssFrodo, ctFrodo, remSeed[fSeedLen:], nil
}

func (pk *PublicKey) encapsDeterministic(tok kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	p := pk.params
	ecSz := p.ecSize
	if ecSz <= 0 || ecSz > x448.Size {
		return nil, nil, pqc.ErrInvalidKey
	}
	ssSnt, ctSnt, ssFrodo, ctFrodo, ecSeed, err := pk.encapsPQParts(tok, seed)
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssSnt)
	defer subtleext.ClearBytes(ssFrodo)

	var ssEC, ctEC [x448.Size]byte
	defer subtleext.Clear56(&ssEC)
	if err := pk.encapsEC(&ssEC, &ctEC, ecSeed); err != nil {
		return nil, nil, err
	}
	ct := make([]byte, 0, p.ctBytes)
	if p.hasSNTRUP {
		ct = append(ct, ctSnt...)
	}
	ct = append(ct, ctFrodo...)
	ct = append(ct, ctEC[:ecSz]...)

	var ssOut [SharedKeySize]byte
	combineHybrid(&ssOut, hybridCombineArgs{
		p: p, ssSnt: ssSnt, ssFrodo: ssFrodo, ssEC: ssEC[:ecSz],
		ctSnt: ctSnt, ctFrodo: ctFrodo, ctEC: ctEC[:ecSz],
		pkHash1: &pk.pkHash1, pkHash2: &pk.pkHash2, pkEC: pk.ecRaw[:ecSz],
	})
	ss := make([]byte, SharedKeySize)
	copy(ss, ssOut[:])
	subtleext.Clear32(&ssOut)
	return ss, ct, nil
}

// PrivateKey is a FrodoKEM hybrid decapsulation key derived from a 32-byte master root seed.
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
	frodoSK *frodo.PrivateKey
	// +checklocks:mu
	x25SK *ecdh.PrivateKey
	// +checklocks:mu
	x448SK [x448.Size]byte
	// +checklocks:mu
	ecZ [32]byte
	pub *PublicKey
}

// GenerateKey generates a fresh random FrodoKEM hybrid private key.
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

func expandMasterSeed(params Parameters, seed []byte, dst *[32 + 112 + x448.Size + 32]byte) ([]byte, error) {
	expandLen := params.frodoP.SeedSize() + params.ecSize + 32
	if params.hasSNTRUP {
		expandLen += 32
	}
	if expandLen <= 0 || expandLen > len(dst) {
		return nil, pqc.ErrInvalidInput
	}
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(skgenDomain))
	writeLP16(&xof, params.label)
	xof.Write(seed)
	xof.Read(dst[:expandLen])
	xof.Zeroize()
	return dst[:expandLen], nil
}

type derivedSubKeys struct {
	sntSK   *sntrup.PrivateKey
	frodoSK *frodo.PrivateKey
	x25SK   *ecdh.PrivateKey
	x448SK  [x448.Size]byte
	ecPK    [x448.Size]byte
	ecZ     [32]byte
}

func (d *derivedSubKeys) cleanup() {
	if d.frodoSK != nil {
		d.frodoSK.Destroy()
	}
	if d.sntSK != nil {
		d.sntSK.Destroy()
	}
	subtleext.Clear56(&d.x448SK)
	subtleext.Clear32(&d.ecZ)
}

func deriveSubKeys(params Parameters, expanded []byte) (derivedSubKeys, error) {
	var out derivedSubKeys
	rem := expanded
	var err error
	if params.hasSNTRUP {
		if len(rem) < 32 {
			return out, pqc.ErrInvalidInput
		}
		if out.sntSK, err = sntrup.NewPrivateKeyFromSeed(params.sntrupP, rem[:32]); err != nil {
			return out, err
		}
		rem = rem[32:]
	}
	fSeedLen := params.frodoP.SeedSize()
	if fSeedLen <= 0 || len(rem) < fSeedLen {
		out.cleanup()
		return out, pqc.ErrInvalidInput
	}
	if out.frodoSK, err = frodo.NewPrivateKeyFromSeed(params.frodoP, rem[:fSeedLen]); err != nil {
		out.cleanup()
		return out, err
	}
	if err := deriveECSubKey(params, &out, rem[fSeedLen:]); err != nil {
		out.cleanup()
		return out, err
	}
	return out, nil
}

func deriveECSubKey(params Parameters, out *derivedSubKeys, rem []byte) error {
	ecSz := params.ecSize
	if ecSz <= 0 || ecSz > x448.Size || len(rem) < ecSz {
		return pqc.ErrInvalidInput
	}
	if params.useX25519 {
		x25SK, err := ecdh.X25519().NewPrivateKey(rem[:ecSz])
		if err != nil {
			return err
		}
		out.x25SK = x25SK
		copy(out.ecPK[:32], x25SK.PublicKey().Bytes())
	} else {
		copy(out.x448SK[:], rem[:ecSz])
		x448.ScalarBaseMult(&out.ecPK, &out.x448SK)
	}
	copy(out.ecZ[:], rem[ecSz:])
	return nil
}

func buildHybridPublicKey(params Parameters, sub *derivedSubKeys) *PublicKey {
	ecSz := params.ecSize
	pub := &PublicKey{params: params, frodoPK: sub.frodoSK.PublicKey(), ecRaw: sub.ecPK, ok: true}
	rawOut := pub.raw[:0]
	if params.hasSNTRUP {
		pub.sntPK = sub.sntSK.PublicKey()
		sPKBytes := pub.sntPK.Bytes()
		rawOut = append(rawOut, sPKBytes...)
		computePKHash(&pub.pkHash1, 0x01, params.label, sPKBytes)
	}
	fPKBytes := pub.frodoPK.Bytes()
	rawOut = append(rawOut, fPKBytes...)
	computePKHash(&pub.pkHash2, params.frodoSlot(), params.label, fPKBytes)
	if ecSz > 0 && ecSz <= x448.Size {
		_ = append(rawOut, sub.ecPK[:ecSz]...)
	}
	if params.useX25519 {
		pub.x25PK = sub.x25SK.PublicKey()
	}
	return pub
}

// NewPrivateKey derives a FrodoKEM hybrid private key deterministically from a 32-byte master root seed.
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var expandedBuf [32 + 112 + x448.Size + 32]byte
	expanded, err := expandMasterSeed(params, seed, &expandedBuf)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(expanded)

	sub, err := deriveSubKeys(params, expanded)
	if err != nil {
		return nil, err
	}
	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{
		params: params, seed: seedBuf, sntSK: sub.sntSK, frodoSK: sub.frodoSK,
		x25SK: sub.x25SK, x448SK: sub.x448SK, ecZ: sub.ecZ,
		pub: buildHybridPublicKey(params, &sub),
	}
	subtleext.Clear32(&seedBuf)
	subtleext.Clear56(&sub.x448SK)
	subtleext.Clear32(&sub.ecZ)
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
	if sk.pub == nil || sk.frodoSK == nil {
		return pqc.ErrInvalidKey
	}
	p := sk.params
	if len(ciphertext) != p.ctBytes || p.ctBytes <= 0 || p.ctBytes > maxCTBytes {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	return nil
}

func splitHybridCT(p Parameters, ct []byte) (ctSnt, ctFrodo, ctEC []byte, ok bool) {
	rem := ct
	if p.hasSNTRUP {
		sLen := p.sntrupP.CiphertextSize()
		if sLen <= 0 || len(rem) < sLen {
			return nil, nil, nil, false
		}
		ctSnt = rem[:sLen]
		rem = rem[sLen:]
	}
	fLen := p.frodoP.CiphertextSize()
	if fLen <= 0 || len(rem) < fLen {
		return nil, nil, nil, false
	}
	return ctSnt, rem[:fLen], rem[fLen:], true
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapPQSubKeys(ssSnt *[sntrup.SharedKeySize]byte, ssFrodo []byte, ctSnt, ctFrodo []byte) error {
	if sk.params.hasSNTRUP {
		if err := sk.sntSK.DecapsulateTo(ssSnt[:], ctSnt); err != nil {
			return err
		}
	}
	return sk.frodoSK.DecapsulateTo(ssFrodo, ctFrodo)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapFinalize(sharedKey, ctLocal []byte) error {
	p := sk.params
	ecSz, fSSLen := p.ecSize, p.frodoP.SharedKeySize()
	if ecSz <= 0 || ecSz > x448.Size || fSSLen <= 0 || fSSLen > 32 {
		return pqc.ErrInvalidCiphertext
	}
	ctSnt, ctFrodo, ctECSlice, ok := splitHybridCT(p, ctLocal)
	if !ok {
		return pqc.ErrInvalidCiphertext
	}
	var ssSnt [sntrup.SharedKeySize]byte
	var ssFrodo [32]byte
	ssFrodoSlice := ssFrodo[:fSSLen]
	defer subtleext.Clear32(&ssSnt)
	defer subtleext.Clear32(&ssFrodo)
	if err := sk.decapPQSubKeys(&ssSnt, ssFrodoSlice, ctSnt, ctFrodo); err != nil {
		return err
	}
	if ecSz <= 0 || ecSz > len(sk.pub.ecRaw) {
		return pqc.ErrInvalidKey
	}
	key := ecKeySnapshot{x25SK: sk.x25SK, x448SK: sk.x448SK, ecZ: sk.ecZ}
	var ssEC [x448.Size]byte
	var ssOut [SharedKeySize]byte
	ssECSlice := ssEC[:ecSz]
	pkECSlice := sk.pub.ecRaw[:ecSz]
	defer func() {
		subtleext.Clear56(&key.x448SK)
		subtleext.Clear32(&key.ecZ)
		subtleext.Clear56(&ssEC)
		subtleext.Clear32(&ssOut)
	}()
	secretmem.Do(func() {
		decapECImplicitReject(p, &ssEC, ctECSlice, &key)
		combineHybrid(&ssOut, hybridCombineArgs{
			p: p, ssSnt: ssSnt[:], ssFrodo: ssFrodoSlice, ssEC: ssECSlice,
			ctSnt: ctSnt, ctFrodo: ctFrodo, ctEC: ctECSlice,
			pkHash1: &sk.pub.pkHash1, pkHash2: &sk.pub.pkHash2, pkEC: pkECSlice,
		})
	})
	copy(sharedKey, ssOut[:])
	return nil
}

// DecapsulateTo writes the combined 32-byte shared secret into sharedKey in constant time.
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
	return sk.decapFinalize(sharedKey, ctLocal[:ctB])
}

type ecKeySnapshot struct {
	x25SK  *ecdh.PrivateKey
	x448SK [x448.Size]byte
	ecZ    [32]byte
}

func decapECImplicitReject(p Parameters, ssEC *[x448.Size]byte, ctEC []byte, key *ecKeySnapshot) {
	if !p.useX25519 {
		var ctX [x448.Size]byte
		copy(ctX[:], ctEC)
		x448.ScalarMultImplicitReject(ssEC, &key.x448SK, &ctX, x448.RejectContext{Label: p.label, Z: &key.ecZ})
		return
	}
	var rej [32]byte
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(x25RejDomain))
	writeLP16(&xof, p.label)
	xof.Write(key.ecZ[:])
	xof.Write(ctEC)
	xof.Read(rej[:])
	xof.Zeroize()
	defer subtleext.Clear32(&rej)

	peerPK, err := ecdh.X25519().NewPublicKey(ctEC)
	if err != nil {
		copy(ssEC[:32], rej[:])
		return
	}
	rawSS, err := key.x25SK.ECDH(peerPK)
	if err != nil {
		copy(ssEC[:32], rej[:])
		return
	}
	copy(ssEC[:32], rawSS)
	subtleext.ClearBytes(rawSS)
}

// Destroy wipes all private key material and marks sk unusable.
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
	subtleext.Clear32(&sk.ecZ)
	if sk.sntSK != nil {
		sk.sntSK.Destroy()
		sk.sntSK = nil
	}
	if sk.frodoSK != nil {
		sk.frodoSK.Destroy()
		sk.frodoSK = nil
	}
	sk.x25SK = nil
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
