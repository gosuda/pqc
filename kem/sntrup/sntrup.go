// Package sntrup implements Streamlined NTRU Prime (sntrup761, sntrup1013, sntrup1277)
// per libntruprime in constant-time Go with zero decryption failure rate.
package sntrup

import (
	"crypto"
	"crypto/rand"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

const (
	sntrupKeygenDomain = "gosuda.pqc.sntrup.keygen.v1"
	sntrupEncapsDomain = "gosuda.pqc.sntrup.encaps.v1"
)

// hashPrefix computes SHA-512(prefix || data)[:32] per libntruprime.
func hashPrefix(out *[32]byte, prefix byte, data []byte) {
	h := sha512.New()
	var b [1]byte
	b[0] = prefix
	_, _ = h.Write(b[:])
	_, _ = h.Write(data)
	var full [64]byte
	h.Sum(full[:0])
	copy(out[:], full[:32])
	subtleext.ClearBytes(full[:])
}

func hashConfirm(out *[32]byte, rEnc []byte, pkHash *[32]byte) {
	var buf [64]byte
	var h3 [32]byte
	hashPrefix(&h3, 3, rEnc)
	copy(buf[:32], h3[:])
	copy(buf[32:], pkHash[:])
	hashPrefix(out, 2, buf[:])
	subtleext.ClearBytes(buf[:])
	subtleext.Clear32(&h3)
}

func hashSession(out *[32]byte, okByte byte, y, ct []byte) {
	var h3 [32]byte
	hashPrefix(&h3, 3, y)
	h := sha512.New()
	var b [1]byte
	b[0] = okByte
	_, _ = h.Write(b[:])
	_, _ = h.Write(h3[:])
	_, _ = h.Write(ct)
	var full [64]byte
	h.Sum(full[:0])
	copy(out[:], full[:32])
	subtleext.Clear32(&h3)
	subtleext.ClearBytes(full[:])
}

func hide(pk *PublicKey, ctDst []byte, r *[maxP]int8) bool {
	if pk == nil {
		return false
	}
	p := pk.params
	lay, ok := lookupSNTRUPParamLayoutCore(p.id)
	rdB, ctB, smB := int(lay.RoundedBytes), int(lay.CTBytes), int(lay.SmallBytes)
	if !ok || rdB < 0 || ctB < rdB || ctB > len(ctDst) || smB < 0 || smB > maxSmallBytes {
		return false
	}
	var hr, c [maxP]int16
	rqMulSmall(p, &hr, &pk.poly, r)
	roundPoly(p, &c, &hr)
	roundedEncode(p, ctDst[:rdB], &c)

	var rEnc [maxSmallBytes]byte
	smallEncode(p, rEnc[:smB], r)
	var conf [32]byte
	hashConfirm(&conf, rEnc[:smB], &pk.pkHash)
	copy(ctDst[rdB:ctB], conf[:])

	subtleext.ClearI16(hr[:])
	subtleext.ClearI16(c[:])
	subtleext.ClearBytes(rEnc[:])
	return true
}

// PublicKey is an immutable Streamlined NTRU Prime encapsulation key.
type PublicKey struct {
	params Parameters
	poly   [maxP]int16
	raw    [maxPKBytes]byte
	pkHash [32]byte
	ok     bool
}

// ImportPublicKey parses and strictly validates a canonical sntrup public key.
func (params Parameters) ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	_, pkB, ok := validateSNTRUPPKLenCore(params.id, len(encoding))
	if !ok || pkB <= 0 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params}
	if !rqDecodeStrict(params, &pk.poly, encoding) {
		return nil, pqc.ErrInvalidKey
	}
	copy(pk.raw[:pkB], encoding)
	hashPrefix(&pk.pkHash, 4, encoding)
	pk.ok = true
	return pk, nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a fresh copy of the canonical public key encoding.
//
//go:noinline
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	pkB := pk.params.pkBytes
	if pkB <= 0 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	src := pk.raw[:pkB]
	out := make([]byte, pkB)
	copy(out, src)
	return out, nil
}

// Equal reports whether pk and x represent the same sntrup public key.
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

// Encapsulate generates a fresh shared secret and ciphertext.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		return nil, nil, err
	}
	return sharedKey, ciphertext, nil
}

// EncapsulateWithRNG encapsulates using only provider for randomness.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	var rawBuf [maxP * 4]byte
	raw := pk.params.encapRandomness(&rawBuf)
	defer subtleext.ClearBytes(raw)
	if err := entropy.Fill(provider, raw); err != nil {
		return nil, nil, err
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, pk.params.ctBytes)
	if !pk.encapsFromRandomBytes(sharedKey, ciphertext, raw) {
		subtleext.ClearBytes(sharedKey)
		subtleext.ClearBytes(ciphertext)
		return nil, nil, pqc.ErrInvalidKey
	}
	return sharedKey, ciphertext, nil
}

// EncapsulateTo writes directly into non-overlapping exact-length output buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	_, _, ok := validateSNTRUPEncapLensCore(pk.params.id, len(sharedKey), len(ciphertext))
	if !ok {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	var rawBuf [maxP * 4]byte
	raw := pk.params.encapRandomness(&rawBuf)
	_, _ = rand.Read(raw)
	okEnc := pk.encapsFromRandomBytes(sharedKey, ciphertext, raw)
	subtleext.ClearBytes(raw)
	if !okEnc {
		subtleext.ClearBytes(sharedKey)
		subtleext.ClearBytes(ciphertext)
		return pqc.ErrInvalidKey
	}
	return nil
}

// encapRandomness selects one word per coefficient for an initialized parameter set.
func (p Parameters) encapRandomness(raw *[maxP * 4]byte) []byte {
	switch p.p {
	case 761:
		return raw[:761*4]
	case 1013:
		return raw[:1013*4]
	default: // sntrup1277
		return raw[:]
	}
}

func (pk *PublicKey) encapsFromRandomBytes(sharedKey, ciphertext, raw []byte) bool {
	var list [maxP]uint32
	for i := range list {
		if len(raw) < 4 {
			break
		}
		list[i] = binary.LittleEndian.Uint32(raw)
		raw = raw[4:]
	}
	ok := pk.encapsulateFromList(sharedKey, ciphertext, &list)
	subtleext.ClearU32(list[:])
	return ok
}

func (pk *PublicKey) encapsulateFromList(sharedKey, ciphertext []byte, list *[maxP]uint32) bool {
	ctB, smB := pk.params.ctBytes, pk.params.smallBytes
	if ctB <= 0 || ctB > maxCTBytes || smB <= 0 || smB > maxSmallBytes || len(ciphertext) != ctB || len(sharedKey) != SharedKeySize {
		return false
	}
	out := (*[SharedKeySize]byte)(sharedKey)
	var rEnc [maxSmallBytes]byte
	rEncSlice := rEnc[:smB]
	var hideOK bool
	secretmem.Do(func() {
		var r [maxP]int8
		shortFromList(pk.params, &r, list)
		hideOK = hide(pk, ciphertext, &r)
		if hideOK {
			smallEncode(pk.params, rEncSlice, &r)
			hashSession(out, 1, rEncSlice, ciphertext)
		}
		subtleext.ClearI8(r[:])
		subtleext.ClearBytes(rEncSlice)
	})
	return hideOK
}

// PrivateKey is a Streamlined NTRU Prime decapsulation key.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	hasSeed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	f [maxP]int8
	// +checklocks:mu
	v [maxP]int8
	// +checklocks:mu
	rho [maxSmallBytes]byte
	// +checklocks:mu
	raw [maxSKBytes]byte
	pub *PublicKey
}

// GenerateKey generates a fresh random sntrup private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := params.ImportSeed(seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// GenerateKeyWithRNG generates a key using only provider for randomness.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return params.ImportSeed(seed[:])
}

func readU32List(xof *keccak.Sponge, n int, rawBlock *[maxP * 4]byte, out *[maxP]uint32) {
	if n <= 0 || n > maxP {
		return
	}
	xof.Read(rawBlock[:n*4])
	for i := range n {
		out[i] = binary.LittleEndian.Uint32(rawBlock[i*4 : i*4+4])
	}
}

type keyPolys struct {
	f [maxP]int8
	g [maxP]int8
	v [maxP]int8
}

func sampleInvertibleKeyPolys(params Parameters, xof *keccak.Sponge, kp *keyPolys) {
	n := params.p
	var u32Buf [maxP]uint32
	var rawBlock [maxP * 4]byte
	readU32List(xof, n, &rawBlock, &u32Buf)
	shortFromList(params, &kp.f, &u32Buf)
	for {
		readU32List(xof, n, &rawBlock, &u32Buf)
		smallFromList(params, &kp.g, &u32Buf)
		if r3Recip(params, &kp.v, &kp.g) {
			break
		}
	}
	subtleext.ClearBytes(rawBlock[:])
	subtleext.ClearU32(u32Buf[:])
}

func initKeygenXOF(params Parameters, seed []byte) keccak.Sponge {
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(sntrupKeygenDomain))
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(params.name)&0xFFFF))
	xof.Write(lp[:])
	xof.Write([]byte(params.name))
	xof.Write(seed)
	return xof
}

func buildSNTRUPPubAndRaw(params Parameters, kp *keyPolys, h *[maxP]int16, rho *[maxSmallBytes]byte) (*PublicKey, [maxSKBytes]byte, bool) {
	pkB, skB := params.pkBytes, params.skBytes
	if pkB <= 0 || pkB > maxPKBytes || skB <= 0 || skB > maxSKBytes {
		return nil, [maxSKBytes]byte{}, false
	}
	pub := &PublicKey{params: params, poly: *h, ok: true}
	rqEncode(params, pub.raw[:pkB], &pub.poly)
	hashPrefix(&pub.pkHash, 4, pub.raw[:pkB])
	var raw [maxSKBytes]byte
	if !packPrivateKeyIn(params, raw[:skB], skPackReq{f: &kp.f, v: &kp.v, rho: rho, pub: pub}) {
		subtleext.ClearBytes(raw[:])
		return nil, [maxSKBytes]byte{}, false
	}
	return pub, raw, true
}

// ImportSeed derives a deterministic sntrup private key from a 32-byte seed
// using SHAKE256("gosuda.pqc.sntrup.keygen.v1" || LP16(paramName) || seed).
func (params Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	smB := params.smallBytes
	if len(seed) != SeedSize || smB <= 0 || smB > maxSmallBytes {
		return nil, pqc.ErrInvalidKey
	}
	var kp keyPolys
	var fInv3, h [maxP]int16
	var rho [maxSmallBytes]byte
	var raw [maxSKBytes]byte
	var pub *PublicKey
	var okBuild bool
	defer func() {
		subtleext.ClearI8(kp.f[:])
		subtleext.ClearI8(kp.g[:])
		subtleext.ClearI8(kp.v[:])
		subtleext.ClearI16(fInv3[:])
		subtleext.ClearBytes(rho[:])
		subtleext.ClearBytes(raw[:])
	}()

	rhoSlice := rho[:smB]
	secretmem.Do(func() {
		xof := initKeygenXOF(params, seed)
		defer xof.Zeroize()
		sampleInvertibleKeyPolys(params, &xof, &kp)
		xof.Read(rhoSlice)
		if rqRecip3(params, &fInv3, &kp.f) {
			rqMulSmall(params, &h, &fInv3, &kp.g)
			pub, raw, okBuild = buildSNTRUPPubAndRaw(params, &kp, &h, &rho)
		}
	})
	if !okBuild || pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{params: params, hasSeed: true, seed: seedBuf, f: kp.f, v: kp.v, rho: rho, raw: raw, pub: pub}
	subtleext.Clear32(&seedBuf)
	return sk, nil
}

type skPackReq struct {
	f   *[maxP]int8
	v   *[maxP]int8
	rho *[maxSmallBytes]byte
	pub *PublicKey
}

func takeBytes(s []byte, n int) (head, tail []byte, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func splitSKLayout(buf []byte, smB, pkB int) (parts [5][]byte, ok bool) {
	var rem []byte
	var ok1, ok2, ok3, ok4, ok5 bool
	parts[0], rem, ok1 = takeBytes(buf, smB)
	parts[1], rem, ok2 = takeBytes(rem, smB)
	parts[2], rem, ok3 = takeBytes(rem, pkB)
	parts[3], rem, ok4 = takeBytes(rem, smB)
	parts[4], _, ok5 = takeBytes(rem, 32)
	return parts, ok1 && ok2 && ok3 && ok4 && ok5
}

func packPrivateKeyIn(p Parameters, dst []byte, req skPackReq) bool {
	if _, ok := computeSNTRUPSKLayoutCore(p.id, len(dst)); !ok {
		return false
	}
	smB, pkB := p.smallBytes, p.pkBytes
	parts, ok := splitSKLayout(dst, smB, pkB)
	if !ok || smB <= 0 || smB > maxSmallBytes || pkB <= 0 || pkB > maxPKBytes {
		return false
	}
	smallEncode(p, parts[0], req.f)
	smallEncode(p, parts[1], req.v)
	copy(parts[2], req.pub.raw[:pkB])
	copy(parts[3], req.rho[:smB])
	copy(parts[4], req.pub.pkHash[:])
	return true
}

func splitExpandedSK(p Parameters, encoding []byte) (parts [5][]byte, ok bool) {
	off, okOff := computeSNTRUPSKLayoutCore(p.id, len(encoding))
	smB, pkB := p.smallBytes, p.pkBytes
	if !okOff || len(encoding) != int(off.HashEnd) || smB <= 0 || pkB <= 0 || len(encoding) != p.skBytes {
		return parts, false
	}
	return splitSKLayout(encoding, smB, pkB)
}

// ImportExpandedKey parses a libntruprime-encoded expanded sntrup private key.
func (params Parameters) ImportExpandedKey(encoding []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	parts, ok := splitExpandedSK(params, encoding)
	if !ok || params.smallBytes > maxSmallBytes || params.skBytes > maxSKBytes {
		return nil, pqc.ErrInvalidKey
	}
	var f, v [maxP]int8
	defer func() { subtleext.ClearI8(f[:]); subtleext.ClearI8(v[:]) }()
	var decoded bool
	secretmem.Do(func() {
		decoded = smallDecode(params, &f, parts[0]) && smallDecode(params, &v, parts[1])
	})
	if !decoded {
		return nil, pqc.ErrInvalidKey
	}
	pub, err := params.ImportPublicKey(parts[2])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	var storedHash [32]byte
	copy(storedHash[:], parts[4])
	if subtleext.Equal32(&storedHash, &pub.pkHash) != 1 {
		return nil, pqc.ErrInvalidKey
	}
	sk := &PrivateKey{params: params, f: f, v: v, pub: pub}
	copy(sk.rho[:], parts[3])
	copy(sk.raw[:], encoding)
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

// ExportSeed returns a fresh copy of the 32-byte key generation seed, or pqc.ErrNoSeed if loaded from expanded bytes.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.seedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// seedTo writes the 32-byte key generation seed into dst without allocating.
func (sk *PrivateKey) seedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		return pqc.ErrNoSeed
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// ExportExpanded returns a fresh copy of the expanded libntruprime private key.
func (sk *PrivateKey) ExportExpanded() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	skB := sk.params.skBytes
	if sk.pub == nil || skB <= 0 || skB > maxSKBytes {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, skB)
	copy(out, sk.raw[:skB])
	return out, nil
}

// Decapsulate recovers a shared secret from ciphertext.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		subtleext.ClearBytes(ss)
		return nil, err
	}
	return ss, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) validateDecapInputs(sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	ssOK, ctOK, _ := validateSNTRUPDecapLensCore(sk.params.id, len(sharedKey), len(ciphertext))
	if !ctOK {
		return pqc.ErrInvalidCiphertext
	}
	if !ssOK {
		return pqc.ErrShortBuffer
	}
	return nil
}

// DecapsulateTo writes the decapsulated shared secret into sharedKey in constant time.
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
		return pqc.ErrInvalidKey
	}
	// Commit the shared key only after the core has read all ciphertext, even in place.
	snap := decapKeySnapshot{f: sk.f, v: sk.v, rho: sk.rho}

	var ssBuf [SharedKeySize]byte
	var okDecap bool
	secretmem.Do(func() {
		okDecap = sk.decapsCore(&ssBuf, ciphertext, &snap)
	})
	subtleext.ClearI8(snap.f[:])
	subtleext.ClearI8(snap.v[:])
	subtleext.ClearBytes(snap.rho[:])
	if !okDecap {
		subtleext.Clear32(&ssBuf)
		subtleext.ClearBytes(sharedKey)
		return pqc.ErrInvalidKey
	}
	copy(sharedKey, ssBuf[:])
	subtleext.Clear32(&ssBuf)
	return nil
}

type decapKeySnapshot struct {
	f   [maxP]int8
	v   [maxP]int8
	rho [maxSmallBytes]byte
}

func recoverShortR(p Parameters, r *[maxP]int8, c *[maxP]int16, snap *decapKeySnapshot) bool {
	n, w, ok := validateSNTRUPShortPolyBoundsCore(p.id)
	if !ok || n <= 0 || n > maxP || w < 0 || w > n {
		return false
	}
	var cf [maxP]int16
	rqMulSmall(p, &cf, c, &snap.f)
	var e3 [maxP]int8
	for i := range n {
		e3[i] = f3ToI8(kernels.F3Freeze(fqFreeze(p, 3*int32(cf[i]))))
	}
	r3Mul(p, r, &e3, &snap.v)
	okMask := subtleext.ToI8(subtleext.SelectMaskU8(weightMask(p, r)))
	for i := range w {
		r[i] = (r[i] & okMask) | (1 & ^okMask)
	}
	for i := w; i < n; i++ {
		r[i] &= okMask
	}
	subtleext.ClearI16(cf[:])
	subtleext.ClearI8(e3[:])
	return true
}

func (sk *PrivateKey) decapsCore(out *[SharedKeySize]byte, ct []byte, snap *decapKeySnapshot) bool {
	p := sk.params
	rdB, ctB, smB := p.roundedBytes, p.ctBytes, p.smallBytes
	if rdB <= 0 || ctB < rdB || ctB > maxCTBytes || len(ct) < ctB || smB <= 0 || smB > maxSmallBytes {
		return false
	}
	var c [maxP]int16
	roundedDecode(p, &c, ct[:rdB])
	var r [maxP]int8
	if !recoverShortR(p, &r, &c, snap) {
		subtleext.ClearI16(c[:])
		subtleext.ClearI8(r[:])
		return false
	}

	var ctCheck [maxCTBytes]byte
	if !hide(sk.pub, ctCheck[:ctB], &r) {
		subtleext.ClearI16(c[:])
		subtleext.ClearI8(r[:])
		subtleext.ClearBytes(ctCheck[:])
		return false
	}
	ctOK := subtleext.EqualBytes(ctCheck[:ctB], ct)

	var rEnc, chosen [maxSmallBytes]byte
	smallEncode(p, rEnc[:smB], &r)
	copy(chosen[:smB], snap.rho[:smB])
	subtleext.CopySlice(ctOK, chosen[:smB], rEnc[:smB])
	hashSession(out, ctOK, chosen[:smB], ct)

	subtleext.ClearI16(c[:])
	subtleext.ClearI8(r[:])
	subtleext.ClearBytes(ctCheck[:])
	subtleext.ClearBytes(rEnc[:])
	subtleext.ClearBytes(chosen[:])
	return true
}

// Destroy wipes all private key material and marks sk unusable. Repeated calls are idempotent.
//
//go:noinline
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
	subtleext.ClearI8(sk.f[:])
	subtleext.ClearI8(sk.v[:])
	subtleext.ClearBytes(sk.rho[:])
	subtleext.ClearBytes(sk.raw[:])
	sk.destroyed = true
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.pub != nil
}

func sameSnapshotMeta(nA, nB int, idA, idB uint8) bool {
	return idA == idB && nA == nB && nA > 0 && nA <= maxSKBytes
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	var a, b [maxSKBytes]byte
	nA, idA, okA := sk.copyRawSnapshot(&a)
	nB, idB, okB := other.copyRawSnapshot(&b)
	eq := okA && okB && sameSnapshotMeta(nA, nB, idA, idB) && subtleext.EqualBytes(a[:nA], b[:nB]) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

func (sk *PrivateKey) copyRawSnapshot(dst *[maxSKBytes]byte) (n int, id uint8, ok bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	skB := sk.params.skBytes
	if sk.destroyed || sk.pub == nil || skB <= 0 || skB > maxSKBytes {
		return 0, 0, false
	}
	copy(dst[:skB], sk.raw[:skB])
	return skB, sk.params.id, true
}
