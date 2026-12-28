package cascade

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha3"
	"encoding/binary"
	"math"

	"gosuda.org/pqc"
	"gosuda.org/pqc/aead/aegis256"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/ctxaead"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

const aesGCMHSTagSize = ctxaead.WireTagSize

func destroyKEMSlice(dks []pqc.KEMDecapsulator) {
	for i := range dks {
		if dks[i] != nil {
			dks[i].Destroy()
			dks[i] = nil
		}
	}
}

func clearByteSlices(ss [][]byte) {
	for i := range ss {
		subtleext.ClearBytes(ss[i])
		ss[i] = nil
	}
}

func makeCPaceSID(startHeader [2]byte, context []byte) []byte {
	sid := make([]byte, 0, 2+8+len(context))
	sid = append(sid, startHeader[:]...)
	return appendLP64(sid, context)
}

func writeLVSHAKE(xof *sha3.SHAKE, data []byte) {
	var lenBuf [10]byte
	n := uint64(len(data))
	var k int
	for k < len(lenBuf) {
		b := byte(n & 0x7F)
		n >>= 7
		if n != 0 {
			b |= 0x80
		}
		lenBuf[k] = b
		k++
		if n == 0 {
			break
		}
	}
	_, _ = xof.Write(lenBuf[:k])
	if len(data) > 0 {
		_, _ = xof.Write(data)
	}
}

func computeCPaceISK(sid []byte, zBytes, yI, yR *[decaf448.ElementSize]byte) [64]byte {
	var out [64]byte
	ad := []byte(domainPQSCPaceAD)
	secretmem.Do(func() {
		xof := sha3.NewSHAKE256()
		writeLVSHAKE(xof, []byte(cpaceISKDomain))
		writeLVSHAKE(xof, sid)
		writeLVSHAKE(xof, zBytes[:])
		writeLVSHAKE(xof, yI[:])
		writeLVSHAKE(xof, ad)
		writeLVSHAKE(xof, yR[:])
		writeLVSHAKE(xof, ad)
		_, _ = xof.Read(out[:])
		xof.Reset()
	})
	return out
}

type hsAEADInput struct {
	suite Suite
	key   *[32]byte
	iv    []byte
	aad   []byte
}

func hsSeal(in hsAEADInput, pt []byte) ([]byte, error) {
	if !in.suite.isAESGCM() {
		if len(in.iv) != aegisIVSize {
			return nil, pqc.ErrInvalidInput
		}
		var nonce [aegisIVSize]byte
		copy(nonce[:], in.iv)
		c := aegis256.NewCipher(in.key)
		out, err := c.SealCMT(nil, &nonce, pt, in.aad)
		c.Clear()
		subtleext.Clear32(&nonce)
		return out, err
	}
	if len(in.iv) != aesGCMIVSize {
		return nil, pqc.ErrInvalidInput
	}
	blk, err := aes.NewCipher(in.key[:])
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, err
	}
	wrapped, err := ctxaead.New(gcm, in.key[:], domainPQSCTXHandshake, pqc.Security{}, nil)
	if err != nil {
		return nil, err
	}
	defer wrapped.Destroy()
	return wrapped.Seal(nil, in.iv, pt, in.aad), nil
}

func hsOpen(in hsAEADInput, ct []byte) ([]byte, error) {
	if !in.suite.isAESGCM() {
		if len(in.iv) != aegisIVSize {
			return nil, pqc.ErrOpenFailed
		}
		var nonce [aegisIVSize]byte
		copy(nonce[:], in.iv)
		c := aegis256.NewCipher(in.key)
		out, err := c.OpenCMT(nil, &nonce, ct, in.aad)
		c.Clear()
		subtleext.Clear32(&nonce)
		return out, err
	}
	if len(in.iv) != aesGCMIVSize {
		return nil, pqc.ErrOpenFailed
	}
	blk, err := aes.NewCipher(in.key[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	wrapped, err := ctxaead.New(gcm, in.key[:], domainPQSCTXHandshake, pqc.Security{}, nil)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer wrapped.Destroy()
	return wrapped.Open(nil, in.iv, ct, in.aad)
}

func checkAppendAlias(dst []byte, needed int, in1, in2 []byte) error {
	if needed < 0 || len(dst) > math.MaxInt-needed {
		return pqc.ErrMessageTooLarge
	}
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.AnyOverlap(outRegion, in1) || slicealias.AnyOverlap(outRegion, in2) {
			return pqc.ErrInvalidInput
		}
	}
	return nil
}

func growAppendBuf(dst []byte, needed int) []byte {
	origLen := len(dst)
	if cap(dst)-origLen >= needed {
		return dst
	}
	grown := make([]byte, origLen, origLen+needed)
	copy(grown, dst)
	return grown
}

type segCipher struct {
	isAES  bool
	aegis  aegis256.Cipher
	gcm    cipher.AEAD
	baseIV [32]byte
	ivLen  int
	active bool
}

func (sc *segCipher) init(s Suite, key, baseIV *[32]byte) error {
	sc.clear()
	sc.isAES = s.isAESGCM()
	sc.ivLen = s.ivLen()
	sc.baseIV = *baseIV
	if sc.isAES {
		blk, err := aes.NewCipher(key[:])
		if err != nil {
			subtleext.Clear32(&sc.baseIV)
			return err
		}
		gcm, err := cipher.NewGCM(blk)
		if err != nil {
			subtleext.Clear32(&sc.baseIV)
			return err
		}
		sc.gcm = gcm
	} else {
		sc.aegis = aegis256.NewCipher(key)
	}
	sc.active = true
	return nil
}

//go:noinline
func (sc *segCipher) clear() {
	if sc == nil {
		return
	}
	sc.aegis.Clear()
	sc.gcm = nil
	subtleext.Clear32(&sc.baseIV)
	sc.active = false
}

func (sc *segCipher) packetNonce(localSeq uint64) [32]byte {
	nonce := sc.baseIV
	var seqBuf [8]byte
	binary.BigEndian.PutUint64(seqBuf[:], localSeq)
	off := sc.ivLen - 8
	for i := range 8 {
		nonce[off+i] ^= seqBuf[i]
	}
	return nonce
}

func (sc *segCipher) seal(dst, pt, aad []byte, localSeq uint64) ([]byte, error) {
	if !sc.active {
		return nil, pqc.ErrKeyDestroyed
	}
	nonce := sc.packetNonce(localSeq)
	defer subtleext.Clear32(&nonce)
	if sc.isAES {
		if sc.gcm == nil {
			return nil, pqc.ErrKeyDestroyed
		}
		needed := len(pt) + aesGCMTagSize
		if err := checkAppendAlias(dst, needed, pt, aad); err != nil {
			return nil, err
		}
		return sc.gcm.Seal(dst, nonce[:aesGCMIVSize], pt, aad), nil
	}
	return sc.aegis.SealCMT(dst, &nonce, pt, aad)
}

func (sc *segCipher) open(dst, ct, aad []byte, localSeq uint64) ([]byte, error) {
	if !sc.active {
		return nil, pqc.ErrKeyDestroyed
	}
	nonce := sc.packetNonce(localSeq)
	defer subtleext.Clear32(&nonce)
	if sc.isAES {
		if sc.gcm == nil || len(ct) < aesGCMTagSize {
			return nil, pqc.ErrOpenFailed
		}
		ptLen := len(ct) - aesGCMTagSize
		if err := checkAppendAlias(dst, ptLen, ct, aad); err != nil {
			return nil, err
		}
		out, err := sc.gcm.Open(dst, nonce[:aesGCMIVSize], ct, aad)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return out, nil
	}
	return sc.aegis.OpenCMT(dst, &nonce, ct, aad)
}
