package session

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"

	"gosuda.org/pqc"
)

const (
	symKeySize   = 32
	aeadNonceLen = 12
	gcmTagLen    = 16
	ctxTagLen    = 32
	totalTagLen  = gcmTagLen + ctxTagLen
)

func computeCTXTag(key *[symKeySize]byte, nonce *[aeadNonceLen]byte, aad, origTag []byte) [ctxTagLen]byte {
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(aad)))
	h := sha3.New256()
	_, _ = h.Write([]byte(domCTXTag))
	_, _ = h.Write(key[:])
	_, _ = h.Write(nonce[:])
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(aad)
	_, _ = h.Write(origTag)
	var out [ctxTagLen]byte
	h.Sum(out[:0])
	return out
}

func sealCMT4(key *[symKeySize]byte, nonce *[aeadNonceLen]byte, aad, plaintext []byte) ([]byte, error) {
	const maxGCMPlaintext uint64 = (1 << 36) - 32
	if uint64(len(plaintext)) > maxGCMPlaintext {
		return nil, pqc.ErrMessageTooLarge
	}
	blk, err := aes.NewCipher(key[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, 0, len(plaintext)+totalTagLen)
	out = gcm.Seal(out, nonce[:], plaintext, aad)
	origTag := out[len(out)-gcmTagLen:]
	ctxTag := computeCTXTag(key, nonce, aad, origTag)
	out = append(out, ctxTag[:]...)
	clearBytes(ctxTag[:])
	return out, nil
}

func openCMT4(key *[symKeySize]byte, nonce *[aeadNonceLen]byte, aad, ciphertext []byte) ([]byte, error) {
	if len(ciphertext) < totalTagLen {
		return nil, pqc.ErrOpenFailed
	}
	ctAndOrig := ciphertext[:len(ciphertext)-ctxTagLen]
	origTag := ctAndOrig[len(ctAndOrig)-gcmTagLen:]
	wantCTX := ciphertext[len(ciphertext)-ctxTagLen:]

	// Verify CTX commitment tag in constant time before calling AES-GCM Open.
	gotCTX := computeCTXTag(key, nonce, aad, origTag)
	match := subtle.ConstantTimeCompare(gotCTX[:], wantCTX)
	clearBytes(gotCTX[:])
	if match != 1 {
		return nil, pqc.ErrOpenFailed
	}
	blk, err := aes.NewCipher(key[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	pt, err := gcm.Open(nil, nonce[:], ctAndOrig, aad)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return pt, nil
}

type symmetricState struct {
	ck     [symKeySize]byte
	h      [symKeySize]byte
	k      [symKeySize]byte
	hasKey bool
	n      uint64
}

func initSymmetricState(pattern Pattern, s Suite, prologue []byte) (symmetricState, error) {
	pName, ok := pattern.name()
	if !ok || !s.valid() {
		return symmetricState{}, pqc.ErrUnsupportedSuite
	}
	protoName := domProtoPrefix + pName + "." + s.name
	var st symmetricState
	st.h = sha3.Sum256([]byte(protoName))
	st.ck = st.h
	st.mixHash(prologue)
	return st, nil
}

func (st *symmetricState) mixHash(data []byte) {
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(data)))
	h := sha3.New256()
	_, _ = h.Write([]byte(domHash))
	_, _ = h.Write(st.h[:])
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(data)
	h.Sum(st.h[:0])
}

func (st *symmetricState) mixKey(ikm []byte) {
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(ikm)))
	var derived [64]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domMixKey))
	_, _ = xof.Write(st.ck[:])
	_, _ = xof.Write(lenBuf[:])
	_, _ = xof.Write(ikm)
	_, _ = xof.Read(derived[:])
	copy(st.ck[:], derived[:32])
	copy(st.k[:], derived[32:64])
	clearBytes(derived[:])
	st.hasKey = true
	st.n = 0
}

func handshakeNonce(n uint64) [aeadNonceLen]byte {
	var nonce [aeadNonceLen]byte
	binary.BigEndian.PutUint64(nonce[4:12], n)
	return nonce
}

func (st *symmetricState) encryptAndHash(plaintext []byte) ([]byte, error) {
	if !st.hasKey {
		cp := append([]byte(nil), plaintext...)
		st.mixHash(cp)
		return cp, nil
	}
	nonce := handshakeNonce(st.n)
	ct, err := sealCMT4(&st.k, &nonce, st.h[:], plaintext)
	if err != nil {
		return nil, err
	}
	st.n++
	st.mixHash(ct)
	return ct, nil
}

func (st *symmetricState) decryptAndHash(ciphertext []byte) ([]byte, error) {
	if !st.hasKey {
		cp := append([]byte(nil), ciphertext...)
		st.mixHash(cp)
		return cp, nil
	}
	nonce := handshakeNonce(st.n)
	pt, err := openCMT4(&st.k, &nonce, st.h[:], ciphertext)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.n++
	st.mixHash(ciphertext)
	return pt, nil
}

func (st *symmetricState) split() (kI2R, kR2I, rCK [symKeySize]byte) {
	var out [96]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domSplit))
	_, _ = xof.Write(st.ck[:])
	_, _ = xof.Write(st.h[:])
	_, _ = xof.Read(out[:])
	copy(kI2R[:], out[0:32])
	copy(kR2I[:], out[32:64])
	copy(rCK[:], out[64:96])
	clearBytes(out[:])
	return kI2R, kR2I, rCK
}

func (st *symmetricState) zeroize() {
	clearBytes(st.ck[:])
	clearBytes(st.h[:])
	clearBytes(st.k[:])
	st.hasKey = false
	st.n = 0
}
