package cascade

import (
	"crypto/ecdh"
	"crypto/hkdf"
	"crypto/rand"
	"crypto/sha512"
	"encoding/binary"
	"hash"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/x448"
)

func initCascadeState(suiteID uint16, pkHash [32]byte, epk0 []byte, params HeaderParams) State {
	if len(params.PSK) > 0 {
		return InitPSK(suiteID, params.Header9, pkHash, epk0, params.UserAAD, params.PSK, params.PSKID)
	}
	return Init(suiteID, params.Header9, pkHash, epk0, params.UserAAD, params.ChunkSize, params.SenderVK)
}

type sealStage0Ctx struct {
	st       *State
	h0       [32]byte
	k0       *[32]byte
	n0       []byte
	nonceLen int
}

func sealStages(pub *PublicKey, s0 sealStage0Ctx) (env0 []byte, finalKey [32]byte, finalNonce []byte, err error) {
	prof := pub.Profile
	ss1, ct1, err := prof.Stages[0].Encapsulate(pub.StagePKs[0])
	if err != nil {
		return nil, [32]byte{}, nil, err
	}
	defer subtleext.ClearBytes(ss1)

	k1, n1 := s0.st.AdvanceStage(ct1, ss1, s0.nonceLen)
	if len(prof.Stages) == 1 {
		env0, err = boxaead.SealSingle(boxaead.Op{
			AEADID: prof.AEAD, Key: s0.k0, Nonce: s0.n0, AAD: s0.h0[:],
		}, nil, ct1)
		if err != nil {
			subtleext.Clear32(&k1)
			subtleext.ClearBytes(n1)
			return nil, [32]byte{}, nil, err
		}
		return env0, k1, n1, nil
	}
	defer subtleext.Clear32(&k1)
	defer subtleext.ClearBytes(n1)
	return sealStage2(pub, s0, stage1Material{ct1: ct1, k1: &k1, n1: n1})
}

type stage1Material struct {
	ct1 []byte
	k1  *[32]byte
	n1  []byte
}

func sealStage2(pub *PublicKey, s0 sealStage0Ctx, s1 stage1Material) (env0 []byte, finalKey [32]byte, finalNonce []byte, err error) {
	prof := pub.Profile
	h1 := s0.st.TranscriptHash()
	ss2, ct2, err := prof.Stages[1].Encapsulate(pub.StagePKs[1])
	if err != nil {
		return nil, [32]byte{}, nil, err
	}
	defer subtleext.ClearBytes(ss2)

	k2, n2 := s0.st.AdvanceStage(ct2, ss2, s0.nonceLen)
	env1, err := boxaead.SealSingle(boxaead.Op{
		AEADID: prof.AEAD, Key: s1.k1, Nonce: s1.n1, AAD: h1[:],
	}, nil, ct2)
	if err != nil {
		subtleext.Clear32(&k2)
		subtleext.ClearBytes(n2)
		return nil, [32]byte{}, nil, err
	}
	inner0 := make([]byte, 0, len(s1.ct1)+len(env1))
	inner0 = append(inner0, s1.ct1...)
	inner0 = append(inner0, env1...)
	env0, err = boxaead.SealSingle(boxaead.Op{
		AEADID: prof.AEAD, Key: s0.k0, Nonce: s0.n0, AAD: s0.h0[:],
	}, nil, inner0)
	subtleext.ClearBytes(inner0)
	subtleext.ClearBytes(env1)
	if err != nil {
		subtleext.Clear32(&k2)
		subtleext.ClearBytes(n2)
		return nil, [32]byte{}, nil, err
	}
	return env0, k2, n2, nil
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

	st := initCascadeState(uint16(prof.Spec.ID), pub.PKHash, epk0, params)
	h0 := st.TranscriptHash()
	k0, n0 := st.AdvanceStage(nil, ss0, nonceLen)
	defer subtleext.Clear32(&k0)
	defer subtleext.ClearBytes(n0)

	env0, finalKey, finalNonce, err := sealStages(pub, sealStage0Ctx{
		st: &st, h0: h0, k0: &k0, n0: n0, nonceLen: nonceLen,
	})
	if err != nil {
		st.Destroy()
		return SealResult{}, err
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
		Enc: enc, State: st, DEMKey: finalKey, DEMNonce: finalNonce, TranscriptHash: st.TranscriptHash(),
	}, nil
}

func openTwoStage(sk *PrivateKey, st *State, inner0 []byte, nonceLen int) ([32]byte, []byte, error) {
	if len(inner0) != sk.Profile.Stages[0].CiphertextSize {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	ss1, err := sk.Profile.Stages[0].Decapsulate(sk.stageSKs[0], inner0)
	if err != nil {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(ss1)
	k, n := st.AdvanceStage(inner0, ss1, nonceLen)
	return k, n, nil
}

func openThreeStage(sk *PrivateKey, st *State, inner0 []byte, nonceLen int) ([32]byte, []byte, error) {
	prof := sk.Profile
	ct1Len := prof.Stages[0].CiphertextSize
	ct2Len := prof.Stages[1].CiphertextSize
	if len(inner0) != ct1Len+ct2Len+prof.Spec.TagSize {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	ct1 := inner0[:ct1Len]
	env1 := inner0[ct1Len:]

	ss1, err := prof.Stages[0].Decapsulate(sk.stageSKs[0], ct1)
	if err != nil {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(ss1)

	k1, n1 := st.AdvanceStage(ct1, ss1, nonceLen)
	defer subtleext.Clear32(&k1)
	defer subtleext.ClearBytes(n1)
	h1 := st.TranscriptHash()

	ct2, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: prof.AEAD, Key: &k1, Nonce: n1, AAD: h1[:],
	}, nil, env1)
	if err != nil {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(ct2)
	if len(ct2) != ct2Len {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}

	ss2, err := prof.Stages[1].Decapsulate(sk.stageSKs[1], ct2)
	if err != nil {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(ss2)
	k, n := st.AdvanceStage(ct2, ss2, nonceLen)
	return k, n, nil
}

func validateOpenHeader(sk *PrivateKey, enc []byte) (int, error) {
	if sk == nil || sk.destroyed {
		return 0, pqc.ErrKeyDestroyed
	}
	if len(enc) != sk.Profile.Spec.EncOrSaltSize {
		return 0, pqc.ErrOpenFailed
	}
	nonceLen, err := boxaead.NonceSize(sk.Profile.AEAD)
	if err != nil {
		return 0, pqc.ErrOpenFailed
	}
	return nonceLen, nil
}

// OpenHeader decrypts and validates a 2-stage or 3-stage CascadedEnc header envelope.
// Every stage failure wipes intermediates and returns uniform pqc.ErrOpenFailed.
func OpenHeader(sk *PrivateKey, enc []byte, params HeaderParams) (OpenResult, error) {
	nonceLen, err := validateOpenHeader(sk, enc)
	if err != nil {
		return OpenResult{}, err
	}
	prof := sk.Profile
	pk0Len := prof.Classical.PublicKeySize()
	epk0, env0 := enc[:pk0Len], enc[pk0Len:]
	ss0, err := stage0Decap(sk, epk0)
	if err != nil {
		return OpenResult{}, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(ss0)

	st := initCascadeState(uint16(prof.Spec.ID), sk.pub.PKHash, epk0, params)
	h0 := st.TranscriptHash()
	k0, n0 := st.AdvanceStage(nil, ss0, nonceLen)
	defer subtleext.Clear32(&k0)
	defer subtleext.ClearBytes(n0)

	inner0, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: prof.AEAD, Key: &k0, Nonce: n0, AAD: h0[:],
	}, nil, env0)
	if err != nil {
		st.Destroy()
		return OpenResult{}, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(inner0)

	var finalKey [32]byte
	var finalNonce []byte
	if len(prof.Stages) == 1 {
		finalKey, finalNonce, err = openTwoStage(sk, &st, inner0, nonceLen)
	} else {
		finalKey, finalNonce, err = openThreeStage(sk, &st, inner0, nonceLen)
	}
	if err != nil {
		st.Destroy()
		return OpenResult{}, pqc.ErrOpenFailed
	}
	if len(params.PSK) > 0 {
		subtleext.Clear32(&finalKey)
		subtleext.ClearBytes(finalNonce)
		finalKey, finalNonce = st.MixPSKFinal(params.PSK, params.PSKID, nonceLen)
	}
	return OpenResult{
		State: st, DEMKey: finalKey, DEMNonce: finalNonce, TranscriptHash: st.TranscriptHash(),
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

type ecdhDeriveSpec struct {
	curve   ecdh.Curve
	hFunc   func() hash.Hash
	kemID   uint16
	nsk     uint16
	bitmask byte
}

func lookupECDHSpec(c pqc.ClassicalKEMID) (ecdhDeriveSpec, error) {
	switch c {
	case pqc.ClassicalKEMP384:
		return ecdhDeriveSpec{curve: ecdh.P384(), hFunc: sha512.New384, kemID: 0x0011, nsk: 48, bitmask: 0xFF}, nil
	case pqc.ClassicalKEMP521:
		return ecdhDeriveSpec{curve: ecdh.P521(), hFunc: sha512.New, kemID: 0x0012, nsk: 66, bitmask: 0x01}, nil
	default:
		return ecdhDeriveSpec{}, pqc.ErrUnsupportedSuite
	}
}

// deriveECDHKeyPair implements RFC 9180 Section 7.1.3 DeriveKeyPair for P-384 and P-521.
func deriveECDHKeyPair(c pqc.ClassicalKEMID, ikm []byte) (*ecdh.PrivateKey, error) {
	ds, err := lookupECDHSpec(c)
	if err != nil {
		return nil, err
	}
	var suiteID [5]byte
	suiteID[0], suiteID[1], suiteID[2] = 'K', 'E', 'M'
	binary.BigEndian.PutUint16(suiteID[3:5], ds.kemID)

	const versionLabel = "HPKE-v1"
	const prkLabel = "dkp_prk"
	labeledIKM := make([]byte, 0, len(versionLabel)+len(suiteID)+len(prkLabel)+len(ikm))
	labeledIKM = append(labeledIKM, versionLabel...)
	labeledIKM = append(labeledIKM, suiteID[:]...)
	labeledIKM = append(labeledIKM, prkLabel...)
	labeledIKM = append(labeledIKM, ikm...)

	dkpPRK, err := hkdf.Extract(ds.hFunc, labeledIKM, nil)
	subtleext.ClearBytes(labeledIKM)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(dkpPRK)

	const candLabel = "candidate"
	var infoBuf [2 + len(versionLabel) + 5 + len(candLabel) + 1]byte
	binary.BigEndian.PutUint16(infoBuf[0:2], ds.nsk)
	off := 2
	off += copy(infoBuf[off:], versionLabel)
	off += copy(infoBuf[off:], suiteID[:])
	off += copy(infoBuf[off:], candLabel)

	for counter := range 256 {
		infoBuf[off] = byte(counter)
		cand, err := hkdf.Expand(ds.hFunc, dkpPRK, string(infoBuf[:]), int(ds.nsk))
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		cand[0] &= ds.bitmask
		sk, err := ds.curve.NewPrivateKey(cand)
		subtleext.ClearBytes(cand)
		if err == nil {
			return sk, nil
		}
	}
	return nil, pqc.ErrInvalidKey
}
