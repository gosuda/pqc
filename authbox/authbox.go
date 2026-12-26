// Package authbox implements Inside-Bound post-quantum signcryption (single-shot)
// and chained-chunk authenticated streaming (authstream) over serial cascaded hybrid
// KEM envelopes with KCI, UKS, and Surreptitious Forwarding defenses.
package authbox

import (
	"crypto/fips140"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"math"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// DefaultMaxMessageSize is the maximum plaintext size (64 MiB) for single-shot authbox operations.
const DefaultMaxMessageSize = 64 << 20

type hash512Writer struct {
	fips bool
	std  *sha3.SHA3
	cr   keccak.Sponge
}

func newSHA3512() hash512Writer {
	if fips140.Enabled() {
		return hash512Writer{fips: true, std: sha3.New512()}
	}
	return hash512Writer{cr: keccak.NewSHA3512()}
}

func (w *hash512Writer) write(p []byte) {
	if len(p) == 0 {
		return
	}
	if w.fips {
		_, _ = w.std.Write(p)
		return
	}
	w.cr.Write(p)
}

func (w *hash512Writer) writeLP(p []byte) {
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(p)))
	w.write(lp[:])
	w.write(p)
}

func (w *hash512Writer) sum(dst *[64]byte) {
	if w.fips {
		w.std.Sum(dst[:0])
		return
	}
	w.cr.Read(dst[:])
	w.cr.Zeroize()
}

func sumSHA3512(data []byte) [64]byte {
	var out [64]byte
	h := newSHA3512()
	h.write(data)
	h.sum(&out)
	return out
}

func computeSingleBind(hFinal, pkHash [32]byte, senderVK, plaintext []byte) [64]byte {
	ptHash := sumSHA3512(plaintext)
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(plaintext)))
	h := newSHA3512()
	h.write([]byte(cascade.DomainAuthBoxSig))
	h.write(hFinal[:])
	h.write(pkHash[:])
	h.writeLP(senderVK)
	h.write(lenBuf[:])
	h.write(ptHash[:])
	var out [64]byte
	h.sum(&out)
	subtleext.ClearBytes(ptHash[:])
	return out
}

// Seal performs Inside-Bound Signcryption from senderSK to recipPK over the serial cascaded KEM envelope.
func Seal(senderSK *SigningKey, recipPK *RecipientPublicKey, plaintext, aad []byte) ([]byte, error) {
	if err := validateSingleSealInputs(senderSK, recipPK, len(plaintext)); err != nil {
		return nil, err
	}
	spec := recipPK.suite.prof.Spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthBox,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header9:  fh[:],
		UserAAD:  aad,
		SenderVK: senderSK.vk.rawBytes,
	})
	if err != nil {
		return nil, err
	}
	defer sr.Destroy()

	bind := computeSingleBind(sr.TranscriptHash, recipPK.raw.PKHash, senderSK.vk.rawBytes, plaintext)
	sig, err := senderSK.signWithContext(cascade.DomainAuthBoxCtx, bind[:])
	subtleext.ClearBytes(bind[:])
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(sig)
	if len(sig) != spec.SigSize {
		return nil, pqc.ErrInvalidSignature
	}

	inner := make([]byte, len(sig)+len(plaintext))
	copy(inner[:len(sig)], sig)
	copy(inner[len(sig):], plaintext)
	defer subtleext.ClearBytes(inner)

	out := make([]byte, wire.FixedHeaderSize+len(sr.Enc), wire.FixedHeaderSize+len(sr.Enc)+len(inner)+spec.TagSize)
	copy(out[:wire.FixedHeaderSize], fh[:])
	copy(out[wire.FixedHeaderSize:], sr.Enc)
	return boxaead.SealSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &sr.DEMKey,
		Nonce:  sr.DEMNonce,
		AAD:    sr.TranscriptHash[:],
	}, out, inner)
}

func validateSingleSealInputs(senderSK *SigningKey, recipPK *RecipientPublicKey, ptLen int) error {
	if err := senderSK.checkAlive(); err != nil {
		return err
	}
	if recipPK == nil || !recipPK.suite.valid() || recipPK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if senderSK.suite.prof.Spec.ID != recipPK.suite.prof.Spec.ID {
		return pqc.ErrSuiteMismatch
	}
	if ptLen > DefaultMaxMessageSize {
		return pqc.ErrMessageTooLarge
	}
	return nil
}

func toUint32Len(n int) (uint32, error) {
	if n < 0 || uint64(n) > math.MaxUint32 {
		return 0, pqc.ErrInvalidInput
	}
	return uint32(n), nil
}

// Open verifies and decrypts a single-shot authbox ciphertext using AEAD-first verification.
// On any AEAD or signature failure, Open returns uniform ErrOpenFailed and wipes plaintext buffers.
func Open(senderVK *VerifyKey, recipSK *RecipientPrivateKey, ciphertext, aad []byte) ([]byte, error) {
	headerLen, err := validateSingleOpenInputs(senderVK, recipSK, ciphertext)
	if err != nil {
		return nil, err
	}
	spec := recipSK.suite.prof.Spec
	header := ciphertext[:headerLen]
	body := ciphertext[headerLen:]

	recipSK.mu.RLock()
	if recipSK.destroyed {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if recipSK.raw == nil {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, hErr := cascade.OpenHeader(recipSK.raw, header[wire.FixedHeaderSize:], cascade.HeaderParams{
		Header9:  header[:wire.FixedHeaderSize],
		UserAAD:  aad,
		SenderVK: senderVK.rawBytes,
	})
	recipSK.mu.RUnlock()
	if errors.Is(hErr, pqc.ErrKeyDestroyed) {
		return nil, pqc.ErrKeyDestroyed
	}
	var inner []byte
	var aeadErr error
	if hErr == nil {
		defer or.Destroy()
		inner, aeadErr = boxaead.OpenSingle(boxaead.Op{
			AEADID: spec.AEAD,
			Key:    &or.DEMKey,
			Nonce:  or.DEMNonce,
			AAD:    or.TranscriptHash[:],
		}, nil, body)
	}
	// Consult Gobra-verified AEAD-first decision: if !aeadOK, NEVER call Verify.
	d1 := decideAfterAEAD(hErr == nil && aeadErr == nil)
	if !d1.CallVerify {
		subtleext.ClearBytes(inner)
		return nil, pqc.ErrOpenFailed
	}
	return verifyAndExtractSingle(senderVK, recipSK.pub.raw.PKHash, or.TranscriptHash, inner)
}

func validateSingleOpenInputs(senderVK *VerifyKey, recipSK *RecipientPrivateKey, ciphertext []byte) (int, error) {
	if senderVK == nil || !senderVK.suite.valid() || senderVK.raw == nil {
		return 0, pqc.ErrInvalidKey
	}
	if err := recipSK.checkAlive(); err != nil {
		return 0, err
	}
	if senderVK.suite.prof.Spec.ID != recipSK.suite.prof.Spec.ID {
		return 0, pqc.ErrSuiteMismatch
	}
	spec := recipSK.suite.prof.Spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return 0, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.SigSize+spec.TagSize {
		return 0, pqc.ErrOpenFailed
	}
	if len(ciphertext)-headerLen-spec.SigSize-spec.TagSize > DefaultMaxMessageSize {
		return 0, pqc.ErrMessageTooLarge
	}
	return headerLen, nil
}

func verifyAndExtractSingle(senderVK *VerifyKey, pkHash, hFinal [32]byte, inner []byte) ([]byte, error) {
	spec := senderVK.suite.prof.Spec
	if len(inner) < spec.SigSize {
		subtleext.ClearBytes(inner)
		return nil, pqc.ErrOpenFailed
	}
	sig := inner[:spec.SigSize]
	pt := inner[spec.SigSize:]

	bind := computeSingleBind(hFinal, pkHash, senderVK.rawBytes, pt)
	vErr := senderVK.suite.sig.verify(senderVK.raw, bind[:], sig, &pqc.SignOptions{Context: cascade.DomainAuthBoxCtx})
	subtleext.ClearBytes(bind[:])

	d2 := decideAfterVerify(true, vErr == nil)
	if d2.ZeroizePT {
		subtleext.ClearBytes(inner)
		return nil, pqc.ErrOpenFailed
	}
	out := make([]byte, len(pt))
	copy(out, pt)
	subtleext.ClearBytes(inner)
	return out, nil
}
