// Package authbox implements Inside-Bound post-quantum signcryption (single-shot)
// and chained-chunk authenticated streaming (OAE2 authstream) over serial cascaded hybrid
// KEM envelopes with UKS and surreptitious forwarding defenses.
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
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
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
	var out [64]byte
	digest := func() {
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
		h.sum(&out)
		subtleext.ClearBytes(ptHash[:])
	}
	if fips140.Enabled() {
		digest()
	} else {
		secretmem.Do(digest)
	}
	return out
}

func checkAppendAlias(dst []byte, needed int, in, aad []byte) error {
	if len(dst) > math.MaxInt-needed {
		return pqc.ErrMessageTooLarge
	}
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.AnyOverlap(outRegion, in) || slicealias.AnyOverlap(outRegion, aad) {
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

// SealTo performs Inside-Bound Signcryption from sk to recip over the serial cascaded KEM envelope.
func (sk *SigningKey) SealTo(recip *RecipientPublicKey, plaintext, aad []byte) ([]byte, error) {
	return sk.AppendSealTo(nil, recip, plaintext, aad)
}

func (sk *SigningKey) signAndPackSingle(hFinal, pkHash [32]byte, plaintext []byte) ([]byte, error) {
	bind := computeSingleBind(hFinal, pkHash, sk.vk.rawBytes, plaintext)
	sig, err := sk.signWithContext(cascade.DomainAuthBoxCtx, bind[:])
	subtleext.ClearBytes(bind[:])
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(sig)
	if len(sig) != sk.suite.prof.Spec.SigSize {
		return nil, pqc.ErrInvalidSignature
	}
	inner := make([]byte, len(sig)+len(plaintext))
	copy(inner[:len(sig)], sig)
	copy(inner[len(sig):], plaintext)
	return inner, nil
}

// AppendSealTo performs Inside-Bound Signcryption from sk to recip and appends the v3 packet to dst.
func (sk *SigningKey) AppendSealTo(dst []byte, recip *RecipientPublicKey, plaintext, aad []byte) ([]byte, error) {
	if err := validateSingleSealInputs(sk, recip, len(plaintext)); err != nil {
		return nil, err
	}
	spec := recip.suite.prof.Spec
	overhead := wire.StartHeaderSize + spec.EncOrSaltSize + spec.SigSize + spec.TagSize
	if len(plaintext) > math.MaxInt-overhead {
		return nil, pqc.ErrMessageTooLarge
	}
	needed := overhead + len(plaintext)
	if err := checkAppendAlias(dst, needed, plaintext, aad); err != nil {
		return nil, err
	}

	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeSingle,
		SuiteID: spec.ID,
	})
	sr, err := cascade.SealHeader(recip.raw, cascade.HeaderParams{
		Header2:  sh[:],
		UserAAD:  aad,
		SenderVK: sk.vk.rawBytes,
	})
	if err != nil {
		return nil, err
	}
	defer sr.Destroy()

	inner, err := sk.signAndPackSingle(sr.TranscriptHash, recip.raw.PKHash, plaintext)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(inner)

	origLen := len(dst)
	dst = growAppendBuf(dst, needed)
	dst = append(dst, sh[:]...)
	dst = append(dst, sr.Enc...)
	sealed, err := boxaead.SealSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &sr.DEMKey,
		Nonce:  sr.DEMNonce,
		AAD:    sr.TranscriptHash[:],
	}, dst, inner)
	if err != nil {
		subtleext.ClearBytes(dst[origLen:])
		return nil, err
	}
	return sealed, nil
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
	if err := boxaead.CheckRuntimeSupport(recipPK.suite.prof.Spec.AEAD); err != nil {
		return err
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

// OpenFrom verifies and decrypts a single-shot authbox ciphertext using AEAD-first verification.
// On any AEAD or signature failure, OpenFrom returns uniform ErrOpenFailed and wipes plaintext buffers.
func (sk *RecipientPrivateKey) OpenFrom(sender *VerifyKey, ciphertext, aad []byte) ([]byte, error) {
	return sk.AppendOpenFrom(nil, sender, ciphertext, aad)
}

// AppendOpenFrom verifies and decrypts a single-shot authbox ciphertext using AEAD-first verification,
// appending authenticated plaintext to dst only after both AEAD and signature checks succeed.
func (sk *RecipientPrivateKey) AppendOpenFrom(dst []byte, sender *VerifyKey, ciphertext, aad []byte) ([]byte, error) {
	headerLen, ptLen, err := validateSingleOpenInputs(sender, sk, ciphertext)
	if err != nil {
		return nil, err
	}
	if err := checkAppendAlias(dst, ptLen, ciphertext, aad); err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	header := ciphertext[:headerLen]
	body := ciphertext[headerLen:]

	sk.mu.RLock()
	if sk.destroyed {
		sk.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		sk.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, hErr := cascade.OpenHeader(sk.raw, header[wire.StartHeaderSize:], cascade.HeaderParams{
		Header2:  header[:wire.StartHeaderSize],
		UserAAD:  aad,
		SenderVK: sender.rawBytes,
	})
	sk.mu.RUnlock()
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
	return verifyAndExtractSingle(dst, verifyExtractArgs{
		senderVK: sender,
		pkHash:   sk.pub.raw.PKHash,
		hFinal:   or.TranscriptHash,
		inner:    inner,
	})
}

func validateSingleOpenInputs(senderVK *VerifyKey, recipSK *RecipientPrivateKey, ciphertext []byte) (headerLen, ptLen int, err error) {
	if err := validateOpenKeys(senderVK, recipSK); err != nil {
		return 0, 0, err
	}
	spec := recipSK.suite.prof.Spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return 0, 0, err
	}
	headerLen = wire.StartHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.SigSize+spec.TagSize {
		return 0, 0, pqc.ErrOpenFailed
	}
	ptLen = len(ciphertext) - headerLen - spec.SigSize - spec.TagSize
	if ptLen > DefaultMaxMessageSize {
		return 0, 0, pqc.ErrMessageTooLarge
	}
	return headerLen, ptLen, nil
}

func validateOpenKeys(senderVK *VerifyKey, recipSK *RecipientPrivateKey) error {
	if senderVK == nil || !senderVK.suite.valid() || senderVK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if err := recipSK.checkAlive(); err != nil {
		return err
	}
	if senderVK.suite.prof.Spec.ID != recipSK.suite.prof.Spec.ID {
		return pqc.ErrSuiteMismatch
	}
	if err := boxaead.CheckRuntimeSupport(recipSK.suite.prof.Spec.AEAD); err != nil {
		return err
	}
	return nil
}

type verifyExtractArgs struct {
	senderVK *VerifyKey
	pkHash   [32]byte
	hFinal   [32]byte
	inner    []byte
}

func verifyAndExtractSingle(dst []byte, args verifyExtractArgs) ([]byte, error) {
	spec := args.senderVK.suite.prof.Spec
	if len(args.inner) < spec.SigSize {
		subtleext.ClearBytes(args.inner)
		return nil, pqc.ErrOpenFailed
	}
	sig := args.inner[:spec.SigSize]
	pt := args.inner[spec.SigSize:]

	bind := computeSingleBind(args.hFinal, args.pkHash, args.senderVK.rawBytes, pt)
	vErr := args.senderVK.suite.sig.verify(args.senderVK.raw, bind[:], sig, &pqc.SignOptions{Context: cascade.DomainAuthBoxCtx})
	subtleext.ClearBytes(bind[:])

	d2 := decideAfterVerify(true, vErr == nil)
	if d2.ZeroizePT {
		subtleext.ClearBytes(args.inner)
		return nil, pqc.ErrOpenFailed
	}
	dst = append(dst, pt...)
	subtleext.ClearBytes(args.inner)
	return dst, nil
}
