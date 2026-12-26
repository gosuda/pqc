// Package authbox implements Inside-Bound post-quantum signcryption (single-shot)
// and chained-chunk authenticated streaming (authstream) with KCI, UKS, and
// Surreptitious Forwarding defenses.
package authbox

import (
	"encoding/binary"
	"errors"
	"math"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// DefaultMaxMessageSize is the default 64 MiB plaintext limit for single-shot authbox operations.
	DefaultMaxMessageSize = 64 << 20

	domAuthBoxBind   = "gosuda.pqc.authbox.v1.bind"
	domAuthBoxSig    = "gosuda.pqc.authbox.v1.sig"
	domAuthBoxHPKE   = "gosuda.pqc.authbox.v1.hpke"
	domAuthBoxExpKey = "gosuda.pqc.authbox.key.v1"
)

// Options configures optional limits for single-shot authbox Seal / Open operations.
type Options struct {
	// MaxMessageSize overrides DefaultMaxMessageSize (64 MiB) when > 0.
	MaxMessageSize int
}

func (o *Options) maxMessageSize() int {
	if o == nil || o.MaxMessageSize <= 0 {
		return DefaultMaxMessageSize
	}
	return o.MaxMessageSize
}

type singleBindInputs struct {
	fh        [wire.FixedHeaderSize]byte
	senderID  [64]byte
	recipID   [64]byte
	userAAD   []byte
	plaintext []byte
}

func computeSingleBind(in singleBindInputs) [64]byte {
	aadHash := keccak.SumSHA3512(in.userAAD)
	ptHash := keccak.SumSHA3512(in.plaintext)
	h := keccak.NewSHA3512()
	h.Write([]byte(domAuthBoxBind))
	h.Write(in.fh[:])
	h.Write(in.senderID[:])
	h.Write(in.recipID[:])
	h.Write(aadHash[:])
	h.Write(ptHash[:])
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	subtleext.ClearBytes(ptHash[:])
	return out
}

func buildAuthHPKEInfo(fh [wire.FixedHeaderSize]byte, senderID, recipID [64]byte) []byte {
	info := make([]byte, 0, len(domAuthBoxHPKE)+wire.FixedHeaderSize+len(senderID)+len(recipID))
	info = append(info, domAuthBoxHPKE...)
	info = append(info, fh[:]...)
	info = append(info, senderID[:]...)
	return append(info, recipID[:]...)
}

// Seal performs Inside-Bound Signcryption from senderSK to recipPK with DefaultMaxMessageSize.
func Seal(senderSK *SigningKey, recipPK *RecipientPublicKey, plaintext, aad []byte) ([]byte, error) {
	return (&Options{}).Seal(senderSK, recipPK, plaintext, aad)
}

// Seal performs Inside-Bound Signcryption using o's message size limit.
func (o *Options) Seal(senderSK *SigningKey, recipPK *RecipientPublicKey, plaintext, aad []byte) ([]byte, error) {
	if err := validateSingleSealInputs(senderSK, recipPK, len(plaintext), o.maxMessageSize()); err != nil {
		return nil, err
	}
	spec := recipPK.suite.spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthBox,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	bind := computeSingleBind(singleBindInputs{
		fh: fh, senderID: senderSK.vk.senderID, recipID: recipPK.recipID, userAAD: aad, plaintext: plaintext,
	})
	sig, err := senderSK.signWithContext(domAuthBoxSig, bind[:])
	subtleext.ClearBytes(bind[:])
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(sig)
	if len(sig) != spec.SigSize {
		return nil, pqc.ErrInvalidSignature
	}
	inner, err := packSigPayload(sig, plaintext)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(inner)
	return encryptInnerBox(recipPK, innerBoxEnv{fh: fh, senderID: senderSK.vk.senderID, aad: aad}, inner)
}

func validateSingleSealInputs(senderSK *SigningKey, recipPK *RecipientPublicKey, ptLen, maxPT int) error {
	if err := senderSK.checkAlive(); err != nil {
		return err
	}
	if recipPK == nil || !recipPK.suite.valid() || recipPK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if senderSK.suite.spec.ID != recipPK.suite.spec.ID {
		return pqc.ErrSuiteMismatch
	}
	if ptLen > maxPT {
		return pqc.ErrMessageTooLarge
	}
	return nil
}

type innerBoxEnv struct {
	fh       [wire.FixedHeaderSize]byte
	senderID [64]byte
	aad      []byte
}

func encryptInnerBox(recipPK *RecipientPublicKey, env innerBoxEnv, inner []byte) ([]byte, error) {
	spec := recipPK.suite.spec
	info := buildAuthHPKEInfo(env.fh, env.senderID, recipPK.recipID)
	enc, sender, err := hpke.NewSender(recipPK.raw, recipPK.suite.kdf, hpke.ExportOnly(), info)
	if err != nil {
		return nil, err
	}
	defer sender.Destroy()

	exportKey, err := sender.Export(domAuthBoxExpKey, boxaead.SymKeySize)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(exportKey)

	header := make([]byte, wire.FixedHeaderSize+len(enc))
	copy(header[:wire.FixedHeaderSize], env.fh[:])
	copy(header[wire.FixedHeaderSize:], enc)

	aeadKey, aeadNonce, err := boxaead.DeriveBoxKeyNonce(spec.AEAD, header, exportKey)
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&aeadKey)
	defer subtleext.ClearBytes(aeadNonce)

	aadIn := boxaead.BuildSingleAAD(header, env.aad)
	return boxaead.SealSingle(boxaead.Op{AEADID: spec.AEAD, Key: &aeadKey, Nonce: aeadNonce, AAD: aadIn}, header, inner)
}

func toUint32Len(n int) (uint32, error) {
	if n < 0 || uint64(n) > math.MaxUint32 {
		return 0, pqc.ErrInvalidInput
	}
	return uint32(n), nil
}

func packSigPayload(sig, plaintext []byte) ([]byte, error) {
	sigLen, err := toUint32Len(len(sig))
	if err != nil {
		return nil, err
	}
	inner := make([]byte, 4+len(sig)+len(plaintext))
	binary.BigEndian.PutUint32(inner[0:4], sigLen)
	copy(inner[4:4+len(sig)], sig)
	copy(inner[4+len(sig):], plaintext)
	return inner, nil
}

// Open verifies and decrypts a single-shot authbox ciphertext using AEAD-first verification.
// On any AEAD or signature failure, Open returns uniform ErrOpenFailed and wipes plaintext buffers.
func Open(senderVK *VerifyKey, recipSK *RecipientPrivateKey, ciphertext, aad []byte) ([]byte, error) {
	return (&Options{}).Open(senderVK, recipSK, ciphertext, aad)
}

// Open verifies and decrypts a single-shot authbox ciphertext using o's size limit.
func (o *Options) Open(senderVK *VerifyKey, recipSK *RecipientPrivateKey, ciphertext, aad []byte) ([]byte, error) {
	headerLen, err := validateSingleOpenInputs(senderVK, recipSK, ciphertext, o.maxMessageSize())
	if err != nil {
		return nil, err
	}
	var fh [wire.FixedHeaderSize]byte
	copy(fh[:], ciphertext[:wire.FixedHeaderSize])
	env := innerBoxEnv{fh: fh, senderID: senderVK.senderID, aad: aad}

	inner, err := decryptInnerBox(recipSK, env, ciphertext[:headerLen], ciphertext[headerLen:])
	if errors.Is(err, pqc.ErrKeyDestroyed) {
		return nil, pqc.ErrKeyDestroyed
	}
	// Consult Gobra-verified AEAD-first decision: if !aeadOK, NEVER call Verify.
	d1 := decideAfterAEAD(err == nil)
	if !d1.CallVerify {
		subtleext.ClearBytes(inner)
		return nil, pqc.ErrOpenFailed
	}
	return verifyAndExtractSingle(senderVK, recipSK, env, inner)
}

func validateSingleOpenInputs(senderVK *VerifyKey, recipSK *RecipientPrivateKey, ciphertext []byte, maxPT int) (int, error) {
	if senderVK == nil || !senderVK.suite.valid() || senderVK.raw == nil {
		return 0, pqc.ErrInvalidKey
	}
	if err := recipSK.checkAlive(); err != nil {
		return 0, err
	}
	if senderVK.suite.spec.ID != recipSK.suite.spec.ID {
		return 0, pqc.ErrSuiteMismatch
	}
	spec := recipSK.suite.spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return 0, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	minInner := 4 + spec.SigSize
	if len(ciphertext) < headerLen+minInner+spec.TagSize {
		return 0, pqc.ErrOpenFailed
	}
	if len(ciphertext)-headerLen-minInner-spec.TagSize > maxPT {
		return 0, pqc.ErrMessageTooLarge
	}
	return headerLen, nil
}

func decryptInnerBox(recipSK *RecipientPrivateKey, env innerBoxEnv, header, body []byte) ([]byte, error) {
	spec := recipSK.suite.spec
	info := buildAuthHPKEInfo(env.fh, env.senderID, recipSK.pub.recipID)
	exportKey, err := recipSK.deriveExportKey(header[wire.FixedHeaderSize:], info, domAuthBoxExpKey)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(exportKey)

	aeadKey, aeadNonce, err := boxaead.DeriveBoxKeyNonce(spec.AEAD, header, exportKey)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&aeadKey)
	defer subtleext.ClearBytes(aeadNonce)

	aadIn := boxaead.BuildSingleAAD(header, env.aad)
	return boxaead.OpenSingle(boxaead.Op{AEADID: spec.AEAD, Key: &aeadKey, Nonce: aeadNonce, AAD: aadIn}, nil, body)
}

func verifyAndExtractSingle(senderVK *VerifyKey, recipSK *RecipientPrivateKey, env innerBoxEnv, inner []byte) ([]byte, error) {
	spec := senderVK.suite.spec
	if len(inner) < 4 {
		subtleext.ClearBytes(inner)
		return nil, pqc.ErrOpenFailed
	}
	sigLen := int(binary.BigEndian.Uint32(inner[0:4]))
	if sigLen != spec.SigSize || len(inner) < 4+sigLen {
		subtleext.ClearBytes(inner)
		return nil, pqc.ErrOpenFailed
	}
	sig := inner[4 : 4+sigLen]
	pt := inner[4+sigLen:]

	bind := computeSingleBind(singleBindInputs{
		fh: env.fh, senderID: senderVK.senderID, recipID: recipSK.pub.recipID, userAAD: env.aad, plaintext: pt,
	})
	vErr := senderVK.suite.sig.Verify(senderVK.raw, bind[:], sig, &pqc.SignOptions{Context: domAuthBoxSig})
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
