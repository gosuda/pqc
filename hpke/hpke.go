// Package hpke implements RFC 9180bis and draft-ietf-hpke-pq Hybrid Public Key Encryption
// over standard and private KEMs. The base-mode API matches crypto/hpke.
package hpke

import (
	"crypto/cipher"
	stdhpke "crypto/hpke"
	"encoding/binary"
	"math"
	"slices"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// ModeBase is RFC 9180 HPKE mode_base (0x00).
	ModeBase uint8 = 0x00
	// ModePSK is RFC 9180 HPKE mode_psk (0x01).
	ModePSK uint8 = 0x01

	privateKEMMinID = uint16(0xFF00)
	minPSKLength    = 32
	maxExportLen    = 0xFFFF
)

// PSK holds a pre-shared key (>= 32 bytes) and its non-empty identifier for ModePSK.
type PSK struct {
	Key []byte
	ID  []byte // zeroize:public
}

// Destroy wipes the PSK secret key bytes and clears both fields.
//
//go:noinline
func (p *PSK) Destroy() {
	if p == nil {
		return
	}
	subtleext.ClearBytes(p.Key)
	p.Key = nil
	p.ID = nil // zeroize:public
}

type keyScheduleArgs struct {
	mode         uint8
	sharedSecret []byte
	kemID        uint16
	kemSec       pqc.Security
	kdf          kdfAlgorithm
	aead         aeadAlgorithm
	suiteID      []byte
	info         []byte
	psk          PSK
}

type hpkeCtx struct {
	mu sync.Mutex
	// +checklocks:mu
	destroyed bool
	kemID     uint16
	sec       pqc.Security
	// +checklocks:mu
	kdf kdfAlgorithm
	// +checklocks:mu
	aead aeadAlgorithm
	// +checklocks:mu
	suiteID []byte // zeroize:public
	// +checklocks:mu
	cipherAEAD cipher.AEAD
	// +checklocks:mu
	baseNonce [12]byte
	// +checklocks:mu
	nonceBuf [12]byte
	// +checklocks:mu
	nonceLen int
	// +checklocks:mu
	exporterSecret []byte
	// +checklocks:mu
	seqNum uint64
	// +checklocks:mu
	stdSender *stdhpke.Sender
	// +checklocks:mu
	stdRecipient *stdhpke.Recipient
}

type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}

// Sender is a stateful HPKE sending context.
type Sender struct {
	noCopy noCopy
	ctx    *hpkeCtx
}

// Recipient is a stateful HPKE receiving context.
type Recipient struct {
	noCopy noCopy
	ctx    *hpkeCtx
}

// buildSuiteID encodes RFC 9180 suite_id using prefix "HPKE" for standard/draft KEMs
// and "GPQC-HPKE-v1" for private KEM IDs (>= 0xFF00) so private suites never collide
// with future IANA assignments.
func buildSuiteID(kemID, kdfID, aeadID uint16) []byte {
	var buf [hpkeCorePrivSuiteIDLen]byte
	n := encodeHPKESuiteIDCore(&buf, kemID, kdfID, aeadID)
	sid := make([]byte, n)
	copy(sid, buf[:n])
	return sid
}

func toUint16Len(n int) (uint16, error) {
	v, ok := checkHPKEUint16LenCore(n)
	if !ok {
		return 0, pqc.ErrInvalidInput
	}
	return v, nil
}

func checkHPKEAEADLimits(aead aeadAlgorithm, ptLen, aadLen int) error {
	supported, inputOK, within := validateHPKEAEADLimitsCore(aead.ID(), ptLen, aadLen)
	if !inputOK {
		return pqc.ErrInvalidInput
	}
	if !supported {
		return pqc.ErrUnsupportedSuite
	}
	if !within {
		return pqc.ErrMessageTooLarge
	}
	return nil
}

func validatePSKArgs(mode uint8, psk PSK) error {
	modeOK, argsOK := validateHPKEModeAndPSKCore(mode, len(psk.Key), len(psk.ID))
	if !modeOK {
		return pqc.ErrUnsupportedSuite
	}
	if !argsOK {
		return pqc.ErrInvalidInput
	}
	return nil
}

func newContext(args keyScheduleArgs) (*hpkeCtx, error) {
	if !args.kdf.valid() || !args.aead.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if err := validatePSKArgs(args.mode, args.psk); err != nil {
		return nil, err
	}
	if args.kemSec == (pqc.Security{}) {
		if k, err := NewKEM(args.kemID); err == nil {
			args.kemSec = k.Security()
		}
	}
	args.suiteID = buildSuiteID(args.kemID, args.kdf.ID(), args.aead.ID())
	var ctx *hpkeCtx
	var err error
	secretmem.Do(func() {
		if args.kdf.OneStage() {
			ctx, err = newContextOneStage(args)
			return
		}
		ctx, err = newContextTwoStage(args)
	})
	return ctx, err
}

func (a keyScheduleArgs) layoutCheck() hpkeKeyScheduleCheck {
	return hpkeKeyScheduleCheck{
		KDFID: a.kdf.ID(), AEADID: a.aead.ID(), Mode: a.mode,
		SSLen: len(a.sharedSecret), PSKKeyLen: len(a.psk.Key),
		PSKIDLen: len(a.psk.ID), InfoLen: len(a.info),
	}
}

func newContextOneStage(a keyScheduleArgs) (*hpkeCtx, error) {
	lay, ok := validateHPKEKeyScheduleLayoutCore(a.layoutCheck())
	if !ok {
		return nil, pqc.ErrInvalidInput
	}
	pskLen, _ := toUint16Len(len(a.psk.Key))
	ssLen, _ := toUint16Len(len(a.sharedSecret))
	pskIDLen, _ := toUint16Len(len(a.psk.ID))
	infoLen, _ := toUint16Len(len(a.info))

	secrets := make([]byte, 0, lay.SecretsLen)
	secrets = binary.BigEndian.AppendUint16(secrets, pskLen)
	secrets = append(secrets, a.psk.Key...)
	secrets = binary.BigEndian.AppendUint16(secrets, ssLen)
	secrets = append(secrets, a.sharedSecret...)
	defer subtleext.ClearBytes(secrets)

	ksCtx := make([]byte, 0, lay.KSCtxLen)
	ksCtx = append(ksCtx, a.mode)
	ksCtx = binary.BigEndian.AppendUint16(ksCtx, pskIDLen)
	ksCtx = append(ksCtx, a.psk.ID...)
	ksCtx = binary.BigEndian.AppendUint16(ksCtx, infoLen)
	ksCtx = append(ksCtx, a.info...)

	nk, nn := lay.KeySize, lay.NonceSize
	totalLen, _ := toUint16Len(lay.DeriveLen)
	derived, err := a.kdf.labeledDerive(kdfOp{
		ver: stdVersionLabel, sid: a.suiteID, ikm: secrets, label: "secret", ctx: ksCtx, length: totalLen,
	})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(derived)
	return finishContext(a, derived[:nk], derived[nk:nk+nn], derived[nk+nn:])
}

func newContextTwoStage(a keyScheduleArgs) (*hpkeCtx, error) {
	lay, ok := validateHPKEKeyScheduleLayoutCore(a.layoutCheck())
	if !ok {
		return nil, pqc.ErrInvalidInput
	}
	kdf := a.kdf
	pskIDHash, err := kdf.labeledExtract(kdfOp{ver: stdVersionLabel, sid: a.suiteID, label: "psk_id_hash", ikm: a.psk.ID})
	if err != nil {
		return nil, err
	}
	infoHash, err := kdf.labeledExtract(kdfOp{ver: stdVersionLabel, sid: a.suiteID, label: "info_hash", ikm: a.info})
	if err != nil {
		return nil, err
	}
	ksCtx := make([]byte, 0, lay.KSCtxLen)
	ksCtx = append(ksCtx, a.mode)
	ksCtx = append(ksCtx, pskIDHash...)
	ksCtx = append(ksCtx, infoHash...)

	secret, err := kdf.labeledExtract(kdfOp{ver: stdVersionLabel, sid: a.suiteID, salt: a.sharedSecret, label: "secret", ikm: a.psk.Key})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(secret)

	var key, baseNonce []byte
	if !lay.ExportOnly {
		nk, _ := toUint16Len(lay.KeySize)
		nn, _ := toUint16Len(lay.NonceSize)
		key, err = kdf.labeledExpand(kdfOp{ver: stdVersionLabel, sid: a.suiteID, ikm: secret, label: "key", ctx: ksCtx, length: nk})
		if err != nil {
			return nil, err
		}
		defer subtleext.ClearBytes(key)
		baseNonce, err = kdf.labeledExpand(kdfOp{ver: stdVersionLabel, sid: a.suiteID, ikm: secret, label: "base_nonce", ctx: ksCtx, length: nn})
		if err != nil {
			return nil, err
		}
		defer subtleext.ClearBytes(baseNonce)
	}
	nh, _ := toUint16Len(lay.DeriveLen)
	expSecret, err := kdf.labeledExpand(kdfOp{ver: stdVersionLabel, sid: a.suiteID, ikm: secret, label: "exp", ctx: ksCtx, length: nh})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(expSecret)
	return finishContext(a, key, baseNonce, expSecret)
}

func finishContext(a keyScheduleArgs, key, baseNonce, expSecret []byte) (*hpkeCtx, error) {
	seqSt, ok := initHPKESeqStateCore(a.aead.ID())
	if !ok {
		return nil, pqc.ErrUnsupportedSuite
	}
	var ca cipher.AEAD
	if !seqSt.ExportOnly {
		var err error
		ca, err = a.aead.newCipher(key)
		if err != nil {
			return nil, err
		}
	}
	expCopy := make([]byte, len(expSecret))
	copy(expCopy, expSecret)
	ctx := &hpkeCtx{
		kemID:          a.kemID,
		sec:            combineHPKESecurity(a.kemSec, a.kdf, a.aead),
		kdf:            a.kdf,
		aead:           a.aead,
		suiteID:        a.suiteID,
		cipherAEAD:     ca,
		nonceLen:       seqSt.NonceLen,
		exporterSecret: expCopy,
		seqNum:         seqSt.Seq,
	}
	copy(ctx.baseNonce[:], baseNonce)
	return ctx, nil
}

// NewSender creates a ModeBase HPKE sending context for recipient pk using (kdf, aead).
func NewSender(key PublicKey, kd KDF, cipher AEAD, info []byte) (enc []byte, sender *Sender, err error) {
	pk := concretePublicKey(key)
	kdf, aead := concreteAlgorithms(kd, cipher)
	if err := checkSenderSuite(ModeBase, pk, kdf, aead); err != nil {
		return nil, nil, err
	}
	if enc, stdS, ok, err := tryStandardSender(pk, kdf, aead, info); ok {
		if err != nil {
			return nil, nil, err
		}
		sec := combineHPKESecurity(pk.kem.Security(), kdf, aead)
		return enc, &Sender{ctx: &hpkeCtx{kemID: pk.kem.desc.ID, sec: sec, kdf: kdf, aead: aead, stdSender: stdS}}, nil
	}
	ss, enc, err := pk.encapsulate()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ss)
	ctx, err := newContext(keyScheduleArgs{mode: ModeBase, sharedSecret: ss, kemID: pk.kem.desc.ID, kemSec: pk.kem.Security(), kdf: kdf, aead: aead, info: info})
	if err != nil {
		return nil, nil, err
	}
	return enc, &Sender{ctx: ctx}, nil
}

// NewRecipient creates a ModeBase HPKE receiving context for recipient sk using (kdf, aead).
//
//nolint:complexity // exported API signature requires 5 parameters
func NewRecipient(enc []byte, key PrivateKey, kd KDF, cipher AEAD, info []byte) (*Recipient, error) {
	sk := concretePrivateKey(key)
	kdf, aead := concreteAlgorithms(kd, cipher)
	if err := checkRecipientSuite(ModeBase, sk, kdf, aead); err != nil {
		return nil, err
	}
	return newRecipient(sk, recipientSetup{mode: ModeBase, enc: enc, kdf: kdf, aead: aead, info: info})
}

type recipientSetup struct {
	mode uint8
	enc  []byte
	kdf  kdfAlgorithm
	aead aeadAlgorithm
	info []byte
	psk  PSK
}

func newRecipient(sk *privateKey, args recipientSetup) (*Recipient, error) {
	kdf, aead := args.kdf, args.aead
	if args.mode == ModeBase {
		if stdR, ok, err := tryStandardRecipient(sk, args); ok {
			if err != nil {
				return nil, err
			}
			sec := combineHPKESecurity(sk.kem.Security(), kdf, aead)
			return &Recipient{ctx: &hpkeCtx{kemID: sk.kem.desc.ID, sec: sec, kdf: kdf, aead: aead, stdRecipient: stdR}}, nil
		}
	} else if err := validatePSKArgs(args.mode, args.psk); err != nil {
		return nil, err
	}
	ss, err := sk.decapsulate(args.enc)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(ss)
	ctx, err := newContext(keyScheduleArgs{mode: args.mode, sharedSecret: ss, kemID: sk.kem.desc.ID, kemSec: sk.kem.Security(), kdf: kdf, aead: aead, info: args.info, psk: args.psk})
	if err != nil {
		return nil, err
	}
	return &Recipient{ctx: ctx}, nil
}

// NewSenderPSK creates a ModePSK HPKE sending context binding a >=32-byte PSK and non-empty ID.
//
//nolint:complexity // exported API signature requires 5 parameters
func NewSenderPSK(key PublicKey, kd KDF, cipher AEAD, psk PSK, info []byte) (enc []byte, sender *Sender, err error) {
	pk := concretePublicKey(key)
	kdf, aead := concreteAlgorithms(kd, cipher)
	if err := checkSenderSuite(ModePSK, pk, kdf, aead); err != nil {
		return nil, nil, err
	}
	if err := validatePSKArgs(ModePSK, psk); err != nil {
		return nil, nil, err
	}
	ss, enc, err := pk.encapsulate()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ss)
	ctx, err := newContext(keyScheduleArgs{mode: ModePSK, sharedSecret: ss, kemID: pk.kem.desc.ID, kemSec: pk.kem.Security(), kdf: kdf, aead: aead, info: info, psk: psk})
	if err != nil {
		return nil, nil, err
	}
	return enc, &Sender{ctx: ctx}, nil
}

// NewRecipientPSK creates a ModePSK HPKE receiving context binding a >=32-byte PSK and non-empty ID.
//
//nolint:complexity // exported API signature requires 6 parameters
func NewRecipientPSK(enc []byte, key PrivateKey, kd KDF, cipher AEAD, psk PSK, info []byte) (*Recipient, error) {
	sk := concretePrivateKey(key)
	kdf, aead := concreteAlgorithms(kd, cipher)
	if err := checkRecipientSuite(ModePSK, sk, kdf, aead); err != nil {
		return nil, err
	}
	return newRecipient(sk, recipientSetup{mode: ModePSK, enc: enc, kdf: kdf, aead: aead, info: info, psk: psk})
}

// Seal performs single-shot ModeBase HPKE encryption returning enc || ciphertext.
//
//nolint:complexity // exported API signature requires 5 parameters
func Seal(pk PublicKey, kdf KDF, aead AEAD, info, plaintext []byte) ([]byte, error) {
	enc, sender, err := NewSender(pk, kdf, aead, info)
	if err != nil {
		return nil, err
	}
	defer sender.Destroy()
	return sender.AppendSeal(slices.Clip(enc), nil, plaintext)
}

// Open performs single-shot ModeBase HPKE decryption on enc || ciphertext.
//
//nolint:complexity // exported API signature requires 5 parameters
func Open(key PrivateKey, kd KDF, cipher AEAD, info, ciphertext []byte) ([]byte, error) {
	kdf, aead := concreteAlgorithms(kd, cipher)
	return open(concretePrivateKey(key), recipientSetup{mode: ModeBase, kdf: kdf, aead: aead, info: info}, ciphertext)
}

// SealPSK performs single-shot ModePSK HPKE encryption returning enc || ciphertext.
//
//nolint:complexity // exported API signature requires 6 parameters
func SealPSK(pk PublicKey, kdf KDF, aead AEAD, psk PSK, info, plaintext []byte) ([]byte, error) {
	enc, sender, err := NewSenderPSK(pk, kdf, aead, psk, info)
	if err != nil {
		return nil, err
	}
	defer sender.Destroy()
	return sender.AppendSeal(slices.Clip(enc), nil, plaintext)
}

// OpenPSK performs single-shot ModePSK HPKE decryption on enc || ciphertext.
//
//nolint:complexity // exported API signature requires 6 parameters
func OpenPSK(key PrivateKey, kd KDF, cipher AEAD, psk PSK, info, ciphertext []byte) ([]byte, error) {
	kdf, aead := concreteAlgorithms(kd, cipher)
	return open(concretePrivateKey(key), recipientSetup{mode: ModePSK, kdf: kdf, aead: aead, info: info, psk: psk}, ciphertext)
}

func open(sk *privateKey, args recipientSetup, ciphertext []byte) ([]byte, error) {
	if err := checkRecipientSuite(args.mode, sk, args.kdf, args.aead); err != nil {
		return nil, err
	}
	encSize := sk.kem.EncSize()
	if encSize <= 0 || len(ciphertext) < encSize {
		return nil, pqc.ErrOpenFailed
	}
	args.enc = ciphertext[:encSize]
	r, err := newRecipient(sk, args)
	if err != nil {
		return nil, err
	}
	defer r.Destroy()
	return r.Open(nil, ciphertext[encSize:])
}

// Overhead returns the per-message AEAD authentication tag overhead in bytes, or 0 for invalid/ExportOnly senders.
func (s *Sender) Overhead() int {
	if s == nil || s.ctx == nil {
		return 0
	}
	s.ctx.mu.Lock()
	defer s.ctx.mu.Unlock()
	if s.ctx.destroyed || s.ctx.aead.isExportOnly() {
		return 0
	}
	return s.ctx.aead.Overhead()
}

// Seal encrypts plaintext with optional aad, advancing the sender sequence counter.
func (s *Sender) Seal(aad, plaintext []byte) ([]byte, error) {
	return s.AppendSeal(nil, aad, plaintext)
}

func checkAppendOverlap(dst []byte, needed int, in, aad []byte) error {
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.InexactOverlap(outRegion, in) || slicealias.AnyOverlap(outRegion, aad) {
			return pqc.ErrInvalidInput
		}
	}
	return nil
}

// AppendSeal encrypts plaintext with optional aad and appends the ciphertext to dst.
// Steady-state non-FIPS calls allocate 0 bytes when dst has sufficient spare capacity.
func (s *Sender) AppendSeal(dst, aad, plaintext []byte) ([]byte, error) {
	if s == nil || s.ctx == nil {
		return nil, pqc.ErrInvalidKey
	}
	c := s.ctx
	c.mu.Lock()
	defer c.mu.Unlock()
	if err := c.validateSealInputsLocked(dst, aad, plaintext); err != nil {
		return nil, err
	}
	if c.stdSender != nil {
		ct, err := c.stdSender.Seal(aad, plaintext)
		if err != nil {
			return nil, pqc.ErrMessageTooLarge
		}
		if len(dst) == 0 && cap(dst) == 0 {
			return ct, nil
		}
		return append(dst, ct...), nil
	}
	return c.sealLocalLocked(dst, aad, plaintext)
}

// +checklocks:c.mu
func (c *hpkeCtx) validateSealInputsLocked(dst, aad, plaintext []byte) error {
	if err := c.checkAEADReadyLocked(); err != nil {
		return err
	}
	overhead := c.aead.Overhead()
	if len(plaintext) > math.MaxInt-overhead {
		return pqc.ErrMessageTooLarge
	}
	needed := len(plaintext) + overhead
	if len(dst) > math.MaxInt-needed {
		return pqc.ErrMessageTooLarge
	}
	if err := checkHPKEAEADLimits(c.aead, len(plaintext), len(aad)); err != nil {
		return err
	}
	return checkAppendOverlap(dst, needed, plaintext, aad)
}

// +checklocks:c.mu
func (c *hpkeCtx) seqStateLocked() hpkeSeqState {
	return hpkeSeqState{
		Seq:        c.seqNum,
		NonceLen:   c.nonceLen,
		ExportOnly: c.aead.isExportOnly(),
		Destroyed:  c.destroyed,
	}
}

func mapHPKESeqErr(code uint8) error {
	switch code {
	case hpkeCoreErrDestroyed:
		return pqc.ErrKeyDestroyed
	case hpkeCoreErrOverflow:
		return pqc.ErrMessageTooLarge
	case hpkeCoreErrOpenFailed:
		return pqc.ErrOpenFailed
	default:
		return pqc.ErrUnsupportedSuite
	}
}

// +checklocks:c.mu
func (c *hpkeCtx) sealLocalLocked(dst, aad, plaintext []byte) ([]byte, error) {
	if c.cipherAEAD == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	st := c.seqStateLocked()
	next, assignedSeq, errCode, ok := stepHPKESeqCore(st, true)
	if !ok {
		return nil, mapHPKESeqErr(errCode)
	}
	if !computeHPKEXORNonceCore(&c.nonceBuf, &c.baseNonce, c.nonceLen, assignedSeq) {
		return nil, pqc.ErrUnsupportedSuite
	}
	out := c.cipherAEAD.Seal(dst, c.nonceBuf[:c.nonceLen], plaintext, aad)
	subtleext.ClearBytes(c.nonceBuf[:])
	c.seqNum = next.Seq
	return out, nil
}

// Export derives a secret of length bytes (0..65535) bound to exporterContext.
func (s *Sender) Export(exporterContext string, length int) ([]byte, error) {
	if s == nil || s.ctx == nil {
		return nil, pqc.ErrInvalidKey
	}
	return s.ctx.export(exporterContext, length)
}

// Destroy wipes the local sender schedule. For delegated contexts it drops
// the standard-library reference but cannot wipe that implementation’s state.
func (s *Sender) Destroy() {
	if s != nil && s.ctx != nil {
		s.ctx.destroy()
	}
}

func (s *Sender) usesStdlib() bool {
	if s == nil || s.ctx == nil {
		return false
	}
	s.ctx.mu.Lock()
	defer s.ctx.mu.Unlock()
	return s.ctx.stdSender != nil
}

// Overhead returns the per-message AEAD authentication tag overhead in bytes, or 0 for invalid/ExportOnly recipients.
func (r *Recipient) Overhead() int {
	if r == nil || r.ctx == nil {
		return 0
	}
	r.ctx.mu.Lock()
	defer r.ctx.mu.Unlock()
	if r.ctx.destroyed || r.ctx.aead.isExportOnly() {
		return 0
	}
	return r.ctx.aead.Overhead()
}

// Open decrypts ciphertext with optional aad, advancing the recipient counter only on success.
func (r *Recipient) Open(aad, ciphertext []byte) ([]byte, error) {
	return r.AppendOpen(nil, aad, ciphertext)
}

// AppendOpen decrypts ciphertext with optional aad and appends plaintext to dst.
// Steady-state non-FIPS calls allocate 0 bytes when dst has sufficient spare capacity.
func (r *Recipient) AppendOpen(dst, aad, ciphertext []byte) ([]byte, error) {
	if r == nil || r.ctx == nil {
		return nil, pqc.ErrInvalidKey
	}
	c := r.ctx
	c.mu.Lock()
	defer c.mu.Unlock()
	if err := c.validateOpenInputsLocked(dst, aad, ciphertext); err != nil {
		return nil, err
	}
	if c.stdRecipient != nil {
		pt, err := c.stdRecipient.Open(aad, ciphertext)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		if len(dst) == 0 && cap(dst) == 0 {
			return pt, nil
		}
		dst = append(dst, pt...)
		subtleext.ClearBytes(pt)
		return dst, nil
	}
	return c.openLocalLocked(dst, aad, ciphertext)
}

// +checklocks:c.mu
func (c *hpkeCtx) validateOpenInputsLocked(dst, aad, ciphertext []byte) error {
	if err := c.checkAEADReadyLocked(); err != nil {
		return err
	}
	overhead := c.aead.Overhead()
	if len(ciphertext) < overhead {
		return pqc.ErrOpenFailed
	}
	ptLen := len(ciphertext) - overhead
	if err := checkHPKEAEADLimits(c.aead, ptLen, len(aad)); err != nil {
		return err
	}
	if len(dst) > math.MaxInt-ptLen {
		return pqc.ErrMessageTooLarge
	}
	return checkAppendOverlap(dst, ptLen, ciphertext, aad)
}

// +checklocks:c.mu
func (c *hpkeCtx) checkAEADReadyLocked() error {
	if c.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if c.aead.isExportOnly() {
		return pqc.ErrUnsupportedSuite
	}
	return c.messagePolicyLocked()
}

// +checklocks:c.mu
func (c *hpkeCtx) openLocalLocked(dst, aad, ciphertext []byte) ([]byte, error) {
	if c.cipherAEAD == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	st := c.seqStateLocked()
	if errCode, allow := canStepHPKESeqCore(st); !allow {
		return nil, mapHPKESeqErr(errCode)
	}
	origLen := len(dst)
	ptLen := len(ciphertext) - c.aead.Overhead()
	if !computeHPKEXORNonceCore(&c.nonceBuf, &c.baseNonce, c.nonceLen, st.Seq) {
		return nil, pqc.ErrUnsupportedSuite
	}
	pt, err := c.cipherAEAD.Open(dst, c.nonceBuf[:c.nonceLen], ciphertext, aad)
	subtleext.ClearBytes(c.nonceBuf[:])
	next, _, errCode, ok := stepHPKESeqCore(st, err == nil)
	if !ok {
		if cap(dst)-origLen >= ptLen {
			subtleext.ClearBytes(dst[origLen : origLen+ptLen])
		}
		return nil, mapHPKESeqErr(errCode)
	}
	c.seqNum = next.Seq
	return pt, nil
}

// Export derives a secret of length bytes (0..65535) bound to exporterContext.
func (r *Recipient) Export(exporterContext string, length int) ([]byte, error) {
	if r == nil || r.ctx == nil {
		return nil, pqc.ErrInvalidKey
	}
	return r.ctx.export(exporterContext, length)
}

// Destroy wipes the local recipient schedule. For delegated contexts it drops
// the standard-library reference but cannot wipe that implementation’s state.
func (r *Recipient) Destroy() {
	if r != nil && r.ctx != nil {
		r.ctx.destroy()
	}
}

func (r *Recipient) usesStdlib() bool {
	if r == nil || r.ctx == nil {
		return false
	}
	r.ctx.mu.Lock()
	defer r.ctx.mu.Unlock()
	return r.ctx.stdRecipient != nil
}

func (c *hpkeCtx) export(exporterContext string, length int) ([]byte, error) {
	l16, err := toUint16Len(length)
	if err != nil {
		return nil, err
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if !validateHPKEExportLenCore(c.kdf.ID(), length) {
		return nil, pqc.ErrInvalidInput
	}
	if c.stdSender != nil {
		out, err := c.stdSender.Export(exporterContext, length)
		if err != nil {
			return nil, pqc.ErrInvalidInput
		}
		return out, nil
	}
	if c.stdRecipient != nil {
		out, err := c.stdRecipient.Export(exporterContext, length)
		if err != nil {
			return nil, pqc.ErrInvalidInput
		}
		return out, nil
	}
	return c.exportLocalLocked(exporterContext, l16)
}

// +checklocks:c.mu
func (c *hpkeCtx) exportLocalLocked(exporterContext string, l16 uint16) ([]byte, error) {
	kdf := c.kdf
	op := kdfOp{ver: stdVersionLabel, sid: c.suiteID, ikm: c.exporterSecret, label: "sec", ctx: []byte(exporterContext), length: l16}
	var out []byte
	var err error
	secretmem.Do(func() {
		if kdf.OneStage() {
			out, err = kdf.labeledDerive(op)
			return
		}
		out, err = kdf.labeledExpand(op)
	})
	return out, err
}

func (c *hpkeCtx) destroy() {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.destroyed {
		return
	}
	subtleext.ClearBytes(c.baseNonce[:])
	subtleext.ClearBytes(c.nonceBuf[:])
	subtleext.ClearBytes(c.exporterSecret)
	c.exporterSecret = nil
	c.cipherAEAD = nil
	c.stdSender = nil
	c.stdRecipient = nil
	c.destroyed = true
}
