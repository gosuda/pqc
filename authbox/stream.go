package authbox

import (
	"crypto/rand"
	"encoding/binary"
	"errors"
	"io"
	"math"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/sign/mldsa"
)

const (
	// DefaultStreamChunkSize is the default 512 KiB plaintext chunk size for authstream.
	DefaultStreamChunkSize = 512 * 1024

	domAuthStreamExpKey      = "gosuda.pqc.authstream.key.v1"
	domAuthStreamInit        = "gosuda.pqc.authstream.v1.init"
	domAuthStreamDelegate    = "gosuda.pqc.authstream.v1.delegate"
	domAuthStreamDelegateSig = "gosuda.pqc.authstream.v1.delegate.sig"
	domAuthStreamChunkMsg    = "gosuda.pqc.authstream.v1.chunk.msg"
	domAuthStreamChunkSig    = "gosuda.pqc.authstream.v1.chunk.sig"
	domAuthStreamChain       = "gosuda.pqc.authstream.v1.chain"
)

// StreamOptions configures chunk sizing and ephemeral delegate signing for authstream.
type StreamOptions struct {
	// ChunkSize sets the maximum plaintext chunk length (64 KiB..1 MiB, default 512 KiB).
	ChunkSize int
	// EphemeralDelegate signs a security-level-matched ephemeral ML-DSA key in a Delegate frame (0x03).
	EphemeralDelegate bool
}

func resolveAuthStreamChunkSize(opts *StreamOptions) (uint32, error) {
	if opts == nil || opts.ChunkSize == 0 {
		return DefaultStreamChunkSize, nil
	}
	if opts.ChunkSize < wire.MinAuthStreamChunkSize || opts.ChunkSize > wire.MaxChunkSize {
		return 0, pqc.ErrInvalidInput
	}
	return toUint32Len(opts.ChunkSize)
}

func ephemeralMLDSAParams(spec pqc.SuiteSpec) (algID uint16, params mldsa.Parameters, err error) {
	switch spec.SigAlgID {
	case pqc.SigIDMLDSA65, pqc.SigIDMLDSA65Ed25519:
		return pqc.SigIDMLDSA65, mldsa.MLDSA65(), nil
	case pqc.SigIDMLDSA87, pqc.SigIDMLDSA87Ed448:
		return pqc.SigIDMLDSA87, mldsa.MLDSA87(), nil
	default:
		return 0, mldsa.Parameters{}, pqc.ErrUnsupportedSuite
	}
}

func maxAuthFramePayload(spec pqc.SuiteSpec, chunkSize uint32, ephDelegate bool) uint32 {
	maxSig := spec.SigSize
	delegTotal := 0
	if ephDelegate {
		if _, p, err := ephemeralMLDSAParams(spec); err == nil {
			if p.SignatureSize() > maxSig {
				maxSig = p.SignatureSize()
			}
			delegTotal = 2 + 4 + p.PublicKeySize() + 4 + spec.SigSize
		}
	}
	dataTotal := max(int(chunkSize)+maxSig+4, delegTotal)
	v, _ := toUint32Len(dataTotal)
	return v
}

func computeStreamChain0(streamHeader []byte, senderID, recipID [64]byte, userAAD []byte) [64]byte {
	aadHash := keccak.SumSHA3512(userAAD)
	h := keccak.NewSHA3512()
	h.Write([]byte(domAuthStreamInit))
	h.Write(streamHeader)
	h.Write(senderID[:])
	h.Write(recipID[:])
	h.Write(aadHash[:])
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

func computeDelegateDigest(chain0 [64]byte, ephAlgID uint16, ephPK []byte) [64]byte {
	var algBuf [2]byte
	binary.BigEndian.PutUint16(algBuf[:], ephAlgID)
	h := keccak.NewSHA3512()
	h.Write([]byte(domAuthStreamDelegate))
	h.Write(chain0[:])
	h.Write(algBuf[:])
	h.Write(ephPK)
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

func advanceChainDelegate(chain0, delegDigest [64]byte, sigDeleg []byte) [64]byte {
	h := keccak.NewSHA3512()
	h.Write([]byte(domAuthStreamChain))
	h.Write(chain0[:])
	h.Write(delegDigest[:])
	h.Write(sigDeleg)
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

func computeChunkDigest(chain [64]byte, chunkSeq uint64, frameType uint8, plaintext []byte) [64]byte {
	ptHash := keccak.SumSHA3512(plaintext)
	var seqBuf [8]byte
	binary.BigEndian.PutUint64(seqBuf[:], chunkSeq)
	var ftBuf [1]byte
	ftBuf[0] = frameType
	h := keccak.NewSHA3512()
	h.Write([]byte(domAuthStreamChunkMsg))
	h.Write(chain[:])
	h.Write(seqBuf[:])
	h.Write(ftBuf[:])
	h.Write(ptHash[:])
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	subtleext.ClearBytes(ptHash[:])
	return out
}

func advanceChainChunk(chain [64]byte, sig []byte) [64]byte {
	h := keccak.NewSHA3512()
	h.Write([]byte(domAuthStreamChain))
	h.Write(chain[:])
	h.Write(sig)
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

// StreamWriter signs and encrypts a chained-chunk authenticated stream (KindAuthStream = 0x06).
type StreamWriter struct {
	w         io.Writer
	senderSK  *SigningKey
	ephSK     *mldsa.PrivateKey
	state     *boxaead.StreamState
	chain     [64]byte
	chunkSeq  uint64
	chunkSize int
	buf       []byte
	closed    bool
	err       error
}

// NewStreamWriter writes the authstream header to w using default StreamOptions.
func NewStreamWriter(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey, aad []byte) (*StreamWriter, error) {
	return (&StreamOptions{}).NewWriter(w, senderSK, recipPK, aad)
}

// NewWriter writes the authstream header (and Delegate frame if enabled) to w using o.
func (o *StreamOptions) NewWriter(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey, aad []byte) (*StreamWriter, error) {
	chunkSize, useDeleg, err := o.validateWriterArgs(w, senderSK, recipPK)
	if err != nil {
		return nil, err
	}
	return initAuthStreamWriter(w, senderSK, recipPK, streamInitOpts{aad: aad, chunkSize: chunkSize, useDeleg: useDeleg})
}

func (o *StreamOptions) validateWriterArgs(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey) (uint32, bool, error) {
	if err := validateWriterKeys(w, senderSK, recipPK); err != nil {
		return 0, false, err
	}
	chunkSize, err := resolveAuthStreamChunkSize(o)
	if err != nil {
		return 0, false, err
	}
	useDeleg := o != nil && o.EphemeralDelegate
	if useDeleg {
		if _, _, err := ephemeralMLDSAParams(recipPK.suite.spec); err != nil {
			return 0, false, err
		}
	}
	return chunkSize, useDeleg, nil
}

func validateWriterKeys(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey) error {
	if w == nil {
		return pqc.ErrInvalidInput
	}
	if err := senderSK.checkAlive(); err != nil {
		return err
	}
	if recipPK == nil || !recipPK.suite.valid() || recipPK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if senderSK.suite.spec.ID != recipPK.suite.spec.ID {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

type streamInitOpts struct {
	aad       []byte
	chunkSize uint32
	useDeleg  bool
}

func initAuthStreamWriter(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey, cfg streamInitOpts) (*StreamWriter, error) {
	hdr, streamKey, err := buildAuthStreamHeader(senderSK.vk.senderID, recipPK, cfg)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey)

	spec := recipPK.suite.spec
	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey,
		UserAAD:         cfg.aad,
		MaxFramePayload: maxAuthFramePayload(spec, cfg.chunkSize, cfg.useDeleg),
	})
	if err != nil {
		return nil, err
	}
	if err := boxaead.WriteFull(w, hdr); err != nil {
		st.Destroy()
		return nil, err
	}
	sw := &StreamWriter{
		w:         w,
		senderSK:  senderSK,
		state:     st,
		chain:     computeStreamChain0(hdr, senderSK.vk.senderID, recipPK.recipID, cfg.aad),
		chunkSize: int(cfg.chunkSize),
		buf:       make([]byte, 0, cfg.chunkSize),
	}
	if cfg.useDeleg {
		if err := sw.emitDelegateFrame(spec); err != nil {
			sw.destroyState()
			return nil, err
		}
	}
	return sw, nil
}

func buildAuthStreamHeader(senderID [64]byte, recipPK *RecipientPublicKey, cfg streamInitOpts) (hdr, streamKey []byte, err error) {
	spec := recipPK.suite.spec
	flags := spec.RequiredFlags
	if cfg.useDeleg {
		flags |= pqc.FlagEphemeralDelegate
	}
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthStream,
		SuiteID: spec.ID,
		Flags:   flags,
	})
	info := buildAuthHPKEInfo(fh, senderID, recipPK.recipID)
	enc, sender, err := hpke.NewSender(recipPK.raw, recipPK.suite.kdf, hpke.ExportOnly(), info)
	if err != nil {
		return nil, nil, err
	}
	defer sender.Destroy()

	streamKey, err = sender.Export(domAuthStreamExpKey, boxaead.SymKeySize)
	if err != nil {
		return nil, nil, err
	}
	hdr = make([]byte, wire.FixedHeaderSize+len(enc)+4)
	copy(hdr[:wire.FixedHeaderSize], fh[:])
	copy(hdr[wire.FixedHeaderSize:wire.FixedHeaderSize+len(enc)], enc)
	binary.BigEndian.PutUint32(hdr[wire.FixedHeaderSize+len(enc):], cfg.chunkSize)
	return hdr, streamKey, nil
}

func (sw *StreamWriter) emitDelegateFrame(spec pqc.SuiteSpec) error {
	ephAlgID, params, err := ephemeralMLDSAParams(spec)
	if err != nil {
		return err
	}
	ephSK, err := mldsa.GenerateKey(params)
	if err != nil {
		return err
	}
	ephPKBytes := ephSK.PublicKey().Bytes()
	delegDigest := computeDelegateDigest(sw.chain, ephAlgID, ephPKBytes)
	sigDeleg, err := sw.senderSK.signWithContext(domAuthStreamDelegateSig, delegDigest[:])
	if err != nil {
		ephSK.Destroy()
		return err
	}
	defer subtleext.ClearBytes(sigDeleg)
	if len(sigDeleg) != spec.SigSize {
		ephSK.Destroy()
		return pqc.ErrInvalidSignature
	}
	payload, err := encodeDelegatePayload(ephAlgID, ephPKBytes, sigDeleg)
	if err != nil {
		ephSK.Destroy()
		return err
	}
	if err := sw.state.WriteFrame(sw.w, boxaead.FrameDelegate, payload); err != nil {
		ephSK.Destroy()
		return err
	}
	sw.chain = advanceChainDelegate(sw.chain, delegDigest, sigDeleg)
	sw.ephSK = ephSK
	return nil
}

func encodeDelegatePayload(ephAlgID uint16, ephPKBytes, sigDeleg []byte) ([]byte, error) {
	pkLen, err := toUint32Len(len(ephPKBytes))
	if err != nil {
		return nil, err
	}
	sigLen, err := toUint32Len(len(sigDeleg))
	if err != nil {
		return nil, err
	}
	payload := make([]byte, 2+4+len(ephPKBytes)+4+len(sigDeleg))
	binary.BigEndian.PutUint16(payload[0:2], ephAlgID)
	binary.BigEndian.PutUint32(payload[2:6], pkLen)
	copy(payload[6:6+len(ephPKBytes)], ephPKBytes)
	off := 6 + len(ephPKBytes)
	binary.BigEndian.PutUint32(payload[off:off+4], sigLen)
	copy(payload[off+4:], sigDeleg)
	return payload, nil
}

func (sw *StreamWriter) expectedWriterSigSize() int {
	if sw.ephSK != nil {
		return sw.ephSK.Parameters().SignatureSize()
	}
	return sw.senderSK.suite.spec.SigSize
}

func (sw *StreamWriter) signChunk(digest []byte) ([]byte, error) {
	if sw.ephSK != nil {
		return sw.ephSK.Sign(rand.Reader, digest, &pqc.SignOptions{Context: domAuthStreamChunkSig})
	}
	return sw.senderSK.signWithContext(domAuthStreamChunkSig, digest)
}

func (sw *StreamWriter) emitSignedChunk(frameType uint8, pt []byte) error {
	if sw.chunkSeq == math.MaxUint64 {
		return pqc.ErrMessageTooLarge
	}
	digest := computeChunkDigest(sw.chain, sw.chunkSeq, frameType, pt)
	sig, err := sw.signChunk(digest[:])
	subtleext.ClearBytes(digest[:])
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(sig)
	if len(sig) != sw.expectedWriterSigSize() {
		return pqc.ErrInvalidSignature
	}
	inner, err := packSigPayload(sig, pt)
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(inner)
	if err := sw.state.WriteFrame(sw.w, frameType, inner); err != nil {
		return err
	}
	sw.chain = advanceChainChunk(sw.chain, sig)
	sw.chunkSeq++
	return nil
}

func (sw *StreamWriter) fail(err error) error {
	sw.err = err
	sw.closed = true
	sw.destroyState()
	return err
}

// Write buffers plaintext and emits signed Data frames whenever full chunks accumulate.
func (sw *StreamWriter) Write(p []byte) (int, error) {
	if sw == nil || sw.state == nil {
		return 0, pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return 0, sw.err
	}
	if sw.closed {
		return 0, pqc.ErrInvalidInput
	}
	written := 0
	for len(p) > 0 {
		if len(sw.buf) == sw.chunkSize {
			if err := sw.emitSignedChunk(boxaead.FrameData, sw.buf); err != nil {
				return written, sw.fail(err)
			}
			subtleext.ClearBytes(sw.buf)
			sw.buf = sw.buf[:0]
		}
		space := sw.chunkSize - len(sw.buf)
		take := min(space, len(p))
		sw.buf = append(sw.buf, p[:take]...)
		p = p[take:]
		written += take
	}
	return written, nil
}

// Rekey flushes buffered plaintext and rotates the symmetric stream epoch key without altering chunkSeq.
func (sw *StreamWriter) Rekey() error {
	if sw == nil || sw.state == nil {
		return pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return sw.err
	}
	if sw.closed {
		return pqc.ErrInvalidInput
	}
	if len(sw.buf) > 0 {
		if err := sw.emitSignedChunk(boxaead.FrameData, sw.buf); err != nil {
			return sw.fail(err)
		}
		subtleext.ClearBytes(sw.buf)
		sw.buf = sw.buf[:0]
	}
	if err := sw.state.WriteFrame(sw.w, boxaead.FrameRekey, nil); err != nil {
		return sw.fail(err)
	}
	return nil
}

// Close emits the signed Final frame and wipes ephemeral keys and stream state.
func (sw *StreamWriter) Close() error {
	if sw == nil || sw.state == nil {
		return pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return sw.err
	}
	if sw.closed {
		return nil
	}
	sw.closed = true
	err := sw.emitSignedChunk(boxaead.FrameFinal, sw.buf)
	sw.destroyState()
	if err != nil {
		sw.err = err
	}
	return err
}

func (sw *StreamWriter) destroyState() {
	subtleext.ClearBytes(sw.buf)
	sw.buf = nil
	subtleext.ClearBytes(sw.chain[:])
	if sw.ephSK != nil {
		sw.ephSK.Destroy()
		sw.ephSK = nil
	}
	if sw.state != nil {
		sw.state.Destroy()
	}
}

// StreamReader verifies and decrypts a chained-chunk authstream using the Gobra-verified state machine.
type StreamReader struct {
	r         io.Reader
	senderVK  *VerifyKey
	ephVK     *mldsa.PublicKey
	state     *boxaead.StreamState
	sm        AuthStreamState
	chain     [64]byte
	chunkSize uint32
	pending   []byte
	err       error
}

// NewStreamReader reads and validates the authstream header from r.
func NewStreamReader(r io.Reader, senderVK *VerifyKey, recipSK *RecipientPrivateKey, aad []byte) (*StreamReader, error) {
	if err := validateAuthStreamReaderArgs(r, senderVK, recipSK); err != nil {
		return nil, err
	}
	spec := recipSK.suite.spec
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.KindAuthStream, spec)
	if err != nil {
		return nil, err
	}
	var fh [wire.FixedHeaderSize]byte
	copy(fh[:], hdr[:wire.FixedHeaderSize])
	info := buildAuthHPKEInfo(fh, senderVK.senderID, recipSK.pub.recipID)
	streamKey, err := recipSK.deriveExportKey(res.EncOrSalt, info, domAuthStreamExpKey)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey)

	useDeleg := res.Header.Flags&pqc.FlagEphemeralDelegate != 0
	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey,
		UserAAD:         aad,
		MaxFramePayload: maxAuthFramePayload(spec, res.ChunkSize, useDeleg),
	})
	if err != nil {
		return nil, err
	}
	return &StreamReader{
		r:         r,
		senderVK:  senderVK,
		state:     st,
		sm:        initAuthStreamState(useDeleg),
		chain:     computeStreamChain0(hdr, senderVK.senderID, recipSK.pub.recipID, aad),
		chunkSize: res.ChunkSize,
	}, nil
}

func validateAuthStreamReaderArgs(r io.Reader, senderVK *VerifyKey, recipSK *RecipientPrivateKey) error {
	if r == nil {
		return pqc.ErrInvalidInput
	}
	if senderVK == nil || !senderVK.suite.valid() || senderVK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if err := recipSK.checkAlive(); err != nil {
		return err
	}
	if senderVK.suite.spec.ID != recipSK.suite.spec.ID {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// Read authenticates AEAD and chunk signatures before copying decrypted plaintext into p.
func (sr *StreamReader) Read(p []byte) (int, error) {
	if sr == nil || sr.state == nil {
		return 0, pqc.ErrInvalidInput
	}
	if sr.err != nil {
		return 0, sr.err
	}
	if len(sr.pending) == 0 {
		if sr.sm.FinalSeen {
			return 0, io.EOF
		}
		if err := sr.fillNext(); err != nil {
			sr.fail(err)
			return 0, err
		}
	}
	n := copy(p, sr.pending)
	subtleext.ClearBytes(sr.pending[:n])
	sr.pending = sr.pending[n:]
	if len(sr.pending) == 0 && sr.sm.FinalSeen {
		sr.pending = nil
		sr.cleanup()
		return n, io.EOF
	}
	return n, nil
}

// Close wipes buffered plaintext, chain state, and stream keys early. Repeated calls are idempotent.
func (sr *StreamReader) Close() error {
	if sr == nil {
		return nil
	}
	sr.sm.Closed = true
	sr.cleanup()
	if sr.err == nil {
		sr.err = pqc.ErrInvalidInput
	}
	return nil
}

func (sr *StreamReader) fail(err error) {
	sr.err = err
	sr.sm.Closed = true
	sr.cleanup()
}

func (sr *StreamReader) cleanup() {
	subtleext.ClearBytes(sr.pending)
	sr.pending = nil
	subtleext.ClearBytes(sr.chain[:])
	if sr.state != nil {
		sr.state.Destroy()
	}
}

func (sr *StreamReader) fillNext() error {
	for {
		ft, inner, err := sr.state.ReadFrame(sr.r, true)
		if err != nil {
			return sr.mapFrameReadError(ft, err)
		}
		done, err := sr.dispatchFrame(ft, inner)
		if err != nil || done {
			return err
		}
	}
}

func (sr *StreamReader) mapFrameReadError(ft uint8, err error) error {
	if errors.Is(err, pqc.ErrTruncatedStream) && checkStreamEOF(sr.sm, false) == errCodeTruncated {
		return pqc.ErrTruncatedStream
	}
	if errors.Is(err, pqc.ErrTrailingData) {
		return pqc.ErrTrailingData
	}
	sr.sm, _, _, _ = stepDataOrFinalFrame(sr.sm, ft, false, false)
	if errors.Is(err, pqc.ErrOpenFailed) {
		return pqc.ErrOpenFailed
	}
	return err
}

func (sr *StreamReader) dispatchFrame(ft uint8, inner []byte) (done bool, err error) {
	switch ft {
	case boxaead.FrameDelegate:
		return false, sr.handleDelegate(inner)
	case boxaead.FrameRekey:
		var ok bool
		sr.sm, ok = stepRekeyFrame(sr.sm, true)
		if !ok {
			return false, pqc.ErrOpenFailed
		}
		return false, nil
	case boxaead.FrameData, boxaead.FrameFinal:
		return true, sr.handleDataOrFinal(ft, inner)
	default:
		subtleext.ClearBytes(inner)
		return false, pqc.ErrOpenFailed
	}
}

func (sr *StreamReader) handleDelegate(inner []byte) error {
	defer subtleext.ClearBytes(inner)
	if !canVerifyDelegateFrame(sr.sm, true) {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	wantAlgID, params, err := ephemeralMLDSAParams(sr.senderVK.suite.spec)
	if err != nil {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	ephPKBytes, sigDeleg, ok := parseDelegatePayload(inner, wantAlgID, params.PublicKeySize(), sr.senderVK.suite.spec.SigSize)
	if !ok {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	ephVK, err := mldsa.NewPublicKey(params, ephPKBytes)
	if err != nil {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	delegDigest := computeDelegateDigest(sr.chain, wantAlgID, ephPKBytes)
	vErr := sr.senderVK.suite.sig.Verify(sr.senderVK.raw, delegDigest[:], sigDeleg, &pqc.SignOptions{Context: domAuthStreamDelegateSig})
	var callV, stepOK bool
	sr.sm, callV, stepOK = stepDelegateFrame(sr.sm, true, vErr == nil)
	if !callV || !stepOK {
		return pqc.ErrOpenFailed
	}
	sr.chain = advanceChainDelegate(sr.chain, delegDigest, sigDeleg)
	sr.ephVK = ephVK
	return nil
}

func parseDelegatePayload(inner []byte, wantAlgID uint16, wantPKSize, wantSigSize int) (ephPK, sigDeleg []byte, ok bool) {
	if len(inner) != 2+4+wantPKSize+4+wantSigSize {
		return nil, nil, false
	}
	if binary.BigEndian.Uint16(inner[0:2]) != wantAlgID {
		return nil, nil, false
	}
	pkLen := int(binary.BigEndian.Uint32(inner[2:6]))
	if pkLen != wantPKSize {
		return nil, nil, false
	}
	off := 6 + pkLen
	sigLen := int(binary.BigEndian.Uint32(inner[off : off+4]))
	if sigLen != wantSigSize {
		return nil, nil, false
	}
	return inner[6:off], inner[off+4:], true
}

func (sr *StreamReader) handleDataOrFinal(ft uint8, inner []byte) error {
	if !canVerifyDataOrFinalFrame(sr.sm, ft, true) {
		subtleext.ClearBytes(inner)
		sr.sm, _, _, _ = stepDataOrFinalFrame(sr.sm, ft, true, false)
		return pqc.ErrOpenFailed
	}
	sig, pt, ok := sr.splitSignedChunk(ft, inner)
	if !ok {
		subtleext.ClearBytes(inner)
		sr.sm, _, _, _ = stepDataOrFinalFrame(sr.sm, ft, true, false)
		return pqc.ErrOpenFailed
	}
	digest := computeChunkDigest(sr.chain, sr.sm.ChunkSeq, ft, pt)
	vErr := sr.verifyChunk(digest[:], sig)
	subtleext.ClearBytes(digest[:])

	var callV, emit, stepOK bool
	sr.sm, callV, emit, stepOK = stepDataOrFinalFrame(sr.sm, ft, true, vErr == nil)
	if !callV || !stepOK || !emit {
		subtleext.ClearBytes(inner)
		return pqc.ErrOpenFailed
	}
	sr.chain = advanceChainChunk(sr.chain, sig)
	out := make([]byte, len(pt))
	copy(out, pt)
	subtleext.ClearBytes(inner)
	sr.pending = out
	return nil
}

func (sr *StreamReader) splitSignedChunk(ft uint8, inner []byte) (sig, pt []byte, ok bool) {
	wantSigSize := sr.expectedChunkSigSize()
	if len(inner) < 4 {
		return nil, nil, false
	}
	sigLen := int(binary.BigEndian.Uint32(inner[0:4]))
	if sigLen != wantSigSize || len(inner) < 4+sigLen {
		return nil, nil, false
	}
	sig = inner[4 : 4+sigLen]
	pt = inner[4+sigLen:]
	if uint64(len(pt)) > uint64(sr.chunkSize) || (ft == boxaead.FrameData && len(pt) == 0) {
		return nil, nil, false
	}
	return sig, pt, true
}

func (sr *StreamReader) expectedChunkSigSize() int {
	if sr.ephVK != nil {
		return sr.ephVK.Parameters().SignatureSize()
	}
	return sr.senderVK.suite.spec.SigSize
}

func (sr *StreamReader) verifyChunk(digest, sig []byte) error {
	if sr.ephVK != nil {
		return mldsa.Verify(sr.ephVK, digest, sig, &pqc.SignOptions{Context: domAuthStreamChunkSig})
	}
	return sr.senderVK.suite.sig.Verify(sr.senderVK.raw, digest, sig, &pqc.SignOptions{Context: domAuthStreamChunkSig})
}
