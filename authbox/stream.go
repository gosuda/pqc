package authbox

import (
	"crypto"
	"encoding/binary"
	"errors"
	"io"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// DefaultChunkSize is the default 512 KiB plaintext chunk size for authstream.
	DefaultChunkSize = 512 * 1024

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
	// EphemeralDelegate signs a suite-matched ephemeral hybrid key in a Delegate frame (0x03).
	EphemeralDelegate bool
}

func resolveAuthStreamChunkSize(opts *StreamOptions) (uint32, error) {
	if opts == nil || opts.ChunkSize == 0 {
		return DefaultChunkSize, nil
	}
	if opts.ChunkSize < wire.MinAuthStreamChunkSize || opts.ChunkSize > wire.MaxChunkSize {
		return 0, pqc.ErrInvalidInput
	}
	return toUint32Len(opts.ChunkSize)
}

func maxAuthFramePayload(spec pqc.SuiteSpec, chunkSize uint32, ephDelegate bool) uint32 {
	delegTotal := 0
	if ephDelegate {
		delegTotal = 2 + 4 + spec.SigPKSize + 4 + spec.SigSize
	}
	dataTotal := max(int(chunkSize)+spec.SigSize+4, delegTotal)
	v, _ := toUint32Len(dataTotal)
	return v
}

func computeStreamChain0(hFinal, pkHash [32]byte, senderVK, userAAD []byte) [64]byte {
	aadHash := sumSHA3512(userAAD)
	h := newSHA3512()
	h.write([]byte(domAuthStreamInit))
	h.write(hFinal[:])
	h.write(pkHash[:])
	h.writeLP(senderVK)
	h.write(aadHash[:])
	var out [64]byte
	h.sum(&out)
	return out
}

func computeDelegateDigest(chain0 [64]byte, hFinal, pkHash [32]byte, senderVK []byte, ephAlgID pqc.SigAlgID, ephPK []byte) [64]byte {
	var algBuf [2]byte
	binary.BigEndian.PutUint16(algBuf[:], uint16(ephAlgID))
	h := newSHA3512()
	h.write([]byte(domAuthStreamDelegate))
	h.write(chain0[:])
	h.write(hFinal[:])
	h.write(pkHash[:])
	h.writeLP(senderVK)
	h.write(algBuf[:])
	h.writeLP(ephPK)
	var out [64]byte
	h.sum(&out)
	return out
}

func advanceChainDelegate(chain0, delegDigest [64]byte, sigDeleg []byte) [64]byte {
	h := newSHA3512()
	h.write([]byte(domAuthStreamChain))
	h.write(chain0[:])
	h.write(delegDigest[:])
	h.write(sigDeleg)
	var out [64]byte
	h.sum(&out)
	return out
}

func computeChunkDigest(chain [64]byte, chunkSeq uint64, frameType uint8, plaintext []byte) [64]byte {
	ptHash := sumSHA3512(plaintext)
	var seqBuf [8]byte
	binary.BigEndian.PutUint64(seqBuf[:], chunkSeq)
	var ftBuf [1]byte
	ftBuf[0] = frameType
	h := newSHA3512()
	h.write([]byte(domAuthStreamChunkMsg))
	h.write(chain[:])
	h.write(seqBuf[:])
	h.write(ftBuf[:])
	h.write(ptHash[:])
	var out [64]byte
	h.sum(&out)
	subtleext.ClearBytes(ptHash[:])
	return out
}

func advanceChainChunk(chain [64]byte, sig []byte) [64]byte {
	h := newSHA3512()
	h.write([]byte(domAuthStreamChain))
	h.write(chain[:])
	h.write(sig)
	var out [64]byte
	h.sum(&out)
	return out
}

func packStreamSigPayload(sig, plaintext []byte) ([]byte, error) {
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

// StreamWriter signs and encrypts a chained-chunk authenticated stream (KindAuthStream = 0x06).
type StreamWriter struct {
	mu sync.Mutex
	// +checklocks:mu
	w io.Writer
	// +checklocks:mu
	senderSK *SigningKey // zeroize:borrowed
	// +checklocks:mu
	ephSK crypto.Signer
	// +checklocks:mu
	state *boxaead.StreamState
	// +checklocks:mu
	hFinal [32]byte
	// +checklocks:mu
	pkHash [32]byte
	// +checklocks:mu
	chain [64]byte
	// +checklocks:mu
	chunkSeq  uint64
	chunkSize int
	// +checklocks:mu
	buf []byte
	// +checklocks:mu
	closed bool
	// +checklocks:mu
	err error
}

// NewStreamWriter writes the authstream header (and Delegate frame if enabled) to w.
func NewStreamWriter(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey, aad []byte, opts *StreamOptions) (*StreamWriter, error) {
	if err := validateWriterKeys(w, senderSK, recipPK); err != nil {
		return nil, err
	}
	chunkSize, err := resolveAuthStreamChunkSize(opts)
	if err != nil {
		return nil, err
	}
	useDeleg := opts != nil && opts.EphemeralDelegate
	return initAuthStreamWriter(w, senderSK, recipPK, streamInitOpts{
		aad:       aad,
		chunkSize: chunkSize,
		useDeleg:  useDeleg,
	})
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
	if senderSK.suite.prof.Spec.ID != recipPK.suite.prof.Spec.ID {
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
	spec := recipPK.suite.prof.Spec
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
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], cfg.chunkSize)

	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header9:   fh[:],
		UserAAD:   cfg.aad,
		ChunkSize: csBuf[:],
		SenderVK:  senderSK.vk.rawBytes,
	})
	if err != nil {
		return nil, err
	}
	hFinal := sr.TranscriptHash
	rootKey, noncePrefix := sr.State.DeriveStreamRoot()
	sr.Destroy()

	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	defer subtleext.ClearBytes(streamKey[:])

	hdr := make([]byte, wire.FixedHeaderSize+len(sr.Enc)+4)
	copy(hdr[:wire.FixedHeaderSize], fh[:])
	copy(hdr[wire.FixedHeaderSize:wire.FixedHeaderSize+len(sr.Enc)], sr.Enc)
	copy(hdr[wire.FixedHeaderSize+len(sr.Enc):], csBuf[:])

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey[:],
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
		hFinal:    hFinal,
		pkHash:    recipPK.raw.PKHash,
		chain:     computeStreamChain0(hFinal, recipPK.raw.PKHash, senderSK.vk.rawBytes, cfg.aad),
		chunkSize: int(cfg.chunkSize),
		buf:       make([]byte, 0, cfg.chunkSize),
	}
	if cfg.useDeleg {
		sw.mu.Lock()
		err := sw.emitDelegateFrameLocked(spec)
		if err != nil {
			sw.destroyStateLocked()
			sw.mu.Unlock()
			return nil, err
		}
		sw.mu.Unlock()
	}
	return sw, nil
}

// +checklocks:sw.mu
func (sw *StreamWriter) emitDelegateFrameLocked(spec pqc.SuiteSpec) error {
	sig := sw.senderSK.suite.sig
	ephSK, err := sig.generateKey()
	if err != nil {
		return err
	}
	ephPKBytes, err := sig.publicKeyBytes(ephSK.Public())
	if err != nil || len(ephPKBytes) != spec.SigPKSize {
		if sig.destroyPrivateKey != nil {
			sig.destroyPrivateKey(ephSK)
		}
		return pqc.ErrInvalidKey
	}
	delegDigest := computeDelegateDigest(sw.chain, sw.hFinal, sw.pkHash, sw.senderSK.vk.rawBytes, spec.SigAlgID, ephPKBytes)
	sigDeleg, err := sw.senderSK.signWithContext(domAuthStreamDelegateSig, delegDigest[:])
	if err != nil {
		if sig.destroyPrivateKey != nil {
			sig.destroyPrivateKey(ephSK)
		}
		return err
	}
	defer subtleext.ClearBytes(sigDeleg)
	if len(sigDeleg) != spec.SigSize {
		if sig.destroyPrivateKey != nil {
			sig.destroyPrivateKey(ephSK)
		}
		return pqc.ErrInvalidSignature
	}
	payload, err := encodeDelegatePayload(spec.SigAlgID, ephPKBytes, sigDeleg)
	if err != nil {
		if sig.destroyPrivateKey != nil {
			sig.destroyPrivateKey(ephSK)
		}
		return err
	}
	if err := sw.state.WriteFrame(sw.w, boxaead.FrameDelegate, payload); err != nil {
		if sig.destroyPrivateKey != nil {
			sig.destroyPrivateKey(ephSK)
		}
		return err
	}
	sw.chain = advanceChainDelegate(sw.chain, delegDigest, sigDeleg)
	sw.ephSK = ephSK
	return nil
}

func encodeDelegatePayload(ephAlgID pqc.SigAlgID, ephPKBytes, sigDeleg []byte) ([]byte, error) {
	pkLen, err := toUint32Len(len(ephPKBytes))
	if err != nil {
		return nil, err
	}
	sigLen, err := toUint32Len(len(sigDeleg))
	if err != nil {
		return nil, err
	}
	payload := make([]byte, 2+4+len(ephPKBytes)+4+len(sigDeleg))
	binary.BigEndian.PutUint16(payload[0:2], uint16(ephAlgID))
	binary.BigEndian.PutUint32(payload[2:6], pkLen)
	copy(payload[6:6+len(ephPKBytes)], ephPKBytes)
	off := 6 + len(ephPKBytes)
	binary.BigEndian.PutUint32(payload[off:off+4], sigLen)
	copy(payload[off+4:], sigDeleg)
	return payload, nil
}

// +checklocks:sw.mu
func (sw *StreamWriter) signChunkLocked(digest []byte) ([]byte, error) {
	if sw.ephSK != nil {
		return sw.senderSK.suite.sig.sign(sw.ephSK, digest, &pqc.SignOptions{Context: domAuthStreamChunkSig})
	}
	return sw.senderSK.signWithContext(domAuthStreamChunkSig, digest)
}

// +checklocks:sw.mu
func (sw *StreamWriter) emitSignedChunkLocked(frameType uint8, pt []byte) error {
	if sw.chunkSeq == math.MaxUint64 {
		return pqc.ErrMessageTooLarge
	}
	digest := computeChunkDigest(sw.chain, sw.chunkSeq, frameType, pt)
	sig, err := sw.signChunkLocked(digest[:])
	subtleext.ClearBytes(digest[:])
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(sig)
	if len(sig) != sw.senderSK.suite.prof.Spec.SigSize {
		return pqc.ErrInvalidSignature
	}
	inner, err := packStreamSigPayload(sig, pt)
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

// +checklocks:sw.mu
func (sw *StreamWriter) failLocked(err error) error {
	sw.err = err
	sw.closed = true
	sw.destroyStateLocked()
	return err
}

// Write buffers plaintext and emits signed Data frames whenever full chunks accumulate.
func (sw *StreamWriter) Write(p []byte) (int, error) {
	if sw == nil {
		return 0, pqc.ErrInvalidInput
	}
	sw.mu.Lock()
	defer sw.mu.Unlock()
	if sw.state == nil {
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
			if err := sw.emitSignedChunkLocked(boxaead.FrameData, sw.buf); err != nil {
				return written, sw.failLocked(err)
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
	if sw == nil {
		return pqc.ErrInvalidInput
	}
	sw.mu.Lock()
	defer sw.mu.Unlock()
	if sw.state == nil {
		return pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return sw.err
	}
	if sw.closed {
		return pqc.ErrInvalidInput
	}
	if len(sw.buf) > 0 {
		if err := sw.emitSignedChunkLocked(boxaead.FrameData, sw.buf); err != nil {
			return sw.failLocked(err)
		}
		subtleext.ClearBytes(sw.buf)
		sw.buf = sw.buf[:0]
	}
	if err := sw.state.WriteFrame(sw.w, boxaead.FrameRekey, nil); err != nil {
		return sw.failLocked(err)
	}
	return nil
}

// Close emits the signed Final frame and wipes ephemeral keys and stream state.
func (sw *StreamWriter) Close() error {
	if sw == nil {
		return pqc.ErrInvalidInput
	}
	sw.mu.Lock()
	defer sw.mu.Unlock()
	if sw.state == nil {
		return pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return sw.err
	}
	if sw.closed {
		return nil
	}
	sw.closed = true
	err := sw.emitSignedChunkLocked(boxaead.FrameFinal, sw.buf)
	sw.destroyStateLocked()
	if err != nil {
		sw.err = err
	}
	return err
}

// Destroy aborts the stream without emitting FrameFinal and wipes all buffered plaintext,
// ephemeral signing keys, chain state, and stream keys.
func (sw *StreamWriter) Destroy() {
	if sw == nil {
		return
	}
	sw.mu.Lock()
	defer sw.mu.Unlock()
	sw.closed = true
	if sw.err == nil {
		sw.err = pqc.ErrInvalidInput
	}
	sw.destroyStateLocked()
}

// +checklocks:sw.mu
func (sw *StreamWriter) destroyStateLocked() {
	if cap(sw.buf) > 0 {
		subtleext.ClearBytes(sw.buf[:cap(sw.buf)])
	}
	sw.buf = nil
	subtleext.ClearBytes(sw.chain[:])
	subtleext.Clear32(&sw.hFinal)
	subtleext.Clear32(&sw.pkHash)
	if sw.ephSK != nil {
		if sw.senderSK != nil && sw.senderSK.suite.sig.destroyPrivateKey != nil {
			sw.senderSK.suite.sig.destroyPrivateKey(sw.ephSK) // zeroize:callback-destroy
		}
		sw.ephSK = nil
	}
	if sw.state != nil {
		sw.state.Destroy()
	}
}

// StreamReader verifies and decrypts a chained-chunk authstream using the Gobra-verified state machine.
type StreamReader struct {
	mu sync.Mutex
	// +checklocks:mu
	r io.Reader
	// +checklocks:mu
	senderVK *VerifyKey
	// +checklocks:mu
	ephVK crypto.PublicKey
	// +checklocks:mu
	state *boxaead.StreamState
	// +checklocks:mu
	sm authStreamState
	// +checklocks:mu
	hFinal [32]byte
	// +checklocks:mu
	pkHash [32]byte
	// +checklocks:mu
	chain     [64]byte
	chunkSize uint32
	// +checklocks:mu
	pending []byte
	// +checklocks:mu
	err error
}

// NewStreamReader reads and validates the authstream header from r.
func NewStreamReader(r io.Reader, senderVK *VerifyKey, recipSK *RecipientPrivateKey, aad []byte) (*StreamReader, error) {
	if err := validateAuthStreamReaderArgs(r, senderVK, recipSK); err != nil {
		return nil, err
	}
	spec := recipSK.suite.prof.Spec
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.KindAuthStream, spec)
	if err != nil {
		return nil, err
	}
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], res.ChunkSize)

	recipSK.mu.RLock()
	if recipSK.destroyed {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if recipSK.raw == nil {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(recipSK.raw, res.EncOrSalt, cascade.HeaderParams{
		Header9:   hdr[:wire.FixedHeaderSize],
		UserAAD:   aad,
		ChunkSize: csBuf[:],
		SenderVK:  senderVK.rawBytes,
	})
	recipSK.mu.RUnlock()
	if err != nil {
		return nil, err
	}
	hFinal := or.TranscriptHash
	rootKey, noncePrefix := or.State.DeriveStreamRoot()
	or.Destroy()

	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	defer subtleext.ClearBytes(streamKey[:])

	useDeleg := res.Header.Flags&pqc.FlagEphemeralDelegate != 0
	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey[:],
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
		hFinal:    hFinal,
		pkHash:    recipSK.pub.raw.PKHash,
		chain:     computeStreamChain0(hFinal, recipSK.pub.raw.PKHash, senderVK.rawBytes, aad),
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
	if senderVK.suite.prof.Spec.ID != recipSK.suite.prof.Spec.ID {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// Read authenticates AEAD and chunk signatures before copying decrypted plaintext into p.
func (sr *StreamReader) Read(p []byte) (int, error) {
	if sr == nil {
		return 0, pqc.ErrInvalidInput
	}
	sr.mu.Lock()
	defer sr.mu.Unlock()
	if sr.state == nil {
		return 0, pqc.ErrInvalidInput
	}
	if sr.err != nil {
		return 0, sr.err
	}
	if len(sr.pending) == 0 {
		if sr.sm.FinalSeen {
			return 0, io.EOF
		}
		if err := sr.fillNextLocked(); err != nil {
			sr.failLocked(err)
			return 0, err
		}
	}
	n := copy(p, sr.pending)
	subtleext.ClearBytes(sr.pending[:n])
	sr.pending = sr.pending[n:]
	if len(sr.pending) == 0 && sr.sm.FinalSeen {
		sr.pending = nil
		sr.cleanupLocked()
		return n, io.EOF
	}
	return n, nil
}

// Close wipes buffered plaintext, chain state, and stream keys early. Repeated calls are idempotent.
func (sr *StreamReader) Close() error {
	if sr == nil {
		return nil
	}
	sr.mu.Lock()
	defer sr.mu.Unlock()
	sr.sm.Closed = true
	sr.cleanupLocked()
	if sr.err == nil {
		sr.err = pqc.ErrInvalidInput
	}
	return nil
}

// +checklocks:sr.mu
func (sr *StreamReader) failLocked(err error) {
	sr.err = err
	sr.sm.Closed = true
	sr.cleanupLocked()
}

// +checklocks:sr.mu
func (sr *StreamReader) cleanupLocked() {
	if cap(sr.pending) > 0 {
		subtleext.ClearBytes(sr.pending[:cap(sr.pending)])
	}
	sr.pending = nil
	subtleext.ClearBytes(sr.chain[:])
	subtleext.Clear32(&sr.hFinal)
	subtleext.Clear32(&sr.pkHash)
	sr.ephVK = nil
	if sr.state != nil {
		sr.state.Destroy()
	}
}

// +checklocks:sr.mu
func (sr *StreamReader) fillNextLocked() error {
	for {
		ft, inner, err := sr.state.ReadFrame(sr.r, true)
		if err != nil {
			return sr.mapFrameReadErrorLocked(ft, err)
		}
		done, err := sr.dispatchFrameLocked(ft, inner)
		if err != nil || done {
			return err
		}
	}
}

// +checklocks:sr.mu
func (sr *StreamReader) mapFrameReadErrorLocked(ft uint8, err error) error {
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

// +checklocks:sr.mu
func (sr *StreamReader) dispatchFrameLocked(ft uint8, inner []byte) (done bool, err error) {
	switch ft {
	case boxaead.FrameDelegate:
		return false, sr.handleDelegateLocked(inner)
	case boxaead.FrameRekey:
		var ok bool
		sr.sm, ok = stepRekeyFrame(sr.sm, true)
		if !ok {
			return false, pqc.ErrOpenFailed
		}
		return false, nil
	case boxaead.FrameData, boxaead.FrameFinal:
		return true, sr.handleDataOrFinalLocked(ft, inner)
	default:
		subtleext.ClearBytes(inner)
		return false, pqc.ErrOpenFailed
	}
}

// +checklocks:sr.mu
func (sr *StreamReader) handleDelegateLocked(inner []byte) error {
	defer subtleext.ClearBytes(inner)
	if !canVerifyDelegateFrame(sr.sm, true) {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	spec := sr.senderVK.suite.prof.Spec
	sig := sr.senderVK.suite.sig
	// Enforce exact suite-level signature algorithm match (no downgrade from hybrid to pure ML-DSA).
	ephPKBytes, sigDeleg, ok := parseDelegatePayload(inner, spec.SigAlgID, spec.SigPKSize, spec.SigSize)
	if !ok {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	ephVK, err := sig.newPublicKey(ephPKBytes)
	if err != nil {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	delegDigest := computeDelegateDigest(sr.chain, sr.hFinal, sr.pkHash, sr.senderVK.rawBytes, spec.SigAlgID, ephPKBytes)
	vErr := sig.verify(sr.senderVK.raw, delegDigest[:], sigDeleg, &pqc.SignOptions{Context: domAuthStreamDelegateSig})
	var callV, stepOK bool
	sr.sm, callV, stepOK = stepDelegateFrame(sr.sm, true, vErr == nil)
	if !callV || !stepOK {
		return pqc.ErrOpenFailed
	}
	sr.chain = advanceChainDelegate(sr.chain, delegDigest, sigDeleg)
	sr.ephVK = ephVK
	return nil
}

func parseDelegatePayload(inner []byte, wantAlgID pqc.SigAlgID, wantPKSize, wantSigSize int) (ephPK, sigDeleg []byte, ok bool) {
	if len(inner) != 2+4+wantPKSize+4+wantSigSize {
		return nil, nil, false
	}
	if pqc.SigAlgID(binary.BigEndian.Uint16(inner[0:2])) != wantAlgID {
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

// +checklocks:sr.mu
func (sr *StreamReader) handleDataOrFinalLocked(ft uint8, inner []byte) error {
	if !canVerifyDataOrFinalFrame(sr.sm, ft, true) {
		subtleext.ClearBytes(inner)
		sr.sm, _, _, _ = stepDataOrFinalFrame(sr.sm, ft, true, false)
		return pqc.ErrOpenFailed
	}
	sig, pt, ok := sr.splitSignedChunkLocked(ft, inner)
	if !ok {
		subtleext.ClearBytes(inner)
		sr.sm, _, _, _ = stepDataOrFinalFrame(sr.sm, ft, true, false)
		return pqc.ErrOpenFailed
	}
	digest := computeChunkDigest(sr.chain, sr.sm.ChunkSeq, ft, pt)
	vErr := sr.verifyChunkLocked(digest[:], sig)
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

// +checklocks:sr.mu
func (sr *StreamReader) splitSignedChunkLocked(ft uint8, inner []byte) (sig, pt []byte, ok bool) {
	wantSigSize := sr.senderVK.suite.prof.Spec.SigSize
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

// +checklocks:sr.mu
func (sr *StreamReader) verifyChunkLocked(digest, sig []byte) error {
	vk := sr.senderVK.raw
	if sr.ephVK != nil {
		vk = sr.ephVK
	}
	return sr.senderVK.suite.sig.verify(vk, digest, sig, &pqc.SignOptions{Context: domAuthStreamChunkSig})
}
