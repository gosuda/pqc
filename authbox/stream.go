package authbox

import (
	"crypto/fips140"
	"encoding/binary"
	"io"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// DefaultChunkSize is the default 512 KiB plaintext chunk size for authstream.
const DefaultChunkSize = 512 * 1024

// WriterConfig controls the stream chunk length and optional sender delegation.
type WriterConfig struct {
	// ChunkSize is the plaintext chunk length in bytes (64 KiB..1 MiB).
	// Zero selects DefaultChunkSize.
	ChunkSize int

	// EphemeralDelegate certifies a suite-matched ephemeral key in the first
	// frame. The subsequent chunks do not need the long-term signing key.
	EphemeralDelegate bool
}

// ReaderConfig limits what the stream reader will accept.
type ReaderConfig struct {
	// MaxChunkSize rejects headers exceeding this many plaintext bytes per chunk.
	// Zero accepts any chunk size allowed by the suite.
	MaxChunkSize int
}

func validChunkSize(n int) bool {
	return n >= wire.MinAuthStreamChunkSize && n <= wire.MaxChunkSize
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

type delegateDigestInput struct {
	chain0   [64]byte
	hFinal   [32]byte
	pkHash   [32]byte
	senderVK []byte
	ephAlgID pqc.SigAlgID
	ephPK    []byte
}

func computeDelegateDigest(in delegateDigestInput) [64]byte {
	var algBuf [2]byte
	binary.BigEndian.PutUint16(algBuf[:], uint16(in.ephAlgID))
	h := newSHA3512()
	h.write([]byte(domAuthStreamDelegate))
	h.write(in.chain0[:])
	h.write(in.hFinal[:])
	h.write(in.pkHash[:])
	h.writeLP(in.senderVK)
	h.write(algBuf[:])
	h.writeLP(in.ephPK)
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
	var out [64]byte
	digest := func() {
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

// StreamWriter signs and encrypts a chained-chunk authenticated OAE2 stream
// (ModeStream = 0x1 or ModeStreamDelegate = 0x2).
type StreamWriter struct {
	mu sync.Mutex
	// +checklocks:mu
	w io.Writer
	// +checklocks:mu
	senderSK *SigningKey // zeroize:borrowed
	// +checklocks:mu
	ephSK signatureKey
	// +checklocks:mu
	state *boxaead.StreamState
	// +checklocks:mu
	hFinal [32]byte
	// +checklocks:mu
	pkHash [32]byte
	// +checklocks:mu
	chain [64]byte
	// +checklocks:mu
	chunkSeq uint64
	// +checklocks:mu
	chunkSize int
	// +checklocks:mu
	buf []byte
	// +checklocks:mu
	closed bool
	// +checklocks:mu
	err error
}

// NewWriterTo writes a v3 authstream header to w using the default configuration.
func (sk *SigningKey) NewWriterTo(w io.Writer, recip *RecipientPublicKey, aad []byte) (*StreamWriter, error) {
	return sk.NewWriterToWithConfig(w, recip, aad, WriterConfig{})
}

// NewWriterToWithConfig writes a v3 authstream header to w, followed by a
// Delegate frame if cfg.EphemeralDelegate is set.
func (sk *SigningKey) NewWriterToWithConfig(w io.Writer, recip *RecipientPublicKey, aad []byte, cfg WriterConfig) (*StreamWriter, error) {
	if err := validateWriterKeys(w, sk, recip); err != nil {
		return nil, err
	}
	chunkSize := cfg.ChunkSize
	if chunkSize == 0 {
		chunkSize = DefaultChunkSize
	}
	if !validChunkSize(chunkSize) {
		return nil, pqc.ErrInvalidInput
	}
	if err := sk.sendSupport(recip.suite, pqc.OpNewWriter).Reason; err != nil {
		return nil, err
	}
	if cfg.EphemeralDelegate {
		if err := sk.suite.sig.keySupport(pqc.OpGenerateKey).Reason; err != nil {
			return nil, err
		}
	}
	return initAuthStreamWriter(w, sk, recip, streamInitOpts{
		aad:       aad,
		chunkSize: uint32(chunkSize),
		useDeleg:  cfg.EphemeralDelegate,
	})
}

func validateWriterKeys(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey) error {
	if policy.IsNil(w) {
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

func sealAuthStreamHeader(senderSK *SigningKey, recipPK *RecipientPublicKey, cfg streamInitOpts) (hdr []byte, hFinal [32]byte, streamKey [48]byte, err error) {
	spec := recipPK.suite.prof.Spec
	mode := pqc.ModeStream
	if cfg.useDeleg {
		mode = pqc.ModeStreamDelegate
	}
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    mode,
		SuiteID: spec.ID,
	})
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], cfg.chunkSize)

	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header2:   sh[:],
		UserAAD:   cfg.aad,
		ChunkSize: csBuf[:],
		SenderVK:  senderSK.vk.rawBytes,
	})
	if err != nil {
		return nil, [32]byte{}, [48]byte{}, err
	}
	hFinal = sr.TranscriptHash
	rootKey, noncePrefix := sr.State.DeriveStreamRoot()
	enc := sr.Enc
	sr.Destroy()

	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])

	hdr = make([]byte, wire.StartHeaderSize+len(enc)+4)
	copy(hdr[:wire.StartHeaderSize], sh[:])
	copy(hdr[wire.StartHeaderSize:wire.StartHeaderSize+len(enc)], enc)
	copy(hdr[wire.StartHeaderSize+len(enc):], csBuf[:])
	return hdr, hFinal, streamKey, nil
}

func initAuthStreamWriter(w io.Writer, senderSK *SigningKey, recipPK *RecipientPublicKey, cfg streamInitOpts) (*StreamWriter, error) {
	spec := recipPK.suite.prof.Spec
	hdr, hFinal, streamKey, err := sealAuthStreamHeader(senderSK, recipPK, cfg)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey[:])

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
func (sw *StreamWriter) emitDelegateFrameLocked(spec pqc.SuiteSpec) (retErr error) {
	sig := sw.senderSK.suite.sig
	ephSK, err := sig.generateKey()
	if err != nil {
		return err
	}
	defer func(sk signatureKey) {
		if retErr != nil {
			destroySignatureKey(sk)
		}
	}(ephSK)

	ephPK, err := signaturePublicKey(ephSK)
	if err != nil {
		return err
	}
	ephPKBytes, err := ephPK.ExportRaw()
	if err != nil || len(ephPKBytes) != spec.SigPKSize {
		return pqc.ErrInvalidKey
	}
	delegDigest := computeDelegateDigest(delegateDigestInput{
		chain0: sw.chain, hFinal: sw.hFinal, pkHash: sw.pkHash,
		senderVK: sw.senderSK.vk.rawBytes, ephAlgID: spec.SigAlgID, ephPK: ephPKBytes,
	})
	defer subtleext.ClearBytes(delegDigest[:])
	sigDeleg, err := sw.senderSK.signWithContext(domAuthStreamDelegateSig, delegDigest[:])
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(sigDeleg)
	if len(sigDeleg) != spec.SigSize {
		return pqc.ErrInvalidSignature
	}
	payload, err := encodeDelegatePayload(spec.SigAlgID, ephPKBytes, sigDeleg)
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(payload)
	if err := sw.state.WriteFrame(sw.w, boxaead.FrameDelegate, payload); err != nil {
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
		return sw.senderSK.suite.sig.sign(sw.ephSK, digest, domAuthStreamChunkSig)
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

// +checklocks:sw.mu
func (sw *StreamWriter) checkWritableLocked() error {
	if sw.state == nil {
		return pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return sw.err
	}
	if sw.closed {
		return pqc.ErrClosed
	}
	return nil
}

// Write buffers plaintext and emits signed Data frames when more input follows a full chunk.
func (sw *StreamWriter) Write(p []byte) (int, error) {
	if sw == nil {
		return 0, pqc.ErrInvalidInput
	}
	sw.mu.Lock()
	defer sw.mu.Unlock()
	if err := sw.checkWritableLocked(); err != nil {
		return 0, err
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
	if err := sw.checkWritableLocked(); err != nil {
		return err
	}
	if len(sw.buf) == 0 && sw.state.LastWasRekey() {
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

// Abort wipes buffered plaintext and stream keys without writing a Final frame.
func (sw *StreamWriter) Abort() error {
	if sw == nil {
		return nil
	}
	sw.mu.Lock()
	defer sw.mu.Unlock()
	if !sw.closed {
		sw.failLocked(pqc.ErrClosed)
	}
	return nil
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
		sw.ephSK.Destroy() // zeroize:callback-destroy
		sw.ephSK = nil
	}
	if sw.state != nil {
		sw.state.Destroy()
	}
}
