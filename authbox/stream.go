package authbox

import (
	"crypto"
	"crypto/fips140"
	"encoding/binary"
	"io"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// DefaultChunkSize is the default 512 KiB plaintext chunk size for authstream.
const DefaultChunkSize = 512 * 1024

type streamConfig struct {
	chunkSize         int
	hasChunkSize      bool
	ephemeralDelegate bool
}

type resolvedAuthStreamConfig struct {
	chunkSize    uint32
	hasChunkSize bool
	useDeleg     bool
}

// StreamOption configures optional parameters for authbox OAE2 STREAM writers and readers.
type StreamOption func(*streamConfig) error

// WithChunkSize sets the plaintext chunk length in bytes (64 KiB..1 MiB, default 512 KiB)
// for writers. When passed to NewReaderFrom, it enforces an upper cap on the stream header's
// chunk size and rejects headers exceeding n with pqc.ErrInvalidInput.
func WithChunkSize(n int) StreamOption {
	return func(cfg *streamConfig) error {
		if n < wire.MinAuthStreamChunkSize || n > wire.MaxChunkSize {
			return pqc.ErrInvalidInput
		}
		cfg.chunkSize = n
		cfg.hasChunkSize = true
		return nil
	}
}

// WithEphemeralDelegate enables ModeStreamDelegate (0x2) on writers, signing a suite-matched
// ephemeral signing key in an initial Delegate frame (0x03) so per-chunk signing does not touch
// the long-term SigningKey after initialization. When passed to NewReaderFrom, it requires the
// stream header to use ModeStreamDelegate and rejects non-delegated streams with pqc.ErrInvalidInput.
func WithEphemeralDelegate() StreamOption {
	return func(cfg *streamConfig) error {
		cfg.ephemeralDelegate = true
		return nil
	}
}

func resolveAuthStreamConfig(opts ...StreamOption) (resolvedAuthStreamConfig, error) {
	cfg := streamConfig{chunkSize: DefaultChunkSize}
	for _, opt := range opts {
		if opt == nil {
			continue
		}
		if err := opt(&cfg); err != nil {
			return resolvedAuthStreamConfig{}, err
		}
	}
	if cfg.chunkSize < wire.MinAuthStreamChunkSize || cfg.chunkSize > wire.MaxChunkSize {
		return resolvedAuthStreamConfig{}, pqc.ErrInvalidInput
	}
	cs, err := toUint32Len(cfg.chunkSize)
	if err != nil {
		return resolvedAuthStreamConfig{}, err
	}
	return resolvedAuthStreamConfig{
		chunkSize:    cs,
		hasChunkSize: cfg.hasChunkSize,
		useDeleg:     cfg.ephemeralDelegate,
	}, nil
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

// NewWriterTo writes the v3 authstream header (and Delegate frame if WithEphemeralDelegate is set) to w.
func (sk *SigningKey) NewWriterTo(w io.Writer, recip *RecipientPublicKey, aad []byte, opts ...StreamOption) (*StreamWriter, error) {
	if err := validateWriterKeys(w, sk, recip); err != nil {
		return nil, err
	}
	cfg, err := resolveAuthStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	return initAuthStreamWriter(w, sk, recip, streamInitOpts{
		aad:       aad,
		chunkSize: cfg.chunkSize,
		useDeleg:  cfg.useDeleg,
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
	if ephSK == nil {
		return pqc.ErrInvalidKey
	}
	defer func(sk crypto.Signer) {
		if retErr != nil && sig.destroyPrivateKey != nil {
			sig.destroyPrivateKey(sk)
		}
	}(ephSK)

	ephPKBytes, err := sig.publicKeyBytes(ephSK.Public())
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

// +checklocks:sw.mu
func (sw *StreamWriter) checkWritableLocked() error {
	if sw.state == nil {
		return pqc.ErrInvalidInput
	}
	if sw.err != nil {
		return sw.err
	}
	if sw.closed {
		return pqc.ErrInvalidInput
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
