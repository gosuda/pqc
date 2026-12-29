package authbox

import (
	"crypto"
	"encoding/binary"
	"errors"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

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
	chain [64]byte
	// +checklocks:mu
	chunkSize uint32
	// +checklocks:mu
	pending []byte
	// +checklocks:mu
	err error
}

type authStreamOpenArgs struct {
	senderVK *VerifyKey
	recipSK  *RecipientPrivateKey
	hdr      []byte
	res      wire.StreamHeaderResult
	aad      []byte
}

func openAuthStreamHeader(args authStreamOpenArgs) (hFinal [32]byte, streamKey [48]byte, err error) {
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], args.res.ChunkSize)

	args.recipSK.mu.RLock()
	if args.recipSK.destroyed {
		args.recipSK.mu.RUnlock()
		return [32]byte{}, [48]byte{}, pqc.ErrKeyDestroyed
	}
	if args.recipSK.raw == nil {
		args.recipSK.mu.RUnlock()
		return [32]byte{}, [48]byte{}, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(args.recipSK.raw, args.res.EncOrSalt, cascade.HeaderParams{
		Header2:   args.hdr[:wire.StartHeaderSize],
		UserAAD:   args.aad,
		ChunkSize: csBuf[:],
		SenderVK:  args.senderVK.rawBytes,
	})
	args.recipSK.mu.RUnlock()
	if err != nil {
		return [32]byte{}, [48]byte{}, err
	}
	hFinal = or.TranscriptHash
	rootKey, noncePrefix := or.State.DeriveStreamRoot()
	or.Destroy()

	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	return hFinal, streamKey, nil
}

func checkAuthStreamReaderHeaderOpts(cfg resolvedAuthStreamConfig, res wire.StreamHeaderResult) error {
	if cfg.useDeleg && res.Header.Mode != pqc.ModeStreamDelegate {
		return pqc.ErrInvalidInput
	}
	if cfg.hasChunkSize && res.ChunkSize > cfg.chunkSize {
		return pqc.ErrInvalidInput
	}
	return nil
}

// NewReaderFrom reads and validates a v2 authstream header (ModeStream = 0x1 or ModeStreamDelegate = 0x2) from r.
// If WithChunkSize(n) is supplied, headers advertising a chunk size above n are rejected with pqc.ErrInvalidInput.
// If WithEphemeralDelegate() is supplied, non-delegated headers (ModeStream) are rejected with pqc.ErrInvalidInput.
func (sk *RecipientPrivateKey) NewReaderFrom(r io.Reader, sender *VerifyKey, aad []byte, opts ...StreamOption) (*StreamReader, error) {
	cfg, err := resolveAuthStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	if err := validateAuthStreamReaderArgs(r, sender, sk); err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	hdr, res, err := boxaead.ReadValidatedStreamHeaderModes(r, spec, pqc.ModeStream, pqc.ModeStreamDelegate)
	if err != nil {
		return nil, err
	}
	if err := checkAuthStreamReaderHeaderOpts(cfg, res); err != nil {
		return nil, err
	}
	hFinal, streamKey, err := openAuthStreamHeader(authStreamOpenArgs{
		senderVK: sender,
		recipSK:  sk,
		hdr:      hdr,
		res:      res,
		aad:      aad,
	})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey[:])

	useDeleg := res.Header.Mode == pqc.ModeStreamDelegate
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
		senderVK:  sender,
		state:     st,
		sm:        initAuthStreamState(useDeleg),
		hFinal:    hFinal,
		pkHash:    sk.pub.raw.PKHash,
		chain:     computeStreamChain0(hFinal, sk.pub.raw.PKHash, sender.rawBytes, aad),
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

// Destroy wipes buffered plaintext, chain state, and stream keys early. Repeated calls are idempotent.
func (sr *StreamReader) Destroy() {
	_ = sr.Close()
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
		ft, inner, err := sr.state.ReadFrame(sr.r, sr.sm.ExpectDelegate)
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
	delegDigest := computeDelegateDigest(delegateDigestInput{
		chain0: sr.chain, hFinal: sr.hFinal, pkHash: sr.pkHash,
		senderVK: sr.senderVK.rawBytes, ephAlgID: spec.SigAlgID, ephPK: ephPKBytes,
	})
	defer subtleext.ClearBytes(delegDigest[:])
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
