package authbox

import (
	"encoding/binary"
	"errors"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/policy"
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
	ephVK verificationKey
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
	closed bool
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

	or, err := args.recipSK.openHeader(args.res.EncOrSalt, cascade.HeaderParams{
		Header2:   args.hdr[:wire.StartHeaderSize],
		UserAAD:   args.aad,
		ChunkSize: csBuf[:],
		SenderVK:  args.senderVK.rawBytes,
	})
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

// NewReaderFrom reads a v3 authstream header, accepting direct and delegated streams.
func (sk *RecipientPrivateKey) NewReaderFrom(r io.Reader, sender *VerifyKey, aad []byte) (*StreamReader, error) {
	return sk.NewReaderFromWithConfig(r, sender, aad, ReaderConfig{})
}

// NewReaderFromWithConfig uses the mode bound to the stream header and enforces the
// optional maximum chunk size. The header binding is verified with the stream frames.
func (sk *RecipientPrivateKey) NewReaderFromWithConfig(r io.Reader, sender *VerifyKey, aad []byte, cfg ReaderConfig) (*StreamReader, error) {
	hdr, res, err := readAuthStreamHeader(r, sender, sk, cfg)
	if err != nil {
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

	spec := sk.suite.prof.Spec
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

func readAuthStreamHeader(r io.Reader, sender *VerifyKey, sk *RecipientPrivateKey, cfg ReaderConfig) ([]byte, wire.StreamHeaderResult, error) {
	if policy.IsNil(r) || (cfg.MaxChunkSize != 0 && !validChunkSize(cfg.MaxChunkSize)) {
		return nil, wire.StreamHeaderResult{}, pqc.ErrInvalidInput
	}
	if err := validateOpenKeys(sender, sk); err != nil {
		return nil, wire.StreamHeaderResult{}, err
	}
	if err := sk.receiveSupport(sender, pqc.OpNewReader).Reason; err != nil {
		return nil, wire.StreamHeaderResult{}, err
	}
	hdr, res, err := boxaead.ReadValidatedStreamHeaderModes(r, sk.suite.prof.Spec, pqc.ModeStream, pqc.ModeStreamDelegate)
	if err != nil {
		return nil, wire.StreamHeaderResult{}, err
	}
	if cfg.MaxChunkSize != 0 && int64(res.ChunkSize) > int64(cfg.MaxChunkSize) {
		return nil, wire.StreamHeaderResult{}, pqc.ErrInvalidInput
	}
	return hdr, res, nil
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
	if sr.closed {
		return 0, pqc.ErrClosed
	}
	if len(p) == 0 {
		return 0, nil
	}
	return sr.readLocked(p)
}

// +checklocks:sr.mu
func (sr *StreamReader) readLocked(p []byte) (int, error) {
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

// Complete reports whether the signed Final frame and input boundary were verified.
func (sr *StreamReader) Complete() bool {
	if sr == nil {
		return false
	}
	sr.mu.Lock()
	defer sr.mu.Unlock()
	return sr.sm.FinalSeen
}

// VerifyEnd discards remaining plaintext and verifies the Final frame and boundary.
func (sr *StreamReader) VerifyEnd() error {
	if sr == nil {
		return pqc.ErrInvalidInput
	}
	sr.mu.Lock()
	defer sr.mu.Unlock()
	if sr.state == nil {
		return pqc.ErrInvalidInput
	}
	if sr.closed || sr.err != nil {
		return sr.resultLocked()
	}
	for !sr.sm.FinalSeen {
		subtleext.ClearBytes(sr.pending)
		sr.pending = nil
		if err := sr.fillNextLocked(); err != nil {
			sr.failLocked(err)
			return err
		}
	}
	sr.cleanupLocked()
	return nil
}

// Close releases stream state without reading from the source and reports the
// verification result observed so far. It does not close the underlying reader.
func (sr *StreamReader) Close() error {
	if sr == nil {
		return pqc.ErrInvalidInput
	}
	sr.mu.Lock()
	defer sr.mu.Unlock()
	if !sr.closed {
		sr.closed = true
		sr.sm = closeAuthStream(sr.sm)
		sr.cleanupLocked()
	}
	return sr.resultLocked()
}

// Abort releases stream state without requiring successful verification.
func (sr *StreamReader) Abort() error {
	_ = sr.Close()
	return nil
}

// +checklocks:sr.mu
func (sr *StreamReader) resultLocked() error {
	if sr.err != nil {
		return sr.err
	}
	if checkStreamEOF(sr.sm, false) == errCodeTruncated {
		return pqc.ErrStreamIncomplete
	}
	return nil
}

// +checklocks:sr.mu
func (sr *StreamReader) failLocked(err error) {
	sr.err = err
	sr.sm = closeAuthStream(sr.sm)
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
	// Delegation must use the suite's exact signature algorithm.
	ephPKBytes, sigDeleg, ok := parseDelegatePayload(inner, spec.SigAlgID, spec.SigPKSize, spec.SigSize)
	if !ok {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	ephVK, err := sig.importPublicKey(ephPKBytes)
	if err != nil {
		sr.sm, _, _ = stepDelegateFrame(sr.sm, true, false)
		return pqc.ErrOpenFailed
	}
	delegDigest := computeDelegateDigest(delegateDigestInput{
		chain0: sr.chain, hFinal: sr.hFinal, pkHash: sr.pkHash,
		senderVK: sr.senderVK.rawBytes, ephAlgID: spec.SigAlgID, ephPK: ephPKBytes,
	})
	defer subtleext.ClearBytes(delegDigest[:])
	vErr := sig.verify(sr.senderVK.raw, delegDigest[:], sigDeleg, domAuthStreamDelegateSig)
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
	if wantPKSize < 0 || wantSigSize < 0 || len(inner) < 10 {
		return nil, nil, false
	}
	off := 6 + wantPKSize
	if off < 6 || off > len(inner)-4 || len(inner)-off-4 != wantSigSize {
		return nil, nil, false
	}
	ephAlgID, algOK := wire.DecodeU16BE(inner)
	if !algOK || pqc.SigAlgID(ephAlgID) != wantAlgID {
		return nil, nil, false
	}
	return splitDelegateBody(inner, off, wantPKSize, wantSigSize)
}

func splitDelegateBody(inner []byte, off, wantPKSize, wantSigSize int) (ephPK, sigDeleg []byte, ok bool) {
	if len(inner) < 10 || off < 6 || off > len(inner)-4 {
		return nil, nil, false
	}
	pkLen := int(binary.BigEndian.Uint32(inner[2:6]))
	sigLen := int(binary.BigEndian.Uint32(inner[off : off+4]))
	if pkLen != wantPKSize || sigLen != wantSigSize {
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
	subtleext.ClearBytes(inner[:len(inner)-len(pt)])
	sr.pending = pt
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
	return sr.senderVK.suite.sig.verify(vk, digest, sig, domAuthStreamChunkSig)
}
