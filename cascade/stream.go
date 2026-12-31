package cascade

import (
	"encoding/binary"
	"errors"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

const maxConsecutiveControlFrames = 64

type streamConfig struct {
	chunkSize       int
	chunkSizeSet    bool
	maxFrameSize    int
	maxFrameSizeSet bool
}

// StreamOption configures optional parameters for Session.NewWriter and Session.NewReader.
type StreamOption func(*streamConfig) error

// WithChunkSize sets the maximum plaintext chunk length emitted per FrameData frame
// (1 KiB..1 MiB on AEGIS suites, capped at 64 KiB on AES-256-GCM suites; default 64 KiB).
func WithChunkSize(n int) StreamOption {
	return func(cfg *streamConfig) error {
		if n < minStreamFrameSize || n > maxDatagramAEGIS {
			return pqc.ErrInvalidInput
		}
		cfg.chunkSize = n
		cfg.chunkSizeSet = true
		return nil
	}
}

// WithMaxFrameSize sets the maximum plaintext frame length accepted by StreamReader
// (1 KiB..1 MiB on AEGIS suites, non-overridably capped at 64 KiB on AES-256-GCM suites; default 64 KiB).
func WithMaxFrameSize(n int) StreamOption {
	return func(cfg *streamConfig) error {
		if n < minStreamFrameSize || n > maxDatagramAEGIS {
			return pqc.ErrInvalidInput
		}
		cfg.maxFrameSize = n
		cfg.maxFrameSizeSet = true
		return nil
	}
}

func resolveStreamOptions(s Suite, opts []StreamOption) (chunkSize, maxFrameSize int, err error) {
	cfg := streamConfig{
		chunkSize:    defaultStreamFrameSize,
		maxFrameSize: defaultStreamFrameSize,
	}
	for _, opt := range opts {
		if opt == nil {
			continue
		}
		if err := opt(&cfg); err != nil {
			return 0, 0, err
		}
	}
	limit := s.maxStreamFrameSize()
	if cfg.chunkSize < minStreamFrameSize || cfg.chunkSize > limit {
		return 0, 0, pqc.ErrInvalidInput
	}
	if cfg.maxFrameSize < minStreamFrameSize || cfg.maxFrameSize > limit {
		return 0, 0, pqc.ErrInvalidInput
	}
	return cfg.chunkSize, cfg.maxFrameSize, nil
}

func (s *Session) acquireStreamRole(isWriter bool) error {
	if s == nil || !s.initialized {
		return pqc.ErrInvalidKey
	}
	s.recvMu.Lock()
	s.sendMu.Lock()
	s.metaMu.Lock()
	defer s.metaMu.Unlock()
	defer s.sendMu.Unlock()
	defer s.recvMu.Unlock()
	if s.destroyed {
		return pqc.ErrKeyDestroyed
	}
	step := stepAcquireStreamRoleCore(s.recv.core, isWriter)
	if !step.Accepted {
		return pqc.ErrInvalidInput
	}
	s.recv.core = step.Next
	s.mode = modeCoreStream
	s.modeAtomic.Store(uint32(modeCoreStream))
	return nil
}

// StreamWriter encrypts a byte stream over a CascadePQS v3 Session in OAE2 stream mode.
type StreamWriter struct {
	s         *Session // zeroize:borrowed
	w         io.Writer
	aad       []byte // zeroize:public
	chunkSize int
}

// NewWriter locks s into stream mode (if unbound) and returns the unique StreamWriter for s.
// Rejects a second writer or a session already locked to datagram mode with pqc.ErrInvalidInput.
func (s *Session) NewWriter(w io.Writer, aad []byte, opts ...StreamOption) (*StreamWriter, error) {
	if w == nil {
		return nil, pqc.ErrInvalidInput
	}
	if s == nil || !s.initialized {
		return nil, pqc.ErrInvalidKey
	}
	chunkSize, _, err := resolveStreamOptions(s.suite, opts)
	if err != nil {
		return nil, err
	}
	if err := s.acquireStreamRole(true); err != nil {
		return nil, err
	}
	return &StreamWriter{
		s:         s,
		w:         w,
		aad:       append([]byte(nil), aad...),
		chunkSize: chunkSize,
	}, nil
}

// Write encrypts p into one or more authenticated FrameData frames (each <= chunkSize)
// and writes them to the underlying writer.
func (sw *StreamWriter) Write(p []byte) (int, error) {
	if sw == nil || sw.s == nil {
		return 0, pqc.ErrInvalidInput
	}
	sw.s.sendMu.Lock()
	defer sw.s.sendMu.Unlock()
	if sw.s.destroyedAtomic.Load() {
		return 0, pqc.ErrKeyDestroyed
	}
	if sw.s.send.streamCore.Closed {
		return 0, pqc.ErrInvalidInput
	}
	if sw.s.send.failed || sw.s.send.streamCore.Failed {
		return 0, pqc.ErrKeyDestroyed
	}
	written := 0
	for len(p) > 0 {
		n := min(len(p), sw.chunkSize)
		if err := sw.writeFrameLocked(frameCoreData, p[:n]); err != nil {
			return written, err
		}
		written += n
		p = p[n:]
	}
	return written, nil
}

// Rekey emits an in-band FrameRekey advancing the segment chain and jumping seq to
// (curSeg+1) << 18. Calling Rekey repeatedly without intervening data is an idempotent no-op.
func (sw *StreamWriter) Rekey() error {
	if sw == nil || sw.s == nil {
		return pqc.ErrInvalidInput
	}
	sw.s.sendMu.Lock()
	defer sw.s.sendMu.Unlock()
	if sw.s.destroyedAtomic.Load() {
		return pqc.ErrKeyDestroyed
	}
	if sw.s.send.streamCore.Closed {
		return pqc.ErrInvalidInput
	}
	if sw.s.send.failed || sw.s.send.streamCore.Failed {
		return pqc.ErrKeyDestroyed
	}
	if sw.s.send.streamCore.LastWasRekey {
		return nil
	}
	return sw.writeFrameLocked(frameCoreRekey, nil)
}

// Close emits the authenticated FrameClose sentinel and wipes outgoing stream key state.
// Repeated calls after a successful Close are idempotent.
func (sw *StreamWriter) Close() error {
	if sw == nil || sw.s == nil {
		return pqc.ErrInvalidInput
	}
	sw.s.sendMu.Lock()
	defer sw.s.sendMu.Unlock()
	if sw.s.destroyedAtomic.Load() {
		return pqc.ErrKeyDestroyed
	}
	if sw.s.send.streamCore.Closed {
		return nil
	}
	if sw.s.send.failed || sw.s.send.streamCore.Failed {
		return pqc.ErrKeyDestroyed
	}
	err := sw.writeFrameLocked(frameCoreClose, nil)
	sw.s.send.destroy()
	return err
}

// Destroy aborts the outgoing stream without emitting FrameClose and wipes outgoing key material.
//
//go:noinline
func (sw *StreamWriter) Destroy() {
	if sw == nil || sw.s == nil {
		return
	}
	sw.s.sendMu.Lock()
	sw.s.send.destroy()
	sw.s.sendMu.Unlock()
}

// +checklocks:sw.s.sendMu
func (sw *StreamWriter) writeFrameLocked(frameType uint8, payload []byte) error {
	st := sw.s.send.streamCore
	step := stepStreamSendFrameCore(st, frameType, true)
	if !step.Accepted {
		sw.s.send.streamCore = step.Next
		if step.ZeroizeSecrets {
			sw.s.send.destroy()
		}
		if step.ErrCode == errPQSOverflow {
			return pqc.ErrMessageTooLarge
		}
		return pqc.ErrInvalidInput
	}
	if step.NoOp {
		return nil
	}
	ct, err := sw.sealStreamFrameLocked(step.AssignedSeq, frameType, payload)
	if err != nil {
		sw.s.send.streamCore = stepStreamSendFrameCore(st, frameType, false).Next
		sw.s.send.destroy()
		return err
	}
	if err := writeFull(sw.w, ct); err != nil {
		sw.s.send.streamCore = stepStreamSendFrameCore(st, frameType, false).Next
		sw.s.send.destroy()
		return err
	}
	sw.s.send.streamCore = step.Next
	if step.AdvanceSegChain {
		if err := sw.s.send.ensureSegment(sw.s.suite, step.Next.CurSeg); err != nil {
			sw.s.send.destroy()
			return err
		}
	}
	return nil
}

// +checklocks:sw.s.sendMu
func (sw *StreamWriter) sealStreamFrameLocked(seq uint64, frameType uint8, payload []byte) ([]byte, error) {
	inner := make([]byte, 1+len(payload))
	inner[0] = frameType
	copy(inner[1:], payload)
	defer subtleext.ClearBytes(inner)

	aad := buildStreamAAD(seq, sw.aad)
	ctLen := len(inner) + sw.s.suite.trTagSize()
	out := make([]byte, 4, 4+ctLen)
	binary.BigEndian.PutUint32(out[:4], uint32(ctLen)) //nolint:gosec // ctLen <= 1 MiB + 33
	return sw.s.send.seg.seal(out, inner, aad, seq%segSizeCore)
}

// StreamReader authenticates and decrypts an OAE2 stream from a CascadePQS v3 Session.
type StreamReader struct {
	s            *Session // zeroize:borrowed
	r            io.Reader
	aad          []byte // zeroize:public
	maxFrameSize int
	buf          []byte
	bufOff       int
	frameEOF     bool
	closedLocal  bool
}

// NewReader locks s into stream mode (if unbound) and returns the unique StreamReader for s.
// Rejects a second reader or a session already locked to datagram mode with pqc.ErrInvalidInput.
func (s *Session) NewReader(r io.Reader, aad []byte, opts ...StreamOption) (*StreamReader, error) {
	if r == nil {
		return nil, pqc.ErrInvalidInput
	}
	if s == nil || !s.initialized {
		return nil, pqc.ErrInvalidKey
	}
	_, maxFrameSize, err := resolveStreamOptions(s.suite, opts)
	if err != nil {
		return nil, err
	}
	if err := s.acquireStreamRole(false); err != nil {
		return nil, err
	}
	return &StreamReader{
		s:            s,
		r:            r,
		aad:          append([]byte(nil), aad...),
		maxFrameSize: maxFrameSize,
	}, nil
}

// Read authenticates stream frames and copies decrypted plaintext into p.
// Returns io.EOF only upon authenticating FrameClose; premature EOF returns pqc.ErrTruncatedStream.
// Calling Read after local Close or Destroy returns pqc.ErrKeyDestroyed.
func (sr *StreamReader) Read(p []byte) (int, error) {
	if sr == nil || sr.s == nil {
		return 0, pqc.ErrInvalidInput
	}
	sr.s.recvMu.Lock()
	defer sr.s.recvMu.Unlock()
	return sr.readLocked(p)
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) readLocked(p []byte) (int, error) {
	if sr.closedLocal || sr.s.destroyedAtomic.Load() {
		return 0, pqc.ErrKeyDestroyed
	}
	if sr.bufOff < len(sr.buf) {
		return sr.drainBufLocked(p), nil
	}
	if sr.frameEOF {
		return 0, io.EOF
	}
	if sr.s.recv.streamCore.Failed {
		return 0, pqc.ErrKeyDestroyed
	}
	if len(p) == 0 {
		return 0, nil
	}
	return sr.readNextDataLocked(p)
}

// Close wipes buffered plaintext and destroys incoming stream key state. Repeated calls are idempotent.
//
//go:noinline
func (sr *StreamReader) Close() error {
	if sr == nil || sr.s == nil {
		return nil
	}
	sr.s.recvMu.Lock()
	sr.wipeBufLocked()
	sr.s.recv.destroy()
	sr.closedLocal = true
	sr.s.recvMu.Unlock()
	return nil
}

// Destroy wipes buffered plaintext and destroys incoming stream key state. Repeated calls are idempotent.
//
//go:noinline
func (sr *StreamReader) Destroy() {
	_ = sr.Close()
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) wipeBufLocked() {
	if cap(sr.buf) > 0 {
		subtleext.ClearBytes(sr.buf[:cap(sr.buf)])
	}
	sr.buf = nil
	sr.bufOff = 0
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) drainBufLocked(p []byte) int {
	n := copy(p, sr.buf[sr.bufOff:])
	subtleext.ClearBytes(sr.buf[sr.bufOff : sr.bufOff+n])
	sr.bufOff += n
	if sr.bufOff >= len(sr.buf) {
		sr.wipeBufLocked()
	}
	return n
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) readNextDataLocked(p []byte) (int, error) {
	controlFrames := 0
	for {
		pt, err := sr.readAndOpenFrameLocked()
		if err != nil {
			return 0, err
		}
		if len(pt) < 1 {
			subtleext.ClearBytes(pt)
			sr.failStreamLocked()
			return 0, pqc.ErrOpenFailed
		}
		frameType := pt[0]
		payload := pt[1:]
		done, n, err := sr.processStreamFrameLocked(p, frameType, payload)
		subtleext.ClearBytes(pt)
		if done || err != nil {
			return n, err
		}
		controlFrames++
		if controlFrames > maxConsecutiveControlFrames {
			sr.failStreamLocked()
			return 0, pqc.ErrOpenFailed
		}
	}
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) failStreamLocked() {
	sr.wipeBufLocked()
	sr.s.recv.streamCore.Failed = true
	sr.s.recv.destroy()
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) readAndOpenFrameLocked() ([]byte, error) {
	ctBuf, err := sr.readFrameCiphertextLocked()
	if err != nil {
		return nil, err
	}
	seq := sr.s.recv.streamCore.NextSeq
	aad := buildStreamAAD(seq, sr.aad)
	pt, err := sr.s.recv.curSlot.curSeg.open(nil, ctBuf, aad, seq%segSizeCore)
	if err != nil {
		sr.s.recv.streamCore = stepStreamRecvFrameCore(sr.s.recv.streamCore, frameCoreData, false).Next
		sr.failStreamLocked()
		return nil, pqc.ErrOpenFailed
	}
	return pt, nil
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) readFrameCiphertextLocked() ([]byte, error) {
	var lenBuf [4]byte
	if err := sr.readFullOrFailLocked(lenBuf[:]); err != nil {
		return nil, err
	}
	ctLen := binary.BigEndian.Uint32(lenBuf[:])
	minCT := uint32(1 + sr.s.suite.trTagSize())                   //nolint:gosec // constant <= 33
	maxCT := uint32(1 + sr.maxFrameSize + sr.s.suite.trTagSize()) //nolint:gosec // <= 1 MiB + 33
	if ctLen < minCT || ctLen > maxCT {
		sr.failStreamLocked()
		return nil, pqc.ErrOpenFailed
	}
	ctBuf := make([]byte, ctLen)
	if err := sr.readFullOrFailLocked(ctBuf); err != nil {
		return nil, err
	}
	return ctBuf, nil
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) readFullOrFailLocked(buf []byte) error {
	if _, err := io.ReadFull(sr.r, buf); err != nil {
		sr.failStreamLocked()
		if errors.Is(err, io.EOF) || errors.Is(err, io.ErrUnexpectedEOF) {
			return pqc.ErrTruncatedStream
		}
		return err
	}
	return nil
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) processStreamFrameLocked(p []byte, frameType uint8, payload []byte) (done bool, n int, err error) {
	if (frameType == frameCoreRekey || frameType == frameCoreClose) && len(payload) != 0 {
		sr.failStreamLocked()
		return true, 0, pqc.ErrOpenFailed
	}
	step := stepStreamRecvFrameCore(sr.s.recv.streamCore, frameType, true)
	sr.s.recv.streamCore = step.Next
	if !step.Accepted {
		sr.failStreamLocked()
		if step.ErrCode == errPQSOverflow {
			return true, 0, pqc.ErrMessageTooLarge
		}
		return true, 0, pqc.ErrOpenFailed
	}
	if step.PeerJustConfirmed {
		sr.s.markPeerConfirmed()
	}
	if step.AdvanceSegChain {
		if err := sr.s.recv.curSlot.advanceStreamSeg(sr.s.suite, step.Next.CurSeg); err != nil {
			sr.failStreamLocked()
			return true, 0, err
		}
	}
	return sr.handleStreamPayloadLocked(p, frameType, payload)
}

// +checklocks:sr.s.recvMu
func (sr *StreamReader) handleStreamPayloadLocked(p []byte, frameType uint8, payload []byte) (bool, int, error) {
	switch frameType {
	case frameCoreRekey, frameCorePadding:
		return false, 0, nil
	case frameCoreClose:
		sr.wipeBufLocked()
		sr.s.recv.destroy()
		sr.frameEOF = true
		return true, 0, io.EOF
	default:
		if len(payload) == 0 {
			return false, 0, nil
		}
		n := copy(p, payload)
		if n < len(payload) {
			sr.buf = append([]byte(nil), payload[n:]...)
			sr.bufOff = 0
		}
		return true, n, nil
	}
}

func buildStreamAAD(seq uint64, streamAAD []byte) []byte {
	aad := make([]byte, 0, 12+8+len(streamAAD))
	var hdr [12]byte
	binary.BigEndian.PutUint64(hdr[4:12], seq)
	aad = append(aad, hdr[:]...)
	return appendLP64(aad, streamAAD)
}

func writeFull(w io.Writer, b []byte) error {
	for len(b) > 0 {
		n, err := w.Write(b)
		if n > 0 {
			b = b[n:]
		}
		if err != nil {
			return err
		}
		if n == 0 {
			return io.ErrShortWrite
		}
	}
	return nil
}
