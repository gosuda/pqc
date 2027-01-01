package boxaead

import (
	"crypto/fips140"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// STREAM frame types shared by secretbox, sealbox, and authbox streams.
const (
	FrameData     uint8 = 0x00
	FrameFinal    uint8 = 0x01
	FrameRekey    uint8 = 0x02
	FrameDelegate uint8 = 0x03

	frameHeaderSize      = 5 // PlaintextLen(4B BE) | FrameType(1B)
	aesGCMAutoRekeySeq   = coreAESGCMAutoRekey
	aesGCMAutoRekeyBytes = coreAESGCMAutoRekeyBytes
	maxNoncePrefixSize   = 23
	maxEmptyReads        = 100
)

// StreamConfig configures a new STREAM framing state.
type StreamConfig struct {
	AEADID          pqc.AEADID
	StreamHeader    []byte
	StreamKey       []byte
	UserAAD         []byte
	MaxFramePayload uint32
}

// StreamState tracks the epoch key, nonce prefix, sequence counter, epoch byte volume,
// reusable frame buffers, and AAD binding for STREAM framing.
type StreamState struct {
	aeadID          pqc.AEADID
	noncePrefixLen  int
	tagSize         int
	autoRekeyAt     uint64
	autoRekeyBytes  uint64
	key             [SymKeySize]byte
	noncePrefix     [maxNoncePrefixSize]byte
	epoch           uint64
	seq             uint64
	epochBytes      uint64
	firstFrameAAD   []byte
	frameBuf        []byte
	maxFramePayload uint32
	lastWasRekey    bool
	closed          bool
	stickyErr       error
}

// InitStreamState derives (key_0, nonce_prefix_0) from cfg.
func InitStreamState(cfg StreamConfig) (*StreamState, error) {
	core, supported, ok := initStreamCoreState(uint16(cfg.AEADID), cfg.MaxFramePayload)
	if !supported {
		return nil, pqc.ErrUnsupportedSuite
	}
	if err := CheckRuntimeSupport(cfg.AEADID); err != nil {
		return nil, err
	}
	if !ok {
		return nil, pqc.ErrInvalidInput
	}
	np := core.NoncePrefixLen
	var derived [SymKeySize + maxNoncePrefixSize]byte
	if fips140.Enabled() {
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write([]byte(domStreamInit))
		_, _ = xof.Write(cfg.StreamHeader)
		_, _ = xof.Write(cfg.StreamKey)
		_, _ = xof.Read(derived[:SymKeySize+np])
	} else {
		secretmem.Do(func() {
			xof := keccak.NewSHAKE256()
			xof.Write([]byte(domStreamInit))
			xof.Write(cfg.StreamHeader)
			xof.Write(cfg.StreamKey)
			xof.Read(derived[:SymKeySize+np])
			xof.Zeroize()
		})
	}

	st := &StreamState{
		aeadID:          cfg.AEADID,
		noncePrefixLen:  core.NoncePrefixLen,
		tagSize:         core.TagSize,
		autoRekeyAt:     core.AutoRekeyAt,
		autoRekeyBytes:  core.AutoRekeyBytes,
		maxFramePayload: core.MaxFramePayload,
	}
	copy(st.key[:], derived[:SymKeySize])
	copy(st.noncePrefix[:np], derived[SymKeySize:SymKeySize+np])
	subtleext.ClearBytes(derived[:])

	st.firstFrameAAD = make([]byte, 0, len(cfg.StreamHeader)+8+len(cfg.UserAAD))
	st.firstFrameAAD = append(st.firstFrameAAD, cfg.StreamHeader...)
	st.firstFrameAAD = wire.AppendLP64(st.firstFrameAAD, cfg.UserAAD)
	return st, nil
}

func (st *StreamState) coreState() streamCoreState {
	return streamCoreState{
		AEADID:          uint16(st.aeadID),
		NoncePrefixLen:  st.noncePrefixLen,
		TagSize:         st.tagSize,
		AutoRekeyAt:     st.autoRekeyAt,
		AutoRekeyBytes:  st.autoRekeyBytes,
		MaxFramePayload: st.maxFramePayload,
		Epoch:           st.epoch,
		Seq:             st.seq,
		EpochBytes:      st.epochBytes,
		LastWasRekey:    st.lastWasRekey,
		FinalSeen:       st.closed,
		Closed:          st.closed,
	}
}

// Destroy wipes key, nonce prefix, and reusable frame buffer memory from st and marks it closed.
func (st *StreamState) Destroy() {
	if st == nil {
		return
	}
	subtleext.Clear32(&st.key)
	subtleext.ClearBytes(st.noncePrefix[:])
	subtleext.ClearBytes(st.firstFrameAAD)
	st.firstFrameAAD = nil
	if cap(st.frameBuf) > 0 {
		subtleext.ClearBytes(st.frameBuf[:cap(st.frameBuf)])
	}
	st.frameBuf = nil
	st.closed = true
}

func (st *StreamState) poison(err error) error {
	if st.stickyErr == nil {
		st.stickyErr = err
	}
	st.Destroy()
	return err
}

// Epoch returns the current stream epoch.
func (st *StreamState) Epoch() uint64 { return st.epoch }

// Seq returns the current sequence number within the epoch.
func (st *StreamState) Seq() uint64 { return st.seq }

// EpochBytes returns the accumulated plaintext byte count within the current epoch.
func (st *StreamState) EpochBytes() uint64 { return st.epochBytes }

// NeedsAutoRekey reports whether the stream has reached the per-epoch frame or byte ceiling.
func (st *StreamState) NeedsAutoRekey() bool {
	return needsAutoRekeyCore(st.coreState())
}

// LastWasRekey reports whether the previous frame was a FrameRekey.
func (st *StreamState) LastWasRekey() bool { return st != nil && st.lastWasRekey }

func (st *StreamState) buildNonce(frameType uint8) ([32]byte, int, bool) {
	var nonce [32]byte
	nonceLen, ok := buildStreamNonceCore(&nonce, &st.noncePrefix, streamNonceParams{
		PrefixLen: st.noncePrefixLen,
		Seq:       st.seq,
		FrameType: frameType,
	})
	return nonce, nonceLen, ok
}

func (st *StreamState) buildFrameAAD(dst []byte, frameType uint8, ptLen uint32) ([]byte, error) {
	var hdr [coreFrameAADHeaderLen]byte
	if !buildStreamFrameAADHeaderCore(&hdr, streamAADParams{
		Epoch:     st.epoch,
		Seq:       st.seq,
		FrameType: frameType,
		PTLen:     ptLen,
	}) {
		return nil, pqc.ErrInvalidInput
	}
	dst = append(dst[:0], hdr[:]...)
	if st.epoch == 0 && st.seq == 0 && len(st.firstFrameAAD) > 0 {
		dst = append(dst, st.firstFrameAAD...)
	}
	return dst, nil
}

func (st *StreamState) advanceAfterFrame(frameType uint8, ptLen uint32) error {
	if st.epoch == 0 && st.seq == 0 && st.firstFrameAAD != nil {
		subtleext.ClearBytes(st.firstFrameAAD)
		st.firstFrameAAD = nil
	}
	if frameType == FrameRekey {
		return st.rotateKey()
	}
	next, _, destroyState, ok := stepStreamAfterFrameCore(st.coreState(), frameType, ptLen)
	if !ok {
		return st.poison(pqc.ErrMessageTooLarge)
	}
	st.epoch = next.Epoch
	st.seq = next.Seq
	st.epochBytes = next.EpochBytes
	st.lastWasRekey = next.LastWasRekey
	if destroyState {
		st.Destroy()
	}
	return nil
}

func (st *StreamState) rotateKey() error {
	oldEpoch, oldSeq := st.epoch, st.seq
	next, rotate, _, ok := stepStreamAfterFrameCore(st.coreState(), coreFrameRekey, 0)
	if !ok || !rotate {
		return st.poison(pqc.ErrMessageTooLarge)
	}
	st.rotateKeyMaterial(oldEpoch, oldSeq)
	st.epoch = next.Epoch
	st.seq = next.Seq
	st.epochBytes = next.EpochBytes
	st.lastWasRekey = next.LastWasRekey
	return nil
}

func (st *StreamState) rotateKeyMaterial(epoch, seq uint64) {
	var epochSeq [16]byte
	binary.BigEndian.PutUint64(epochSeq[0:8], epoch)
	binary.BigEndian.PutUint64(epochSeq[8:16], seq)

	var derived [SymKeySize + maxNoncePrefixSize]byte
	if fips140.Enabled() {
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write([]byte(domStreamRekey))
		_, _ = xof.Write(st.key[:])
		_, _ = xof.Write(st.noncePrefix[:st.noncePrefixLen])
		_, _ = xof.Write(epochSeq[:])
		_, _ = xof.Read(derived[:SymKeySize+st.noncePrefixLen])
	} else {
		secretmem.Do(func() {
			xof := keccak.NewSHAKE256()
			xof.Write([]byte(domStreamRekey))
			xof.Write(st.key[:])
			xof.Write(st.noncePrefix[:st.noncePrefixLen])
			xof.Write(epochSeq[:])
			xof.Read(derived[:SymKeySize+st.noncePrefixLen])
			xof.Zeroize()
		})
	}

	subtleext.Clear32(&st.key)
	subtleext.ClearBytes(st.noncePrefix[:])
	copy(st.key[:], derived[:SymKeySize])
	copy(st.noncePrefix[:st.noncePrefixLen], derived[SymKeySize:SymKeySize+st.noncePrefixLen])
	subtleext.ClearBytes(derived[:])
}

// WriteFrame encrypts and writes a single STREAM frame to w.
// Any seal or I/O error permanently poisons and destroys st so a nonce can never be reused.
func (st *StreamState) WriteFrame(w io.Writer, frameType uint8, payload []byte) error {
	if st == nil {
		return pqc.ErrInvalidInput
	}
	if st.stickyErr != nil {
		return st.stickyErr
	}
	if st.closed || w == nil {
		return pqc.ErrInvalidInput
	}
	if _, _, ok := validateWriteFrameCore(st.coreState(), frameType, len(payload)); !ok {
		return pqc.ErrInvalidInput
	}
	if frameType != FrameRekey && st.NeedsAutoRekey() {
		if err := st.writeFrameOnce(w, FrameRekey, nil); err != nil {
			return err
		}
	}
	return st.writeFrameOnce(w, frameType, payload)
}

func (st *StreamState) ensureFrameBuf(need int) {
	if cap(st.frameBuf) >= need {
		return
	}
	if cap(st.frameBuf) > 0 {
		subtleext.ClearBytes(st.frameBuf[:cap(st.frameBuf)])
	}
	st.frameBuf = make([]byte, 0, need)
}

func (st *StreamState) writeFrameOnce(w io.Writer, frameType uint8, payload []byte) error {
	if w == nil {
		return pqc.ErrInvalidInput
	}
	ptLen, wireTotal, ok := validateWriteFrameCore(st.coreState(), frameType, len(payload))
	if !ok {
		return pqc.ErrInvalidInput
	}
	nonceBuf, nonceLen, nonceOK := st.buildNonce(frameType)
	if !nonceOK {
		return st.poison(pqc.ErrInvalidInput)
	}
	nonce := nonceBuf[:nonceLen]
	var aadStack [64]byte
	aad, err := st.buildFrameAAD(aadStack[:0], frameType, ptLen)
	if err != nil {
		subtleext.Clear32(&nonceBuf)
		return st.poison(err)
	}

	st.ensureFrameBuf(wireTotal)
	wireBuf := st.frameBuf[:frameHeaderSize]
	var hdrBuf [coreFrameHeaderSize]byte
	if !encodeStreamFrameHeaderCore(&hdrBuf, ptLen, frameType) {
		subtleext.Clear32(&nonceBuf)
		return st.poison(pqc.ErrInvalidInput)
	}
	copy(wireBuf, hdrBuf[:])
	sealed, err := sealCore(Op{
		AEADID: st.aeadID,
		Key:    &st.key,
		Nonce:  nonce,
		AAD:    aad,
		ctxDom: domStreamCTX,
	}, wireBuf, payload)
	subtleext.Clear32(&nonceBuf)
	if err != nil {
		return st.poison(err)
	}
	st.frameBuf = sealed[:0]
	// Poison and wipe state immediately on any w.Write or short-write error so this nonce can NEVER be reused.
	n, err := w.Write(sealed)
	if err != nil {
		return st.poison(err)
	}
	if n != len(sealed) {
		return st.poison(io.ErrShortWrite)
	}
	return st.advanceAfterFrame(frameType, ptLen)
}

// ReadFrame reads, authenticates, and decrypts the next frame from r.
// If allowDelegate is false, FrameDelegate is rejected with ErrOpenFailed.
func (st *StreamState) ReadFrame(r io.Reader, allowDelegate bool) (frameType uint8, plaintext []byte, err error) {
	if st == nil || st.closed {
		return 0, nil, pqc.ErrOpenFailed
	}
	frameType, ptLen, ctLen, err := st.readAndCheckFrameHeader(r, allowDelegate)
	if err != nil {
		return 0, nil, st.poison(err)
	}
	st.ensureFrameBuf(ctLen)
	ctBuf := st.frameBuf[:ctLen]
	if _, err := io.ReadFull(r, ctBuf); err != nil {
		return 0, nil, st.poison(mapReadErr(err))
	}
	pt, err := st.openFrameBody(frameType, ptLen, ctBuf)
	if err != nil {
		return 0, nil, err
	}
	if frameType == FrameFinal {
		if err := CheckNoTrailingData(r); err != nil {
			subtleext.ClearBytes(pt)
			return 0, nil, st.poison(err)
		}
	}
	return frameType, pt, nil
}

func (st *StreamState) readAndCheckFrameHeader(r io.Reader, allowDelegate bool) (uint8, uint32, int, error) {
	var hdr [coreFrameHeaderSize]byte
	if _, err := io.ReadFull(r, hdr[:]); err != nil {
		return 0, 0, 0, mapReadErr(err)
	}
	parsed, ok := decodeStreamFrameHeaderCore(&hdr)
	if !ok {
		return 0, 0, 0, pqc.ErrOpenFailed
	}
	ctLen, ok := validateReadFrameHeaderCore(st.coreState(), parsed, allowDelegate)
	if !ok {
		return 0, 0, 0, pqc.ErrOpenFailed
	}
	return parsed.FrameType, parsed.PlaintextLen, ctLen, nil
}

func (st *StreamState) openFrameBody(frameType uint8, ptLen uint32, ctBuf []byte) ([]byte, error) {
	nonceBuf, nonceLen, nonceOK := st.buildNonce(frameType)
	if !nonceOK {
		return nil, st.poison(pqc.ErrOpenFailed)
	}
	nonce := nonceBuf[:nonceLen]
	var aadStack [64]byte
	aad, err := st.buildFrameAAD(aadStack[:0], frameType, ptLen)
	if err != nil {
		subtleext.Clear32(&nonceBuf)
		return nil, st.poison(pqc.ErrOpenFailed)
	}
	pt, err := openCore(Op{
		AEADID: st.aeadID,
		Key:    &st.key,
		Nonce:  nonce,
		AAD:    aad,
		ctxDom: domStreamCTX,
	}, nil, ctBuf)
	subtleext.Clear32(&nonceBuf)
	if err != nil {
		return nil, st.poison(pqc.ErrOpenFailed)
	}
	if err := st.advanceAfterFrame(frameType, ptLen); err != nil {
		subtleext.ClearBytes(pt)
		return nil, err
	}
	return pt, nil
}

func mapReadErr(err error) error {
	if errors.Is(err, io.EOF) || errors.Is(err, io.ErrUnexpectedEOF) {
		return pqc.ErrTruncatedStream
	}
	return err
}

// CheckNoTrailingData verifies that r yields 0 extra bytes after a Final frame.
func CheckNoTrailingData(r io.Reader) error {
	if r == nil {
		return pqc.ErrInvalidInput
	}
	var probe [1]byte
	for range maxEmptyReads {
		n, err := r.Read(probe[:])
		if n > 0 {
			return pqc.ErrTrailingData
		}
		if errors.Is(err, io.EOF) {
			return nil
		}
		if err != nil {
			return err
		}
	}
	return io.ErrNoProgress
}

// WriteFull writes all bytes in b to w, returning io.ErrShortWrite if fewer bytes are written.
func WriteFull(w io.Writer, b []byte) error {
	if w == nil {
		return pqc.ErrInvalidInput
	}
	n, err := w.Write(b)
	if err != nil {
		return err
	}
	if n != len(b) {
		return io.ErrShortWrite
	}
	return nil
}

// ReadValidatedStreamHeader reads the 2-byte StartHeader first so cross-suite headers
// reliably return ErrSuiteMismatch even when EncOrSalt sizes differ across suites.
func ReadValidatedStreamHeader(r io.Reader, expectedMode pqc.Mode, spec pqc.SuiteSpec) ([]byte, wire.StreamHeaderResult, error) {
	var sh [wire.StartHeaderSize]byte
	if _, err := io.ReadFull(r, sh[:]); err != nil {
		return nil, wire.StreamHeaderResult{}, mapReadErr(err)
	}
	if _, _, err := wire.DecodeStartHeaderFor(sh[:], expectedMode, spec.ID); err != nil {
		return nil, wire.StreamHeaderResult{}, err
	}
	return readStreamHeaderRemainder(r, sh, spec)
}

// ReadValidatedStreamHeaderModes reads the 2-byte StartHeader first and accepts any mode
// listed in allowedModes for spec.ID (for example, ModeStream or ModeStreamDelegate on authbox).
func ReadValidatedStreamHeaderModes(r io.Reader, spec pqc.SuiteSpec, allowedModes ...pqc.Mode) ([]byte, wire.StreamHeaderResult, error) {
	var sh [wire.StartHeaderSize]byte
	if _, err := io.ReadFull(r, sh[:]); err != nil {
		return nil, wire.StreamHeaderResult{}, mapReadErr(err)
	}
	if _, _, err := wire.DecodeStartHeaderForModes(sh[:], spec.ID, allowedModes...); err != nil {
		return nil, wire.StreamHeaderResult{}, err
	}
	return readStreamHeaderRemainder(r, sh, spec)
}

func readStreamHeaderRemainder(r io.Reader, sh [wire.StartHeaderSize]byte, spec pqc.SuiteSpec) ([]byte, wire.StreamHeaderResult, error) {
	hdr := make([]byte, wire.StartHeaderSize+spec.EncOrSaltSize+4)
	copy(hdr[:wire.StartHeaderSize], sh[:])
	if _, err := io.ReadFull(r, hdr[wire.StartHeaderSize:]); err != nil {
		return nil, wire.StreamHeaderResult{}, mapReadErr(err)
	}
	res, err := wire.ValidateStreamHeader(hdr)
	if err != nil {
		return nil, wire.StreamHeaderResult{}, err
	}
	return hdr, res, nil
}

// ChunkWriter buffers plaintext into chunkSize frames over a StreamState and fails closed on errors.
type ChunkWriter struct {
	mu sync.Mutex
	// +checklocks:mu
	w io.Writer
	// +checklocks:mu
	state *StreamState
	// +checklocks:mu
	chunkSize int
	// +checklocks:mu
	buf []byte
	// +checklocks:mu
	closed bool
	// +checklocks:mu
	err error
}

// NewChunkWriter constructs a ChunkWriter over an initialized StreamState.
func NewChunkWriter(w io.Writer, state *StreamState, chunkSize uint32) *ChunkWriter {
	return &ChunkWriter{
		w:         w,
		state:     state,
		chunkSize: int(chunkSize),
		buf:       make([]byte, 0, chunkSize),
	}
}

// +checklocks:cw.mu
func (cw *ChunkWriter) failLocked(err error) error {
	cw.err = err
	cw.closed = true
	if cap(cw.buf) > 0 {
		subtleext.ClearBytes(cw.buf[:cap(cw.buf)])
	}
	cw.buf = nil
	if cw.state != nil {
		cw.state.Destroy()
	}
	return err
}

// +checklocks:cw.mu
func (cw *ChunkWriter) checkWritableLocked() error {
	if cw.state == nil {
		return pqc.ErrInvalidInput
	}
	if cw.err != nil {
		return cw.err
	}
	if cw.closed {
		return pqc.ErrClosed
	}
	return nil
}

// Write buffers p and emits FrameData frames whenever full chunks accumulate.
func (cw *ChunkWriter) Write(p []byte) (int, error) {
	if cw == nil {
		return 0, pqc.ErrInvalidInput
	}
	cw.mu.Lock()
	defer cw.mu.Unlock()
	if err := cw.checkWritableLocked(); err != nil {
		return 0, err
	}
	written := 0
	for len(p) > 0 {
		if len(cw.buf) == cw.chunkSize {
			if err := cw.state.WriteFrame(cw.w, FrameData, cw.buf); err != nil {
				return written, cw.failLocked(err)
			}
			subtleext.ClearBytes(cw.buf)
			cw.buf = cw.buf[:0]
		}
		space := cw.chunkSize - len(cw.buf)
		take := min(space, len(p))
		cw.buf = append(cw.buf, p[:take]...)
		p = p[take:]
		written += take
	}
	return written, nil
}

// Rekey flushes buffered plaintext and rotates the stream epoch key in-band.
func (cw *ChunkWriter) Rekey() error {
	if cw == nil {
		return pqc.ErrInvalidInput
	}
	cw.mu.Lock()
	defer cw.mu.Unlock()
	if err := cw.checkWritableLocked(); err != nil {
		return err
	}
	if len(cw.buf) == 0 && cw.state.LastWasRekey() {
		return pqc.ErrInvalidInput
	}
	if len(cw.buf) > 0 {
		if err := cw.state.WriteFrame(cw.w, FrameData, cw.buf); err != nil {
			return cw.failLocked(err)
		}
		subtleext.ClearBytes(cw.buf)
		cw.buf = cw.buf[:0]
	}
	if err := cw.state.WriteFrame(cw.w, FrameRekey, nil); err != nil {
		return cw.failLocked(err)
	}
	return nil
}

// Close emits FrameFinal (even for an empty stream) and wipes all stream state.
func (cw *ChunkWriter) Close() error {
	if cw == nil {
		return pqc.ErrInvalidInput
	}
	cw.mu.Lock()
	defer cw.mu.Unlock()
	if cw.state == nil {
		return pqc.ErrInvalidInput
	}
	if cw.err != nil {
		return cw.err
	}
	if cw.closed {
		return nil
	}
	cw.closed = true
	err := cw.state.WriteFrame(cw.w, FrameFinal, cw.buf)
	if cap(cw.buf) > 0 {
		subtleext.ClearBytes(cw.buf[:cap(cw.buf)])
	}
	cw.buf = nil
	cw.state.Destroy()
	if err != nil {
		cw.err = err
	}
	return err
}

// Abort releases buffered data without writing a final frame.
func (cw *ChunkWriter) Abort() error {
	if cw == nil {
		return nil
	}
	cw.mu.Lock()
	defer cw.mu.Unlock()
	if !cw.closed {
		cw.failLocked(pqc.ErrClosed)
	}
	return nil
}

// ChunkReader decrypts and authenticates frames from a StreamState with fail-closed cleanup.
type ChunkReader struct {
	mu sync.Mutex
	// +checklocks:mu
	r io.Reader
	// +checklocks:mu
	state *StreamState
	// +checklocks:mu
	pending []byte
	// +checklocks:mu
	eof bool
	// +checklocks:mu
	closed bool
	// +checklocks:mu
	err error
}

// NewChunkReader constructs a ChunkReader over an initialized StreamState.
func NewChunkReader(r io.Reader, state *StreamState) *ChunkReader {
	return &ChunkReader{r: r, state: state}
}

// Read authenticates frames and copies decrypted plaintext into p.
func (cr *ChunkReader) Read(p []byte) (int, error) {
	if cr == nil {
		return 0, pqc.ErrInvalidInput
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	if cr.state == nil {
		return 0, pqc.ErrInvalidInput
	}
	if cr.err != nil {
		return 0, cr.err
	}
	if cr.closed {
		return 0, pqc.ErrClosed
	}
	if len(p) == 0 {
		return 0, nil
	}
	if len(cr.pending) == 0 {
		if cr.eof {
			return 0, io.EOF
		}
		if err := cr.fillNextLocked(); err != nil {
			cr.err = err
			cr.state.Destroy()
			return 0, err
		}
	}
	n := copy(p, cr.pending)
	subtleext.ClearBytes(cr.pending[:n])
	cr.pending = cr.pending[n:]
	if len(cr.pending) == 0 && cr.eof {
		cr.pending = nil
		cr.state.Destroy()
		return n, io.EOF
	}
	return n, nil
}

// Complete reports whether the final frame and the input boundary were authenticated.
func (cr *ChunkReader) Complete() bool {
	if cr == nil {
		return false
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	return cr.eof
}

// VerifyEnd discards remaining plaintext while authenticating the stream.
func (cr *ChunkReader) VerifyEnd() error {
	if cr == nil {
		return pqc.ErrInvalidInput
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	if cr.state == nil {
		return pqc.ErrInvalidInput
	}
	if cr.closed || cr.err != nil {
		return cr.resultLocked()
	}
	for {
		subtleext.ClearBytes(cr.pending)
		cr.pending = nil
		if cr.eof {
			cr.state.Destroy()
			return nil
		}
		if err := cr.fillNextLocked(); err != nil {
			cr.err = err
			cr.state.Destroy()
			return err
		}
	}
}

// +checklocks:cr.mu
func (cr *ChunkReader) resultLocked() error {
	if cr.err != nil {
		return cr.err
	}
	if !cr.eof {
		return pqc.ErrStreamIncomplete
	}
	return nil
}

// Close reports the verification result so far. It does not read from the source.
func (cr *ChunkReader) Close() error {
	if cr == nil {
		return pqc.ErrInvalidInput
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	if !cr.closed {
		cr.closed = true
		if cap(cr.pending) > 0 {
			subtleext.ClearBytes(cr.pending[:cap(cr.pending)])
		}
		cr.pending = nil
		if cr.state != nil {
			cr.state.Destroy()
		}
	}
	return cr.resultLocked()
}

// Abort wipes pending plaintext without asking the caller to verify completion.
func (cr *ChunkReader) Abort() error {
	_ = cr.Close()
	return nil
}

// +checklocks:cr.mu
func (cr *ChunkReader) fillNextLocked() error {
	for {
		ft, pt, err := cr.state.ReadFrame(cr.r, false)
		if err != nil {
			return err
		}
		if ft == FrameRekey {
			continue
		}
		cr.pending = pt
		if ft == FrameFinal {
			cr.eof = true
		}
		return nil
	}
}
