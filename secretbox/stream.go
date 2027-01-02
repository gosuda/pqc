package secretbox

import (
	"crypto/rand"
	"encoding/binary"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/streamio"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}

// WriterConfig configures an OAE2 STREAM writer.
type WriterConfig struct {
	// ChunkSize is the plaintext chunk size in bytes (1 KiB to 1 MiB).
	// Zero selects DefaultChunkSize.
	ChunkSize int
}

// ReaderConfig configures an OAE2 STREAM reader.
type ReaderConfig struct {
	// MaxChunkSize is the largest accepted plaintext chunk size in bytes.
	// Zero accepts up to the suite limit.
	MaxChunkSize int
}

func resolveChunkSize(size, zeroDefault int) (uint32, error) {
	if size == 0 {
		size = zeroDefault
	}
	if size < wire.MinChunkSize || size > wire.MaxChunkSize {
		return 0, pqc.ErrInvalidInput
	}
	return uint32(size), nil
}

// StreamWriter encrypts an arbitrarily long byte stream into authenticated CMT-4 OAE2 STREAM frames.
type StreamWriter struct {
	noCopy noCopy
	cw     *boxaead.ChunkWriter
}

// NewWriter writes the v3 stream header to w and returns a writer using DefaultChunkSize.
func (k *Key) NewWriter(w io.Writer, aad []byte) (*StreamWriter, error) {
	return k.NewWriterWithConfig(w, aad, WriterConfig{})
}

// NewWriterWithConfig writes the v3 stream header to w and returns a streaming writer.
func (k *Key) NewWriterWithConfig(w io.Writer, aad []byte, cfg WriterConfig) (*StreamWriter, error) {
	if policy.IsNil(w) {
		return nil, pqc.ErrInvalidInput
	}
	chunkSize, err := resolveChunkSize(cfg.ChunkSize, DefaultChunkSize)
	if err != nil {
		return nil, err
	}
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := k.snapshotStreamKey(&raw)
	if err != nil {
		return nil, err
	}
	if spec.EncOrSaltSize <= 0 || spec.EncOrSaltSize > boxaead.SaltSize {
		return nil, pqc.ErrUnsupportedSuite
	}

	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeStream,
		SuiteID: spec.ID,
	})
	hdr := make([]byte, wire.StartHeaderSize+spec.EncOrSaltSize+4)
	copy(hdr[:wire.StartHeaderSize], sh[:])
	_, _ = rand.Read(hdr[wire.StartHeaderSize : wire.StartHeaderSize+spec.EncOrSaltSize])
	binary.BigEndian.PutUint32(hdr[wire.StartHeaderSize+spec.EncOrSaltSize:], chunkSize)

	streamCfg := boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: raw[:], UserAAD: aad, MaxFramePayload: chunkSize,
	}
	var st *boxaead.StreamState
	var stErr error
	secretmem.Do(func() {
		st, stErr = boxaead.InitStreamState(streamCfg)
	})
	if stErr != nil {
		return nil, stErr
	}
	if err := boxaead.WriteFull(w, hdr); err != nil {
		st.Destroy()
		return nil, err
	}
	return &StreamWriter{cw: boxaead.NewChunkWriter(w, st, chunkSize)}, nil
}

// Write buffers plaintext and emits encrypted Data frames whenever a full chunk overflows.
func (sw *StreamWriter) Write(p []byte) (int, error) {
	if sw == nil || sw.cw == nil {
		return 0, pqc.ErrInvalidInput
	}
	return sw.cw.Write(p)
}

// Rekey flushes any buffered plaintext and emits an in-band Rekey frame, rotating the epoch key.
func (sw *StreamWriter) Rekey() error {
	if sw == nil || sw.cw == nil {
		return pqc.ErrInvalidInput
	}
	return sw.cw.Rekey()
}

// Close emits the authenticated Final frame (even for an empty stream) and wipes stream state.
func (sw *StreamWriter) Close() error {
	if sw == nil || sw.cw == nil {
		return pqc.ErrInvalidInput
	}
	return sw.cw.Close()
}

// Abort wipes buffered plaintext and key material without writing a final frame.
func (sw *StreamWriter) Abort() error {
	if sw == nil || sw.cw == nil {
		return nil
	}
	return sw.cw.Abort()
}

// StreamReader authenticates and decrypts an OAE2 stream produced by NewWriter.
type StreamReader struct {
	noCopy noCopy
	cr     *boxaead.ChunkReader
}

// NewReader reads and validates a v3 stream header and accepts chunks up to the suite limit.
func (k *Key) NewReader(r io.Reader, aad []byte) (*StreamReader, error) {
	return k.NewReaderWithConfig(r, aad, ReaderConfig{})
}

// NewReaderWithConfig reads and validates a v3 stream header, rejecting a chunk size above cfg.MaxChunkSize.
func (k *Key) NewReaderWithConfig(r io.Reader, aad []byte, cfg ReaderConfig) (*StreamReader, error) {
	if policy.IsNil(r) {
		return nil, pqc.ErrInvalidInput
	}
	maxChunkSize, err := resolveChunkSize(cfg.MaxChunkSize, wire.MaxChunkSize)
	if err != nil {
		return nil, err
	}
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := k.snapshotStreamKey(&raw)
	if err != nil {
		return nil, err
	}
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.ModeStream, spec)
	if err != nil {
		return nil, err
	}
	if res.ChunkSize > maxChunkSize {
		return nil, pqc.ErrInvalidInput
	}
	streamCfg := boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: raw[:], UserAAD: aad, MaxFramePayload: res.ChunkSize,
	}
	var st *boxaead.StreamState
	var stErr error
	secretmem.Do(func() {
		st, stErr = boxaead.InitStreamState(streamCfg)
	})
	if stErr != nil {
		return nil, stErr
	}
	return &StreamReader{cr: boxaead.NewChunkReader(r, st)}, nil
}

func (k *Key) snapshotStreamKey(raw *[KeySize]byte) (pqc.SuiteSpec, error) {
	spec, err := k.snapshot(raw)
	if err != nil {
		return pqc.SuiteSpec{}, err
	}
	if !spec.SupportsMode(pqc.ModeStream) {
		return pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	return spec, boxaead.CheckRuntimeSupport(spec.AEAD)
}

// Read authenticates frames and copies decrypted plaintext into p.
func (sr *StreamReader) Read(p []byte) (int, error) {
	if sr == nil || sr.cr == nil {
		return 0, pqc.ErrInvalidInput
	}
	return sr.cr.Read(p)
}

// Close wipes buffered plaintext and key state without reading or closing the source.
// It reports pqc.ErrStreamIncomplete if verification stopped early.
func (sr *StreamReader) Close() error {
	if sr == nil || sr.cr == nil {
		return pqc.ErrInvalidInput
	}
	return sr.cr.Close()
}

// Abort discards buffered plaintext and wipes key state without verifying the remaining input.
func (sr *StreamReader) Abort() error {
	if sr == nil || sr.cr == nil {
		return nil
	}
	return sr.cr.Abort()
}

// VerifyEnd discards remaining plaintext and verifies the authenticated end and input boundary.
func (sr *StreamReader) VerifyEnd() error {
	if sr == nil || sr.cr == nil {
		return pqc.ErrInvalidInput
	}
	return sr.cr.VerifyEnd()
}

// Complete reports whether the authenticated end and input boundary were verified.
func (sr *StreamReader) Complete() bool {
	return sr != nil && sr.cr != nil && sr.cr.Complete()
}

// EncryptTo copies src into an encrypted stream at dst without closing either.
func (k *Key) EncryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return k.EncryptToWithConfig(dst, src, aad, WriterConfig{})
}

// EncryptToWithConfig encrypts src and writes the final frame only when copying succeeds.
func (k *Key) EncryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg WriterConfig) error {
	if policy.IsNil(src) {
		return pqc.ErrInvalidInput
	}
	w, err := k.NewWriterWithConfig(dst, aad, cfg)
	return streamio.Encrypt(w, err, src)
}

// DecryptTo copies verified plaintext to dst without closing either input or output.
// On failure, dst may contain a prefix; use DecryptAndCommit to avoid publishing it.
func (k *Key) DecryptTo(dst io.Writer, src io.Reader, aad []byte) error {
	return k.DecryptToWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptToWithConfig decrypts src and verifies the authenticated end and input boundary.
func (k *Key) DecryptToWithConfig(dst io.Writer, src io.Reader, aad []byte, cfg ReaderConfig) error {
	if policy.IsNil(dst) {
		return pqc.ErrInvalidInput
	}
	r, err := k.NewReaderWithConfig(src, aad, cfg)
	return streamio.Decrypt(dst, r, err)
}

// DecryptAndCommit commits dst only after the entire input has been verified.
func (k *Key) DecryptAndCommit(dst pqc.CommitWriter, src io.Reader, aad []byte) error {
	return k.DecryptAndCommitWithConfig(dst, src, aad, ReaderConfig{})
}

// DecryptAndCommitWithConfig commits dst after verification and aborts it on failure.
func (k *Key) DecryptAndCommitWithConfig(dst pqc.CommitWriter, src io.Reader, aad []byte, cfg ReaderConfig) error {
	return streamio.Commit(dst, func() (io.ReadCloser, error) {
		return k.NewReaderWithConfig(src, aad, cfg)
	})
}
