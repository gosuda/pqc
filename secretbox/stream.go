package secretbox

import (
	"crypto/rand"
	"encoding/binary"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}

type streamConfig struct {
	chunkSize    int
	hasChunkSize bool
}

type resolvedStreamConfig struct {
	chunkSize    uint32
	hasChunkSize bool
}

// StreamOption configures optional parameters for secretbox OAE2 STREAM writers and readers.
type StreamOption func(*streamConfig) error

// WithChunkSize sets the plaintext chunk length in bytes (1 KiB..1 MiB, default 64 KiB)
// for writers. When passed to NewReader, it enforces an upper cap on the stream header's
// chunk size and rejects headers exceeding n with pqc.ErrInvalidInput.
func WithChunkSize(n int) StreamOption {
	return func(cfg *streamConfig) error {
		if n < wire.MinChunkSize || n > wire.MaxChunkSize {
			return pqc.ErrInvalidInput
		}
		cfg.chunkSize = n
		cfg.hasChunkSize = true
		return nil
	}
}

func resolveStreamConfig(opts ...StreamOption) (resolvedStreamConfig, error) {
	cfg := streamConfig{chunkSize: DefaultChunkSize}
	for _, opt := range opts {
		if opt == nil {
			continue
		}
		if err := opt(&cfg); err != nil {
			return resolvedStreamConfig{}, err
		}
	}
	if cfg.chunkSize < wire.MinChunkSize || cfg.chunkSize > wire.MaxChunkSize {
		return resolvedStreamConfig{}, pqc.ErrInvalidInput
	}
	return resolvedStreamConfig{
		chunkSize:    uint32(cfg.chunkSize),
		hasChunkSize: cfg.hasChunkSize,
	}, nil
}

// StreamWriter encrypts an arbitrarily long byte stream into authenticated CMT-4 OAE2 STREAM frames.
type StreamWriter struct {
	noCopy noCopy
	cw     *boxaead.ChunkWriter
}

// NewWriter writes the v3 stream header to w and returns a streaming writer bound to k.
func (k *Key) NewWriter(w io.Writer, aad []byte, opts ...StreamOption) (*StreamWriter, error) {
	if w == nil {
		return nil, pqc.ErrInvalidInput
	}
	cfg, err := resolveStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	chunkSize := cfg.chunkSize
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := k.snapshot(&raw)
	if err != nil {
		return nil, err
	}
	if !spec.SupportsMode(pqc.ModeStream) || spec.EncOrSaltSize <= 0 || spec.EncOrSaltSize > boxaead.SaltSize {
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

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: raw[:], UserAAD: aad, MaxFramePayload: chunkSize,
	})
	if err != nil {
		return nil, err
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

// Destroy aborts the stream without emitting FrameFinal and wipes all buffered plaintext and key material.
func (sw *StreamWriter) Destroy() {
	if sw == nil || sw.cw == nil {
		return
	}
	sw.cw.Destroy()
}

// StreamReader authenticates and decrypts an OAE2 stream produced by NewWriter.
type StreamReader struct {
	noCopy noCopy
	cr     *boxaead.ChunkReader
}

// NewReader reads and validates the v3 stream header from r and returns a streaming reader bound to k.
// If WithChunkSize(n) is supplied, headers advertising a chunk size above n are rejected with pqc.ErrInvalidInput.
func (k *Key) NewReader(r io.Reader, aad []byte, opts ...StreamOption) (*StreamReader, error) {
	if r == nil {
		return nil, pqc.ErrInvalidInput
	}
	cfg, err := resolveStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := k.snapshotStreamOpenKey(&raw)
	if err != nil {
		return nil, err
	}
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.ModeStream, spec)
	if err != nil {
		return nil, err
	}
	if cfg.hasChunkSize && res.ChunkSize > cfg.chunkSize {
		return nil, pqc.ErrInvalidInput
	}
	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: raw[:], UserAAD: aad, MaxFramePayload: res.ChunkSize,
	})
	if err != nil {
		return nil, err
	}
	return &StreamReader{cr: boxaead.NewChunkReader(r, st)}, nil
}

func (k *Key) snapshotStreamOpenKey(raw *[KeySize]byte) (pqc.SuiteSpec, error) {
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

// Close wipes buffered plaintext and destroys stream key state early. Repeated calls are idempotent.
func (sr *StreamReader) Close() error {
	if sr == nil || sr.cr == nil {
		return nil
	}
	return sr.cr.Close()
}

// Destroy wipes buffered plaintext and destroys stream key state early. Repeated calls are idempotent.
func (sr *StreamReader) Destroy() {
	_ = sr.Close()
}
