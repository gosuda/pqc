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

// StreamOptions configures chunk sizing for secretbox STREAM writers.
type StreamOptions struct {
	// ChunkSize sets the maximum plaintext chunk length in bytes (1 KiB..1 MiB, default 64 KiB).
	ChunkSize int
}

func resolveChunkSize(opts *StreamOptions) (uint32, error) {
	if opts == nil || opts.ChunkSize == 0 {
		return DefaultChunkSize, nil
	}
	if opts.ChunkSize < wire.MinChunkSize || opts.ChunkSize > wire.MaxChunkSize {
		return 0, pqc.ErrInvalidInput
	}
	return uint32(opts.ChunkSize), nil
}

// StreamWriter encrypts an arbitrarily long byte stream into authenticated CMT-4 STREAM frames.
type StreamWriter struct {
	noCopy noCopy
	cw     *boxaead.ChunkWriter
}

// NewStreamWriter writes the secretstream header to w and returns a streaming writer.
func NewStreamWriter(w io.Writer, key *Key, aad []byte, opts *StreamOptions) (*StreamWriter, error) {
	if w == nil {
		return nil, pqc.ErrInvalidInput
	}
	chunkSize, err := resolveChunkSize(opts)
	if err != nil {
		return nil, err
	}
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := key.snapshot(&raw)
	if err != nil {
		return nil, err
	}
	if spec.StreamKind != pqc.KindSecretStream {
		return nil, pqc.ErrUnsupportedSuite
	}

	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSecretStream,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	var salt [boxaead.SaltSize]byte
	_, _ = rand.Read(salt[:])

	hdr := make([]byte, wire.FixedHeaderSize+boxaead.SaltSize+4)
	copy(hdr[:wire.FixedHeaderSize], fh[:])
	copy(hdr[wire.FixedHeaderSize:wire.FixedHeaderSize+boxaead.SaltSize], salt[:])
	binary.BigEndian.PutUint32(hdr[wire.FixedHeaderSize+boxaead.SaltSize:], chunkSize)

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

// StreamReader authenticates and decrypts a secretstream produced by NewStreamWriter.
type StreamReader struct {
	noCopy noCopy
	cr     *boxaead.ChunkReader
}

// NewStreamReader reads and validates the secretstream header from r.
func NewStreamReader(r io.Reader, key *Key, aad []byte) (*StreamReader, error) {
	if r == nil {
		return nil, pqc.ErrInvalidInput
	}
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := key.snapshot(&raw)
	if err != nil {
		return nil, err
	}
	if spec.StreamKind != pqc.KindSecretStream {
		return nil, pqc.ErrUnsupportedSuite
	}
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.KindSecretStream, spec)
	if err != nil {
		return nil, err
	}
	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: raw[:], UserAAD: aad, MaxFramePayload: res.ChunkSize,
	})
	if err != nil {
		return nil, err
	}
	return &StreamReader{cr: boxaead.NewChunkReader(r, st)}, nil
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
