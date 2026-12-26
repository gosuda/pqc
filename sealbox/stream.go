package sealbox

import (
	"encoding/binary"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}

// StreamOptions configures chunk sizing for sealbox STREAM writers.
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

// StreamWriter encrypts a byte stream to recipient PublicKey using serial cascaded KEM + CMT-4 STREAM.
type StreamWriter struct {
	noCopy noCopy
	cw     *boxaead.ChunkWriter
}

// NewStreamWriter writes the sealstream header to w and returns a streaming writer.
func NewStreamWriter(w io.Writer, pk *PublicKey, aad []byte, opts *StreamOptions) (*StreamWriter, error) {
	if w == nil {
		return nil, pqc.ErrInvalidInput
	}
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	chunkSize, err := resolveChunkSize(opts)
	if err != nil {
		return nil, err
	}
	spec := pk.suite.prof.Spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealStream,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], chunkSize)

	sr, err := cascade.SealHeader(pk.raw, cascade.HeaderParams{
		Header9:   fh[:],
		UserAAD:   aad,
		ChunkSize: csBuf[:],
	})
	if err != nil {
		return nil, err
	}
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
		UserAAD:         aad,
		MaxFramePayload: chunkSize,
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

// Write buffers plaintext and emits encrypted Data frames when full chunks accumulate.
func (sw *StreamWriter) Write(p []byte) (int, error) {
	if sw == nil || sw.cw == nil {
		return 0, pqc.ErrInvalidInput
	}
	return sw.cw.Write(p)
}

// Rekey flushes buffered plaintext and rotates the epoch stream key in-band.
func (sw *StreamWriter) Rekey() error {
	if sw == nil || sw.cw == nil {
		return pqc.ErrInvalidInput
	}
	return sw.cw.Rekey()
}

// Close emits the authenticated Final frame and wipes all stream state.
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

// StreamReader decrypts and authenticates a sealstream produced by NewStreamWriter.
type StreamReader struct {
	noCopy noCopy
	cr     *boxaead.ChunkReader
}

// NewStreamReader reads and validates the sealstream header from r.
func NewStreamReader(r io.Reader, sk *PrivateKey, aad []byte) (*StreamReader, error) {
	if r == nil {
		return nil, pqc.ErrInvalidInput
	}
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.KindSealStream, spec)
	if err != nil {
		return nil, err
	}
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], res.ChunkSize)

	sk.mu.RLock()
	if sk.destroyed {
		sk.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		sk.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(sk.raw, res.EncOrSalt, cascade.HeaderParams{
		Header9:   hdr[:wire.FixedHeaderSize],
		UserAAD:   aad,
		ChunkSize: csBuf[:],
	})
	sk.mu.RUnlock()
	if err != nil {
		return nil, err
	}
	rootKey, noncePrefix := or.State.DeriveStreamRoot()
	or.Destroy()

	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	defer subtleext.ClearBytes(streamKey[:])

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey[:],
		UserAAD:         aad,
		MaxFramePayload: res.ChunkSize,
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
