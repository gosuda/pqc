package sealbox

import (
	"encoding/binary"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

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

// StreamWriter encrypts a byte stream to recipient PublicKey using HPKE ExportOnly + CMT-4 STREAM.
type StreamWriter struct {
	cw *boxaead.ChunkWriter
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
	hdr, streamKey, err := initSealStreamKey(pk, chunkSize)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey)

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: pk.suite.spec.AEAD, StreamHeader: hdr, StreamKey: streamKey, UserAAD: aad, MaxFramePayload: chunkSize,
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

func initSealStreamKey(pk *PublicKey, chunkSize uint32) (hdr, streamKey []byte, err error) {
	spec := pk.suite.spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealStream,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	info := buildHPKEInfo(fh, pk.hash)
	enc, sender, err := hpke.NewSender(pk.raw, pk.suite.kdf, hpke.ExportOnly(), info)
	if err != nil {
		return nil, nil, err
	}
	defer sender.Destroy()

	streamKey, err = sender.Export(domSealStreamExpKey, boxaead.SymKeySize)
	if err != nil {
		return nil, nil, err
	}
	hdr = make([]byte, wire.FixedHeaderSize+len(enc)+4)
	copy(hdr[:wire.FixedHeaderSize], fh[:])
	copy(hdr[wire.FixedHeaderSize:wire.FixedHeaderSize+len(enc)], enc)
	binary.BigEndian.PutUint32(hdr[wire.FixedHeaderSize+len(enc):], chunkSize)
	return hdr, streamKey, nil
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

// StreamReader decrypts and authenticates a sealstream produced by NewStreamWriter.
type StreamReader struct {
	cr *boxaead.ChunkReader
}

// NewStreamReader reads and validates the sealstream header from r.
func NewStreamReader(r io.Reader, sk *PrivateKey, aad []byte) (*StreamReader, error) {
	if r == nil {
		return nil, pqc.ErrInvalidInput
	}
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	hdr, res, err := boxaead.ReadValidatedStreamHeader(r, pqc.KindSealStream, sk.suite.spec)
	if err != nil {
		return nil, err
	}
	var fh [wire.FixedHeaderSize]byte
	copy(fh[:], hdr[:wire.FixedHeaderSize])
	info := buildHPKEInfo(fh, sk.pub.hash)
	streamKey, err := sk.deriveExportKey(res.EncOrSalt, info, domSealStreamExpKey)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey)

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: sk.suite.spec.AEAD, StreamHeader: hdr, StreamKey: streamKey, UserAAD: aad, MaxFramePayload: res.ChunkSize,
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
