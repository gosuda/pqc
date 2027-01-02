package sealbox

import (
	"encoding/binary"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

type noCopy struct{}

func (*noCopy) Lock()   {}
func (*noCopy) Unlock() {}

// WriterConfig sets the plaintext chunk size in bytes (1 KiB to 1 MiB).
// Zero uses DefaultChunkSize.
type WriterConfig struct {
	ChunkSize int
}

// ReaderConfig caps the plaintext chunk size advertised by the sender.
// Zero accepts the full range permitted by Wire v3 (1 KiB to 1 MiB).
type ReaderConfig struct {
	MaxChunkSize int
}

func chunkSize(n, fallback int) (uint32, error) {
	if n == 0 {
		n = fallback
	}
	if n < wire.MinChunkSize || n > wire.MaxChunkSize {
		return 0, pqc.ErrInvalidInput
	}
	return uint32(n), nil
}

// StreamWriter encrypts a byte stream to a recipient PublicKey using serial cascaded KEM + CMT-4 STREAM.
type StreamWriter struct {
	noCopy noCopy
	cw     *boxaead.ChunkWriter
}

type writerInitArgs struct {
	w         io.Writer
	mode      pqc.Mode
	pskRaw    []byte
	aad       []byte
	chunkSize uint32
}

func (pk *PublicKey) newWriter(args writerInitArgs) (*StreamWriter, error) {
	if policy.IsNil(args.w) {
		return nil, pqc.ErrInvalidInput
	}
	if pk == nil || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	if err := pk.suite.Support(pqc.OpNewWriter).Reason; err != nil {
		return nil, err
	}
	spec := pk.suite.prof.Spec
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    args.mode,
		SuiteID: spec.ID,
	})
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], args.chunkSize)

	sr, err := cascade.SealHeader(pk.raw, cascade.HeaderParams{
		Header2:   sh[:],
		UserAAD:   args.aad,
		ChunkSize: csBuf[:],
		PSK:       args.pskRaw,
	})
	if err != nil {
		return nil, err
	}
	rootKey, noncePrefix := sr.State.DeriveStreamRoot()
	enc := sr.Enc
	sr.Destroy()

	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	defer subtleext.ClearBytes(streamKey[:])

	hdr := make([]byte, wire.StartHeaderSize+len(enc)+4)
	copy(hdr[:wire.StartHeaderSize], sh[:])
	copy(hdr[wire.StartHeaderSize:wire.StartHeaderSize+len(enc)], enc)
	copy(hdr[wire.StartHeaderSize+len(enc):], csBuf[:])

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey[:],
		UserAAD:         args.aad,
		MaxFramePayload: args.chunkSize,
	})
	if err != nil {
		return nil, err
	}
	if err := boxaead.WriteFull(args.w, hdr); err != nil {
		st.Destroy()
		return nil, err
	}
	return &StreamWriter{cw: boxaead.NewChunkWriter(args.w, st, args.chunkSize)}, nil
}

// NewWriter writes an anonymous v3 sealstream header (ModeStream = 0x1) to w and returns a streaming writer.
func (pk *PublicKey) NewWriter(w io.Writer, aad []byte) (*StreamWriter, error) {
	return pk.NewWriterWithConfig(w, aad, WriterConfig{})
}

// NewWriterWithConfig starts an anonymous stream with the configured chunk size.
func (pk *PublicKey) NewWriterWithConfig(w io.Writer, aad []byte, cfg WriterConfig) (*StreamWriter, error) {
	size, err := chunkSize(cfg.ChunkSize, DefaultChunkSize)
	if err != nil {
		return nil, err
	}
	return pk.newWriter(writerInitArgs{
		w:         w,
		mode:      pqc.ModeStream,
		aad:       aad,
		chunkSize: size,
	})
}

// NewWriterWithPSK writes a PSK-authenticated v3 sealstream header (ModeStreamPSK = 0x3) to w
// and returns a streaming writer with early and final PSK confirmation.
func (pk *PublicKey) NewWriterWithPSK(w io.Writer, psk *PSK, aad []byte) (*StreamWriter, error) {
	return pk.NewWriterWithPSKWithConfig(w, psk, aad, WriterConfig{})
}

// NewWriterWithPSKWithConfig starts a PSK-authenticated stream with the configured chunk size.
func (pk *PublicKey) NewWriterWithPSKWithConfig(w io.Writer, psk *PSK, aad []byte, cfg WriterConfig) (*StreamWriter, error) {
	size, err := chunkSize(cfg.ChunkSize, DefaultChunkSize)
	if err != nil {
		return nil, err
	}
	pskRaw, err := psk.snapshot()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(pskRaw)
	return pk.newWriter(writerInitArgs{
		w:         w,
		mode:      pqc.ModeStreamPSK,
		pskRaw:    pskRaw,
		aad:       aad,
		chunkSize: size,
	})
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

// Abort wipes stream state without writing a Final frame or closing the destination.
func (sw *StreamWriter) Abort() error {
	if sw == nil || sw.cw == nil {
		return nil
	}
	return sw.cw.Abort()
}

// StreamReader decrypts and authenticates a sealstream produced by NewWriter or NewWriterWithPSK.
type StreamReader struct {
	noCopy noCopy
	cr     *boxaead.ChunkReader
}

type readerInitArgs struct {
	r            io.Reader
	mode         pqc.Mode
	pskRaw       []byte
	aad          []byte
	maxChunkSize uint32
}

func (sk *PrivateKey) openStreamHeader(hdr []byte, res wire.StreamHeaderResult, args readerInitArgs) ([48]byte, error) {
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], res.ChunkSize)

	or, err := sk.openEnvelope(res.EncOrSalt, cascade.HeaderParams{
		Header2:   hdr[:wire.StartHeaderSize],
		UserAAD:   args.aad,
		ChunkSize: csBuf[:],
		PSK:       args.pskRaw,
	})
	if err != nil {
		return [48]byte{}, err
	}
	var rootKey [32]byte
	var noncePrefix [16]byte
	secretmem.Do(func() {
		rootKey, noncePrefix = or.State.DeriveStreamRoot()
	})
	or.Destroy()

	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	return streamKey, nil
}

func (sk *PrivateKey) newReader(args readerInitArgs) (*StreamReader, error) {
	if policy.IsNil(args.r) {
		return nil, pqc.ErrInvalidInput
	}
	if err := sk.Support(pqc.OpNewReader).Reason; err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	hdr, res, err := boxaead.ReadValidatedStreamHeader(args.r, args.mode, spec)
	if err != nil {
		return nil, err
	}
	if res.ChunkSize > args.maxChunkSize {
		return nil, pqc.ErrInvalidInput
	}
	streamKey, err := sk.openStreamHeader(hdr, res, args)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(streamKey[:])

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID:          spec.AEAD,
		StreamHeader:    hdr,
		StreamKey:       streamKey[:],
		UserAAD:         args.aad,
		MaxFramePayload: res.ChunkSize,
	})
	if err != nil {
		return nil, err
	}
	return &StreamReader{cr: boxaead.NewChunkReader(args.r, st)}, nil
}

// NewReader reads and validates an anonymous Wire v3 stream header.
func (sk *PrivateKey) NewReader(r io.Reader, aad []byte) (*StreamReader, error) {
	return sk.NewReaderWithConfig(r, aad, ReaderConfig{})
}

// NewReaderWithConfig starts an anonymous stream reader with the configured chunk size limit.
func (sk *PrivateKey) NewReaderWithConfig(r io.Reader, aad []byte, cfg ReaderConfig) (*StreamReader, error) {
	size, err := chunkSize(cfg.MaxChunkSize, wire.MaxChunkSize)
	if err != nil {
		return nil, err
	}
	return sk.newReader(readerInitArgs{
		r:            r,
		mode:         pqc.ModeStream,
		aad:          aad,
		maxChunkSize: size,
	})
}

// NewReaderWithPSK reads and validates a PSK-mode v3 sealstream header (ModeStreamPSK = 0x3) from r.
// Wrong PSKs fail early before PQ decapsulation and return uniform ErrOpenFailed.
func (sk *PrivateKey) NewReaderWithPSK(r io.Reader, psk *PSK, aad []byte) (*StreamReader, error) {
	return sk.NewReaderWithPSKWithConfig(r, psk, aad, ReaderConfig{})
}

// NewReaderWithPSKWithConfig starts a PSK-authenticated reader with the configured chunk size limit.
func (sk *PrivateKey) NewReaderWithPSKWithConfig(r io.Reader, psk *PSK, aad []byte, cfg ReaderConfig) (*StreamReader, error) {
	size, err := chunkSize(cfg.MaxChunkSize, wire.MaxChunkSize)
	if err != nil {
		return nil, err
	}
	pskRaw, err := psk.snapshot()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(pskRaw)
	return sk.newReader(readerInitArgs{
		r:            r,
		mode:         pqc.ModeStreamPSK,
		pskRaw:       pskRaw,
		aad:          aad,
		maxChunkSize: size,
	})
}

// Read authenticates frames and copies decrypted plaintext into p.
func (sr *StreamReader) Read(p []byte) (int, error) {
	if sr == nil || sr.cr == nil {
		return 0, pqc.ErrInvalidInput
	}
	return sr.cr.Read(p)
}

// Close wipes stream state without reading or closing the source.
// It returns pqc.ErrStreamIncomplete if verification stopped early.
func (sr *StreamReader) Close() error {
	if sr == nil || sr.cr == nil {
		return pqc.ErrInvalidInput
	}
	return sr.cr.Close()
}

// Abort wipes stream state without verifying the remaining input or closing the source.
func (sr *StreamReader) Abort() error {
	if sr == nil || sr.cr == nil {
		return nil
	}
	return sr.cr.Abort()
}

// VerifyEnd discards remaining plaintext and verifies the Final frame and input boundary.
func (sr *StreamReader) VerifyEnd() error {
	if sr == nil || sr.cr == nil {
		return pqc.ErrInvalidInput
	}
	return sr.cr.VerifyEnd()
}

// Complete reports whether the Final frame and input boundary have been verified.
func (sr *StreamReader) Complete() bool {
	return sr != nil && sr.cr != nil && sr.cr.Complete()
}
