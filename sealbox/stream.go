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

type streamConfig struct {
	chunkSize    int
	hasChunkSize bool
}

type resolvedStreamConfig struct {
	chunkSize    uint32
	hasChunkSize bool
}

// StreamOption configures optional parameters for sealbox OAE2 STREAM writers and readers.
type StreamOption func(*streamConfig) error

// WithChunkSize sets the plaintext chunk length in bytes (1 KiB..1 MiB, default 64 KiB)
// for writers. When passed to NewReader or NewReaderWithPSK, it enforces an upper cap
// on the stream header's chunk size and rejects headers exceeding n with pqc.ErrInvalidInput.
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
	if args.w == nil {
		return nil, pqc.ErrInvalidInput
	}
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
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
func (pk *PublicKey) NewWriter(w io.Writer, aad []byte, opts ...StreamOption) (*StreamWriter, error) {
	cfg, err := resolveStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	return pk.newWriter(writerInitArgs{
		w:         w,
		mode:      pqc.ModeStream,
		aad:       aad,
		chunkSize: cfg.chunkSize,
	})
}

// NewWriterWithPSK writes a PSK-authenticated v3 sealstream header (ModeStreamPSK = 0x3) to w
// and returns a streaming writer with early and final PSK confirmation.
func (pk *PublicKey) NewWriterWithPSK(w io.Writer, psk *PSK, aad []byte, opts ...StreamOption) (*StreamWriter, error) {
	cfg, err := resolveStreamConfig(opts...)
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
		chunkSize: cfg.chunkSize,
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

// Destroy aborts the stream without emitting FrameFinal and wipes all buffered plaintext and key material.
func (sw *StreamWriter) Destroy() {
	if sw == nil || sw.cw == nil {
		return
	}
	sw.cw.Destroy()
}

// StreamReader decrypts and authenticates a sealstream produced by NewWriter or NewWriterWithPSK.
type StreamReader struct {
	noCopy noCopy
	cr     *boxaead.ChunkReader
}

type readerInitArgs struct {
	r      io.Reader
	mode   pqc.Mode
	pskRaw []byte
	aad    []byte
	cfg    resolvedStreamConfig
}

func (sk *PrivateKey) openStreamHeader(hdr []byte, res wire.StreamHeaderResult, args readerInitArgs) ([48]byte, error) {
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], res.ChunkSize)

	sk.mu.RLock()
	if sk.destroyed {
		sk.mu.RUnlock()
		return [48]byte{}, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		sk.mu.RUnlock()
		return [48]byte{}, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(sk.raw, res.EncOrSalt, cascade.HeaderParams{
		Header2:   hdr[:wire.StartHeaderSize],
		UserAAD:   args.aad,
		ChunkSize: csBuf[:],
		PSK:       args.pskRaw,
	})
	sk.mu.RUnlock()
	if err != nil {
		return [48]byte{}, err
	}
	rootKey, noncePrefix := or.State.DeriveStreamRoot()
	or.Destroy()

	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])
	subtleext.Clear32(&rootKey)
	subtleext.ClearBytes(noncePrefix[:])
	return streamKey, nil
}

func (sk *PrivateKey) newReader(args readerInitArgs) (*StreamReader, error) {
	if args.r == nil {
		return nil, pqc.ErrInvalidInput
	}
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	if err := boxaead.CheckRuntimeSupport(spec.AEAD); err != nil {
		return nil, err
	}
	hdr, res, err := boxaead.ReadValidatedStreamHeader(args.r, args.mode, spec)
	if err != nil {
		return nil, err
	}
	if args.cfg.hasChunkSize && res.ChunkSize > args.cfg.chunkSize {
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

// NewReader reads and validates an anonymous v3 sealstream header (ModeStream = 0x1) from r.
// If WithChunkSize(n) is supplied, headers advertising a chunk size above n are rejected with pqc.ErrInvalidInput.
func (sk *PrivateKey) NewReader(r io.Reader, aad []byte, opts ...StreamOption) (*StreamReader, error) {
	cfg, err := resolveStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	return sk.newReader(readerInitArgs{
		r:    r,
		mode: pqc.ModeStream,
		aad:  aad,
		cfg:  cfg,
	})
}

// NewReaderWithPSK reads and validates a PSK-mode v3 sealstream header (ModeStreamPSK = 0x3) from r.
// Wrong PSKs fail early before PQ decapsulation and return uniform ErrOpenFailed.
// If WithChunkSize(n) is supplied, headers advertising a chunk size above n are rejected with pqc.ErrInvalidInput.
func (sk *PrivateKey) NewReaderWithPSK(r io.Reader, psk *PSK, aad []byte, opts ...StreamOption) (*StreamReader, error) {
	cfg, err := resolveStreamConfig(opts...)
	if err != nil {
		return nil, err
	}
	pskRaw, err := psk.snapshot()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(pskRaw)
	return sk.newReader(readerInitArgs{
		r:      r,
		mode:   pqc.ModeStreamPSK,
		pskRaw: pskRaw,
		aad:    aad,
		cfg:    cfg,
	})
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
