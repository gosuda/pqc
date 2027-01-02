package main

import (
	"bytes"
	"encoding"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

type reader interface {
	io.ReadCloser
	Complete() bool
	VerifyEnd() error
	Abort() error
}

type writer interface {
	io.WriteCloser
	Rekey() error
	Abort() error
}

// Preserve a genuinely nil result at the interface boundary.
func asReader[T any, R interface {
	*T
	reader
}](r R, err error) (reader, error) {
	if r == nil {
		return nil, err
	}
	return r, err
}

func asWriter[T any, W interface {
	*T
	writer
}](w W, err error) (writer, error) {
	if w == nil {
		return nil, err
	}
	return w, err
}

type box struct {
	seal, open                                func([]byte, []byte) ([]byte, error)
	appendSeal, appendOpen                    func([]byte, []byte, []byte) ([]byte, error)
	newWriter                                 func(io.Writer, []byte, int) (writer, error)
	newReader                                 func(io.Reader, []byte, int) (reader, error)
	encrypt                                   func(io.Writer, io.Reader, []byte, int) error
	decrypt                                   func(io.Writer, io.Reader, []byte) error
	commit                                    func(pqc.CommitWriter, io.Reader, []byte) error
	suiteSupport, sendSupport, receiveSupport func(pqc.Operation) pqc.OperationSupport
}

type fixture struct {
	Spec struct{ ID pqc.SuiteID }
	Keys map[pqc.KeyKind][]byte
}

type profile struct {
	bind      func(mode string, wrong string) box
	keyChecks func() bool
	minChunk  int
}

func must[T any](value T, err error) T {
	if err != nil {
		panic("public fixture setup failed: " + status(err))
	}
	return value
}

func require(ok bool) {
	if !ok {
		panic("public fixture setup did not match")
	}
}

type privateKey interface {
	ExportBinary() ([]byte, error)
	Destroy()
}

type publicKey interface {
	MarshalBinary() ([]byte, error)
	AppendBinary([]byte) ([]byte, error)
}

func rejectsKeyHeader[T any](parse func([]byte) (T, error), encoded []byte) bool {
	adjusted := bytes.Clone(encoded)
	defer clear(adjusted)
	_, short := parse(adjusted[:1])
	adjusted[0] ^= 0x10
	_, version := parse(adjusted)
	adjusted[0] = 0x30 | (encoded[0]+1)&0x0f
	_, role := parse(adjusted)
	adjusted[0] = encoded[0]
	adjusted[1] = 0x11
	if encoded[1] == 0x11 {
		adjusted[1] = 0x12
	}
	_, suite := parse(adjusted)
	return status(short) == "invalid_key" && status(version) == "invalid_key" &&
		status(role) == "invalid_key" && status(suite) == "suite_mismatch"
}

func privateRoundTrip[T privateKey](key T, parse func([]byte) (T, error), archived []byte) bool {
	encoded, err := key.ExportBinary()
	defer clear(encoded)
	if err != nil || (archived != nil && !bytes.Equal(encoded, archived)) || !rejectsKeyHeader(parse, encoded) {
		return false
	}
	if _, ok := any(key).(encoding.BinaryMarshaler); ok {
		return false
	}
	if _, ok := any(key).(encoding.BinaryAppender); ok {
		return false
	}
	parsed, err := parse(encoded)
	if err != nil {
		return false
	}
	defer parsed.Destroy()
	// Parsing must copy; destroying or mutating exports must not change either key.
	original := bytes.Clone(encoded)
	defer clear(original)
	clear(encoded)
	a, ea := parsed.ExportBinary()
	defer clear(a)
	b, eb := key.ExportBinary()
	defer clear(b)
	parsed.Destroy()
	after, destroyed := parsed.ExportBinary()
	defer clear(after)
	return ea == nil && eb == nil && bytes.Equal(a, original) && bytes.Equal(b, original) &&
		len(after) == 0 && status(destroyed) == "key_destroyed"
}

func publicRoundTrip[T publicKey](key T, parse func([]byte) (T, error), archived []byte) bool {
	encoded, err := key.MarshalBinary()
	if err != nil || !bytes.Equal(encoded, archived) || !rejectsKeyHeader(parse, encoded) {
		return false
	}
	parsed, err := parse(encoded)
	if err != nil {
		return false
	}
	clear(encoded)
	out, err := parsed.AppendBinary([]byte{0x5a})
	return err == nil && len(out) == len(archived)+1 && out[0] == 0x5a && bytes.Equal(out[1:], archived)
}

func secretProfile(f fixture) profile {
	s := must(secretbox.SuiteByID(f.Spec.ID))
	encoded := f.Keys[pqc.KeyKindSymKey]
	k := must(s.ParseKey(encoded))
	wrong := must(s.GenerateKey())
	return profile{
		minChunk: 1024,
		keyChecks: func() bool {
			raw := must(k.ExportRaw())
			defer clear(raw)
			imported := must(s.ImportKey(raw))
			defer imported.Destroy()
			clear(raw)
			return privateRoundTrip(imported, s.ParseKey, encoded) && privateRoundTrip(wrong, s.ParseKey, nil)
		},
		bind: func(_ string, fault string) box {
			r := k
			if fault == "key" {
				r = wrong
			}
			return box{
				seal: k.Seal, open: r.Open, appendSeal: k.AppendSeal, appendOpen: r.AppendOpen,
				suiteSupport: s.Support, sendSupport: k.Support, receiveSupport: r.Support,
				encrypt: func(w io.Writer, src io.Reader, a []byte, n int) error {
					return k.EncryptToWithConfig(w, src, a, secretbox.WriterConfig{ChunkSize: n})
				},
				decrypt: r.DecryptTo, commit: r.DecryptAndCommit,
				newWriter: func(w io.Writer, aad []byte, size int) (writer, error) {
					return asWriter(k.NewWriterWithConfig(w, aad, secretbox.WriterConfig{ChunkSize: size}))
				},
				newReader: func(src io.Reader, aad []byte, max int) (reader, error) {
					return asReader(r.NewReaderWithConfig(src, aad, secretbox.ReaderConfig{MaxChunkSize: max}))
				},
			}
		},
	}
}

func sealProfile(f fixture) profile {
	s := must(sealbox.SuiteByID(f.Spec.ID))
	skBytes, pkBytes := f.Keys[pqc.KeyKindSealSK], f.Keys[pqc.KeyKindSealPK]
	k := must(s.ParsePrivateKey(skBytes))
	pk := must(s.ParsePublicKey(pkBytes))
	wrong := must(s.GenerateKey())
	// Use the PSK from the Wire v3 corpus, also for these baseline PSK
	// modes for which the archive has no packets.
	pskBytes := []byte("release wire fixture PSK bytes!!")
	psk := must(sealbox.ImportPSK(pskBytes))
	pskBytes[0] ^= 1
	badPSK := must(sealbox.ImportPSK(pskBytes))
	clear(pskBytes)
	return profile{
		minChunk: 1024,
		keyChecks: func() bool {
			return privateRoundTrip(k, s.ParsePrivateKey, skBytes) && privateRoundTrip(wrong, s.ParsePrivateKey, nil) &&
				publicRoundTrip(k.PublicKey(), s.ParsePublicKey, pkBytes)
		},
		bind: func(mode string, fault string) box {
			r := k
			if fault == "key" {
				r = wrong
			}
			if mode == "psk" {
				incoming := psk
				if fault == "psk" {
					incoming = badPSK
				}
				enc, dec := pk.WithPSK(psk), r.WithPSK(incoming)
				return box{
					seal:         func(p, a []byte) ([]byte, error) { return pk.SealWithPSK(psk, p, a) },
					open:         func(c, a []byte) ([]byte, error) { return r.OpenWithPSK(incoming, c, a) },
					appendSeal:   func(d, p, a []byte) ([]byte, error) { return pk.AppendSealWithPSK(d, psk, p, a) },
					appendOpen:   func(d, c, a []byte) ([]byte, error) { return r.AppendOpenWithPSK(d, incoming, c, a) },
					suiteSupport: s.Support,
					sendSupport: func(op pqc.Operation) pqc.OperationSupport {
						if op == pqc.OpNewWriter {
							return enc.Support(op)
						}
						return pk.Support(op)
					},
					receiveSupport: func(op pqc.Operation) pqc.OperationSupport {
						if op == pqc.OpNewReader {
							return dec.Support(op)
						}
						return r.Support(op)
					},
					encrypt: func(w io.Writer, src io.Reader, a []byte, n int) error {
						return enc.EncryptToWithConfig(w, src, a, sealbox.WriterConfig{ChunkSize: n})
					},
					decrypt: dec.DecryptTo, commit: dec.DecryptAndCommit,
					newWriter: func(w io.Writer, aad []byte, size int) (writer, error) {
						return asWriter(pk.NewWriterWithPSKWithConfig(w, psk, aad, sealbox.WriterConfig{ChunkSize: size}))
					},
					newReader: func(src io.Reader, aad []byte, max int) (reader, error) {
						return asReader(r.NewReaderWithPSKWithConfig(src, incoming, aad, sealbox.ReaderConfig{MaxChunkSize: max}))
					},
				}
			}
			return box{
				seal: pk.Seal, open: r.Open, appendSeal: pk.AppendSeal, appendOpen: r.AppendOpen,
				suiteSupport: s.Support, sendSupport: pk.Support, receiveSupport: r.Support,
				encrypt: func(w io.Writer, src io.Reader, a []byte, n int) error {
					return pk.EncryptToWithConfig(w, src, a, sealbox.WriterConfig{ChunkSize: n})
				},
				decrypt: r.DecryptTo, commit: r.DecryptAndCommit,
				newWriter: func(w io.Writer, aad []byte, size int) (writer, error) {
					return asWriter(pk.NewWriterWithConfig(w, aad, sealbox.WriterConfig{ChunkSize: size}))
				},
				newReader: func(src io.Reader, aad []byte, max int) (reader, error) {
					return asReader(r.NewReaderWithConfig(src, aad, sealbox.ReaderConfig{MaxChunkSize: max}))
				},
			}
		},
	}
}

func authProfile(f fixture) profile {
	s := must(authbox.SuiteByID(f.Spec.ID))
	skBytes, vkBytes := f.Keys[pqc.KeyKindAuthSK], f.Keys[pqc.KeyKindAuthVK]
	rskBytes, rpkBytes := f.Keys[pqc.KeyKindAuthRecipSK], f.Keys[pqc.KeyKindAuthRecipPK]
	sk := must(s.ParseSigningKey(skBytes))
	vk := must(s.ParseVerifyKey(vkBytes))
	k := must(s.ParseRecipientPrivateKey(rskBytes))
	pk := must(s.ParseRecipientPublicKey(rpkBytes))
	wrong := must(s.GenerateRecipientKey())
	wrongSigner := must(s.GenerateSigningKey())
	return profile{
		minChunk: 64 << 10,
		keyChecks: func() bool {
			return privateRoundTrip(sk, s.ParseSigningKey, skBytes) && privateRoundTrip(wrongSigner, s.ParseSigningKey, nil) &&
				privateRoundTrip(k, s.ParseRecipientPrivateKey, rskBytes) && privateRoundTrip(wrong, s.ParseRecipientPrivateKey, nil) &&
				publicRoundTrip(sk.VerifyKey(), s.ParseVerifyKey, vkBytes) && publicRoundTrip(k.PublicKey(), s.ParseRecipientPublicKey, rpkBytes)
		},
		bind: func(mode string, fault string) box {
			r, v := k, vk
			if fault == "key" {
				r = wrong
			}
			if fault == "sender" {
				v = wrongSigner.VerifyKey()
			}
			enc, dec := sk.WithRecipient(pk), r.WithSender(v)
			return box{
				seal:         func(p, a []byte) ([]byte, error) { return sk.SealTo(pk, p, a) },
				open:         func(c, a []byte) ([]byte, error) { return r.OpenFrom(v, c, a) },
				appendSeal:   func(d, p, a []byte) ([]byte, error) { return sk.AppendSealTo(d, pk, p, a) },
				appendOpen:   func(d, c, a []byte) ([]byte, error) { return r.AppendOpenFrom(d, v, c, a) },
				suiteSupport: s.Support, sendSupport: sk.Support, receiveSupport: r.Support,
				encrypt: func(w io.Writer, src io.Reader, a []byte, n int) error {
					return enc.EncryptToWithConfig(w, src, a, authbox.WriterConfig{ChunkSize: n, EphemeralDelegate: mode == "delegate"})
				},
				decrypt: dec.DecryptTo, commit: dec.DecryptAndCommit,
				newWriter: func(w io.Writer, aad []byte, size int) (writer, error) {
					return asWriter(sk.NewWriterToWithConfig(w, pk, aad, authbox.WriterConfig{ChunkSize: size, EphemeralDelegate: mode == "delegate"}))
				},
				newReader: func(src io.Reader, aad []byte, max int) (reader, error) {
					return asReader(r.NewReaderFromWithConfig(src, v, aad, authbox.ReaderConfig{MaxChunkSize: max}))
				},
			}
		},
	}
}
