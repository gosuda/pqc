package main

import (
	"bytes"
	"encoding"
	"fmt"
	"io"
	"slices"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

const wireChunk = 64 << 10

var (
	wireAAD   = []byte("Wire v3 archive AAD\x00\xff")
	wirePlain = []byte("Wire v3 archive payload\x00\x01\xff")
)

type wireFixture struct {
	Spec         pqc.SuiteSpec
	Keys         map[pqc.KeyKind][]byte
	Packets      map[pqc.Mode][]byte
	FullDelegate []byte
}

func (p *probe) boxCorpus(r *registry.Registry) {
	archive := readCompressed[[]wireFixture](p, archive{
		"suites/testdata/wire-v3-boxes.json.gz",
		"25494ef0eca278f2c9a6096f3d0e56a9465cb21fcc1f13cf17eae35e386591a8",
	})
	ids := [...]pqc.SuiteID{0x11, 0x12, 0x13, 0x1a, 0x31, 0x32, 0x33, 0x34, 0x35, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46}
	p.require(len(archive) == len(ids), "expected %d suites", len(ids))
	for i, f := range archive {
		p.scope = fmt.Sprintf("Wire v3/Box/%02x", ids[i])
		p.require(f.Spec.ID == ids[i], "unexpected archived suite %02x", f.Spec.ID)
		p.boxSuite(r, f)
	}
}

func (p *probe) boxSuite(r *registry.Registry, f wireFixture) {
	if f.Spec.ID == 0x1a {
		key := wireKey(p, f, pqc.KeyKindSymKey, secretbox.ParseDeterministicKey)
		defer key.Destroy()
		p.single(f, pqc.ModeSingle, key.Open, key.Seal)
		p.exact("deterministic packet", checked(key.Seal(wirePlain, wireAAD)).get(p), f.Packets[pqc.ModeSingle])
		return
	}
	e, ok := r.Lookup(f.Spec.ID)
	p.require(ok && e.Family == f.Spec.Family, "suite is not registered")
	switch e.Family {
	case pqc.FamilySecretBox:
		p.secretBox(e.SecretBox, f)
	case pqc.FamilySealBox:
		p.sealBox(e.SealBox, f)
	case pqc.FamilyAuthBox:
		p.authBox(e.AuthBox, f)
	default:
		p.require(false, "unexpected family %d", e.Family)
	}
}

func wireKey[K any](p *probe, f wireFixture, kind pqc.KeyKind, parse func([]byte) (K, error)) K {
	raw := f.Keys[kind]
	info := checked(pqc.InspectKey(raw)).get(p)
	p.require(info.Version == 3 && info.Family == f.Spec.Family && info.KeyKind == kind && info.SuiteID == f.Spec.ID,
		"wrong key identity for role %d", kind)
	key := checked(parse(raw)).get(p)
	switch k := any(key).(type) {
	case interface{ ExportBinary() ([]byte, error) }:
		p.exact("Wire private key export", checked(k.ExportBinary()).get(p), raw)
	case interface {
		encoding.BinaryMarshaler
		encoding.BinaryAppender
	}:
		p.exact("Wire public key marshal", checked(k.MarshalBinary()).get(p), raw)
		p.exact("Wire public key append", checked(k.AppendBinary([]byte{0x81, 0})).get(p), slices.Concat([]byte{0x81, 0}, raw))
	default:
		p.require(false, "missing key export for %T", key)
	}
	_, err := parse(raw[:len(raw)-1])
	p.reject(err, pqc.ErrInvalidKey)
	return key
}

func (p *probe) packetHeader(raw []byte, spec pqc.SuiteSpec, mode pqc.Mode) {
	info := checked(pqc.InspectPacket(raw)).get(p)
	p.require(info.Version == 3 && info.Family == spec.Family && info.Mode == mode && info.SuiteID == spec.ID,
		"unexpected packet header for mode %d", mode)
}

type singleOp func([]byte, []byte) ([]byte, error)

func (p *probe) single(f wireFixture, mode pqc.Mode, open, seal singleOp) {
	packet := f.Packets[mode]
	p.packetHeader(packet, f.Spec, mode)
	p.exact("archived one-shot payload", checked(open(packet, wireAAD)).get(p), wirePlain)
	got, err := open(packet, nil)
	p.reject(err, pqc.ErrOpenFailed)
	p.require(len(got) == 0, "one-shot leaked output with wrong AAD")
	fresh := checked(seal(wirePlain, wireAAD)).get(p)
	p.packetHeader(fresh, f.Spec, mode)
	p.equal("fresh one-shot payload", checked(open(fresh, wireAAD)).get(p), wirePlain)
}

type streamWriter interface {
	io.WriteCloser
	Rekey() error
	Abort() error
}

type streamReader interface {
	io.ReadCloser
	Complete() bool
	Abort() error
}

type streams struct {
	open func(io.Reader) streamReader
	seal func(io.Writer) streamWriter
}

func (p *probe) stream(f wireFixture, mode pqc.Mode, ops streams) {
	first := wirePlain
	if f.FullDelegate != nil && mode == pqc.ModeStream {
		first = bytes.Repeat([]byte{0xa5}, wireChunk)
	}
	want := slices.Concat(first, wirePlain)
	archived := f.Packets[mode]
	p.packetHeader(archived, f.Spec, mode)
	p.exact("archived stream payload", readStream(p, ops, archived), want)
	fresh := writeStream(p, ops, first)
	p.packetHeader(fresh, f.Spec, mode)
	p.equal("fresh stream payload", readStream(p, ops, fresh), want)
}

func readStream(p *probe, ops streams, packet []byte) []byte {
	r := ops.open(bytes.NewReader(packet))
	defer r.Abort()
	got := checked(io.ReadAll(r)).get(p)
	p.require(r.Complete(), "stream did not authenticate its final frame")
	p.check(r.Close())
	return got
}

func writeStream(p *probe, ops streams, first []byte) []byte {
	var buf bytes.Buffer
	w := ops.seal(&buf) //nolint:closer // Abort cleans up failed streams without emitting Final.
	defer w.Abort()
	p.require(checked(w.Write(first)).get(p) == len(first), "short first write")
	p.check(w.Rekey())
	p.require(checked(w.Write(wirePlain)).get(p) == len(wirePlain), "short second write")
	p.check(w.Close())
	return buf.Bytes()
}

func (p *probe) secretBox(s secretbox.Suite, f wireFixture) {
	k := wireKey(p, f, pqc.KeyKindSymKey, s.ParseKey)
	defer k.Destroy()
	p.single(f, pqc.ModeSingle, k.Open, k.Seal)
	p.stream(f, pqc.ModeStream, streams{
		open: func(r io.Reader) streamReader { return checked(k.NewReader(r, wireAAD)).get(p) },
		seal: func(w io.Writer) streamWriter { return checked(k.NewWriter(w, wireAAD)).get(p) },
	})
}

func (p *probe) sealBox(s sealbox.Suite, f wireFixture) {
	pk := wireKey(p, f, pqc.KeyKindSealPK, s.ParsePublicKey)
	sk := wireKey(p, f, pqc.KeyKindSealSK, s.ParsePrivateKey)
	defer sk.Destroy()
	p.equal("derived recipient key", checked(sk.PublicKey().MarshalBinary()).get(p), f.Keys[pqc.KeyKindSealPK])
	p.single(f, pqc.ModeSingle, sk.Open, pk.Seal)
	p.stream(f, pqc.ModeStream, streams{
		open: func(r io.Reader) streamReader { return checked(sk.NewReader(r, wireAAD)).get(p) },
		seal: func(w io.Writer) streamWriter { return checked(pk.NewWriter(w, wireAAD)).get(p) },
	})
	if f.Spec.ID == 0x33 || f.Spec.ID == 0x35 {
		p.sealPSK(f, sk, pk)
	}
}

func (p *probe) sealPSK(f wireFixture, sk *sealbox.PrivateKey, pk *sealbox.PublicKey) {
	psk := checked(sealbox.ImportPSK([]byte("release wire fixture PSK bytes!!"))).get(p)
	defer psk.Destroy()
	p.single(f, pqc.ModeSinglePSK, func(packet, aad []byte) ([]byte, error) {
		return sk.OpenWithPSK(psk, packet, aad)
	}, func(plain, aad []byte) ([]byte, error) {
		return pk.SealWithPSK(psk, plain, aad)
	})
	p.stream(f, pqc.ModeStreamPSK, streams{
		open: func(r io.Reader) streamReader { return checked(sk.NewReaderWithPSK(r, psk, wireAAD)).get(p) },
		seal: func(w io.Writer) streamWriter { return checked(pk.NewWriterWithPSK(w, psk, wireAAD)).get(p) },
	})
}

func (p *probe) authBox(s authbox.Suite, f wireFixture) {
	vk := wireKey(p, f, pqc.KeyKindAuthVK, s.ParseVerifyKey)
	sk := wireKey(p, f, pqc.KeyKindAuthSK, s.ParseSigningKey)
	defer sk.Destroy()
	pk := wireKey(p, f, pqc.KeyKindAuthRecipPK, s.ParseRecipientPublicKey)
	r := wireKey(p, f, pqc.KeyKindAuthRecipSK, s.ParseRecipientPrivateKey)
	defer r.Destroy()
	p.equal("derived verification key", checked(sk.VerifyKey().MarshalBinary()).get(p), f.Keys[pqc.KeyKindAuthVK])
	p.equal("derived recipient key", checked(r.PublicKey().MarshalBinary()).get(p), f.Keys[pqc.KeyKindAuthRecipPK])
	p.single(f, pqc.ModeSingle, func(packet, aad []byte) ([]byte, error) {
		return r.OpenFrom(vk, packet, aad)
	}, func(plain, aad []byte) ([]byte, error) {
		return sk.SealTo(pk, plain, aad)
	})
	ops := streams{
		open: func(src io.Reader) streamReader {
			return checked(r.NewReaderFromWithConfig(src, vk, wireAAD, authbox.ReaderConfig{MaxChunkSize: wireChunk})).get(p)
		},
		seal: func(w io.Writer) streamWriter {
			return checked(sk.NewWriterToWithConfig(w, pk, wireAAD, authbox.WriterConfig{ChunkSize: wireChunk})).get(p)
		},
	}
	p.stream(f, pqc.ModeStream, ops)
	if f.FullDelegate != nil {
		ops.seal = func(w io.Writer) streamWriter {
			cfg := authbox.WriterConfig{ChunkSize: wireChunk, EphemeralDelegate: true}
			return checked(sk.NewWriterToWithConfig(w, pk, wireAAD, cfg)).get(p)
		}
		p.stream(f, pqc.ModeStreamDelegate, ops)
		p.packetHeader(f.FullDelegate, f.Spec, pqc.ModeStreamDelegate)
		want := append(bytes.Repeat([]byte{0xa5}, wireChunk), wirePlain...)
		p.exact("archived full delegate stream payload", readStream(p, ops, f.FullDelegate), want)
	}
}
