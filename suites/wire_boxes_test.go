package suites_test

import (
	"bytes"
	"errors"
	"io"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

const wireChunk = 64 << 10

type wireStreamReader interface {
	io.ReadCloser
	VerifyEnd() error
	Complete() bool
	Abort() error
}

type wireStreamWriter interface {
	io.WriteCloser
	Rekey() error
	Abort() error
}

type (
	wireOpenStream func(r io.Reader, aad []byte) (wireStreamReader, error)
	wireOpenSingle func(packet, aad []byte) ([]byte, error)
)

func wireReader[T any, R interface {
	*T
	wireStreamReader
}](r R, err error) (wireStreamReader, error) {
	if r == nil {
		return nil, err
	}
	return r, err
}

func checkWireBox(t *testing.T, r *registry.Registry, f wireFixture) {
	t.Helper()
	if f.Spec.ID == 0x1a {
		k := wireKey(t, f, pqc.KeyKindSymKey, secretbox.ParseDeterministicKey)
		checkWireSingle(t, f, pqc.ModeSingle, k.Open)
		wireEqual(t, "deterministic seal", wireOK(k.Seal(wirePlain, wireAAD)).must(t), f.Packets[pqc.ModeSingle])
		return
	}
	e, ok := r.Lookup(f.Spec.ID)
	if !ok || e.Family != f.Spec.Family {
		t.Fatalf("fixture has no suite binding: %02x", f.Spec.ID)
	}
	switch e.Family {
	case pqc.FamilySecretBox:
		checkWireSecretBox(t, e.SecretBox, f)
	case pqc.FamilySealBox:
		checkWireSealBox(t, e.SealBox, f)
	case pqc.FamilyAuthBox:
		checkWireAuthBox(t, e.AuthBox, f)
	default:
		t.Fatalf("unexpected box family %v", e.Family)
	}
}

func checkWireSecretBox(t *testing.T, s secretbox.Suite, f wireFixture) {
	t.Helper()
	k := wireKey(t, f, pqc.KeyKindSymKey, s.ParseKey)
	checkWireSingle(t, f, pqc.ModeSingle, k.Open)
	checkWireStream(t, f, pqc.ModeStream, func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(k.NewReaderWithConfig(r, aad, secretbox.ReaderConfig{MaxChunkSize: wireChunk}))
	})
}

func checkWireSealBox(t *testing.T, s sealbox.Suite, f wireFixture) {
	t.Helper()
	wireKey(t, f, pqc.KeyKindSealPK, s.ParsePublicKey)
	k := wireKey(t, f, pqc.KeyKindSealSK, s.ParsePrivateKey)
	wireEqual(t, "derived recipient public key", wireOK(k.PublicKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindSealPK])
	checkWireSingle(t, f, pqc.ModeSingle, k.Open)
	checkWireStream(t, f, pqc.ModeStream, func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(k.NewReaderWithConfig(r, aad, sealbox.ReaderConfig{MaxChunkSize: wireChunk}))
	})
	if f.Spec.ID == 0x33 || f.Spec.ID == 0x35 {
		checkWireSealPSK(t, f, k)
	}
}

func checkWireSealPSK(t *testing.T, f wireFixture, k *sealbox.PrivateKey) {
	t.Helper()
	psk := wireOK(sealbox.ImportPSK(wirePSKBytes)).must(t)
	defer psk.Destroy()
	checkWireSingle(t, f, pqc.ModeSinglePSK, func(packet, aad []byte) ([]byte, error) {
		return k.OpenWithPSK(psk, packet, aad)
	})
	checkWireStream(t, f, pqc.ModeStreamPSK, func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(k.NewReaderWithPSKWithConfig(r, psk, aad, sealbox.ReaderConfig{MaxChunkSize: wireChunk}))
	})
	wireRejectSingle(t, "anonymous open of a PSK packet", wireOK(k.Open(f.Packets[pqc.ModeSinglePSK], wireAAD)), pqc.ErrOpenFailed)
	wireRejectStreamHeader(t, "anonymous open of a PSK stream",
		wireOK(wireReader(k.NewReader(bytes.NewReader(f.Packets[pqc.ModeStreamPSK]), wireAAD))), pqc.ErrOpenFailed)
}

func checkWireAuthBox(t *testing.T, s authbox.Suite, f wireFixture) {
	t.Helper()
	vk := wireKey(t, f, pqc.KeyKindAuthVK, s.ParseVerifyKey)
	sign := wireKey(t, f, pqc.KeyKindAuthSK, s.ParseSigningKey)
	wireKey(t, f, pqc.KeyKindAuthRecipPK, s.ParseRecipientPublicKey)
	r := wireKey(t, f, pqc.KeyKindAuthRecipSK, s.ParseRecipientPrivateKey)
	wireEqual(t, "derived verify key", wireOK(sign.VerifyKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindAuthVK])
	wireEqual(t, "derived recipient public key", wireOK(r.PublicKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindAuthRecipPK])
	checkWireSingle(t, f, pqc.ModeSingle, func(packet, aad []byte) ([]byte, error) {
		return r.OpenFrom(vk, packet, aad)
	})
	open := func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(r.NewReaderFromWithConfig(src, vk, aad, authbox.ReaderConfig{MaxChunkSize: wireChunk}))
	}
	checkWireStream(t, f, pqc.ModeStream, open)
	if wireSLH(f.Spec.ID) {
		checkWireStream(t, f, pqc.ModeStreamDelegate, open)
	}
}

func wireSLH(id pqc.SuiteID) bool { return id == 0x44 || id == 0x45 }

func checkWireSingle(t *testing.T, f wireFixture, mode pqc.Mode, open wireOpenSingle) {
	t.Helper()
	packet := wirePacket(t, f, mode)
	wireEqual(t, "archived single-shot plaintext", wireOK(open(packet, wireAAD)).must(t), wirePlain)
	wireRejectSingle(t, "missing AAD", wireOK(open(packet, nil)), pqc.ErrOpenFailed)
	wireRejectSingle(t, "v2 packet", wireOK(open(wireV2(packet), wireAAD)), pqc.ErrUnsupportedSuite)
	wireRejectSingle(t, "truncated packet", wireOK(open(packet[:len(packet)-1], wireAAD)), pqc.ErrOpenFailed)
}

func wireRejectSingle(t *testing.T, what string, got wireResult[[]byte], want error) {
	t.Helper()
	if len(got.value) != 0 || !errors.Is(got.err, want) {
		t.Fatalf("%s: got %d plaintext bytes and %v, want no bytes and %v", what, len(got.value), got.err, want)
	}
}

func wireStreamFirst(id pqc.SuiteID, mode pqc.Mode) []byte {
	if wireSLH(id) && mode == pqc.ModeStream {
		return bytes.Repeat([]byte{0xa5}, wireChunk)
	}
	return wirePlain
}

func checkWireStream(t *testing.T, f wireFixture, mode pqc.Mode, open wireOpenStream) {
	t.Helper()
	packet := wirePacket(t, f, mode)
	first := wireStreamFirst(f.Spec.ID, mode)
	want := slices.Concat(first, wirePlain)
	got, err := readWireStream(open, packet, wireAAD)
	wireNoError(t, err)
	wireEqual(t, "archived stream plaintext", got, want)
	wireRejectSingle(t, "missing stream AAD", wireOK(readWireStream(open, packet, nil)), pqc.ErrOpenFailed)
	wireRejectStreamHeader(t, "v2 stream", wireOK(open(bytes.NewReader(wireV2(packet)), wireAAD)), pqc.ErrUnsupportedSuite)
	got, err = readWireStream(open, packet[:len(packet)-1], wireAAD)
	if !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated stream mode %d: %v, want ErrTruncatedStream", mode, err)
	}
	wireEqual(t, "authenticated prefix before the truncated final frame", got, first)
}

func readWireStream(open wireOpenStream, packet, aad []byte) ([]byte, error) {
	r, err := open(bytes.NewReader(packet), aad)
	if r != nil {
		defer r.Abort()
	}
	if err != nil {
		return nil, err
	}
	out, err := io.ReadAll(r)
	if r.Complete() != (err == nil) || !errors.Is(r.Close(), err) || !errors.Is(r.VerifyEnd(), err) {
		return nil, errors.New("stream completion disagrees with authenticated read")
	}
	return out, err
}

func wireRejectStreamHeader(t *testing.T, what string, got wireResult[wireStreamReader], want error) {
	t.Helper()
	if got.value != nil {
		_ = got.value.Abort()
	}
	if got.value != nil || !errors.Is(got.err, want) {
		t.Fatalf("%s: got reader=%t and %v, want nil reader and %v", what, got.value != nil, got.err, want)
	}
}
