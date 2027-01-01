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
	io.Reader
	Destroy()
}

type wireStreamWriter interface {
	io.WriteCloser
	Rekey() error
	Destroy()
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
		k := wireKey(t, f, pqc.KeyKindSymKey, secretbox.UnmarshalDeterministicKey)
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
	k := wireKey(t, f, pqc.KeyKindSymKey, s.UnmarshalKey)
	checkWireSingle(t, f, pqc.ModeSingle, k.Open)
	checkWireStream(t, f, pqc.ModeStream, func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(k.NewReader(r, aad, secretbox.WithChunkSize(wireChunk)))
	})
}

func checkWireSealBox(t *testing.T, s sealbox.Suite, f wireFixture) {
	t.Helper()
	wireKey(t, f, pqc.KeyKindSealPK, s.UnmarshalPublicKey)
	k := wireKey(t, f, pqc.KeyKindSealSK, s.UnmarshalPrivateKey)
	wireEqual(t, "derived recipient public key", wireOK(k.PublicKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindSealPK])
	checkWireSingle(t, f, pqc.ModeSingle, k.Open)
	checkWireStream(t, f, pqc.ModeStream, func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(k.NewReader(r, aad, sealbox.WithChunkSize(wireChunk)))
	})
	if f.Spec.ID == 0x33 || f.Spec.ID == 0x35 {
		checkWireSealPSK(t, f, k)
	}
}

func checkWireSealPSK(t *testing.T, f wireFixture, k *sealbox.PrivateKey) {
	t.Helper()
	psk := wireOK(sealbox.NewPSK(wirePSKBytes)).must(t)
	defer psk.Destroy()
	checkWireSingle(t, f, pqc.ModeSinglePSK, func(packet, aad []byte) ([]byte, error) {
		return k.OpenWithPSK(psk, packet, aad)
	})
	checkWireStream(t, f, pqc.ModeStreamPSK, func(r io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(k.NewReaderWithPSK(r, psk, aad, sealbox.WithChunkSize(wireChunk)))
	})
	wireRejectSingle(t, "anonymous open of a PSK packet", wireOK(k.Open(f.Packets[pqc.ModeSinglePSK], wireAAD)), pqc.ErrOpenFailed)
	wireRejectStreamHeader(t, "anonymous open of a PSK stream",
		wireOK(wireReader(k.NewReader(bytes.NewReader(f.Packets[pqc.ModeStreamPSK]), wireAAD))), pqc.ErrOpenFailed)
}

func checkWireAuthBox(t *testing.T, s authbox.Suite, f wireFixture) {
	t.Helper()
	vk := wireKey(t, f, pqc.KeyKindAuthVK, s.UnmarshalVerifyKey)
	sign := wireKey(t, f, pqc.KeyKindAuthSK, s.UnmarshalSigningKey)
	wireKey(t, f, pqc.KeyKindAuthRecipPK, s.UnmarshalRecipientPublicKey)
	r := wireKey(t, f, pqc.KeyKindAuthRecipSK, s.UnmarshalRecipientPrivateKey)
	wireEqual(t, "derived verify key", wireOK(sign.VerifyKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindAuthVK])
	wireEqual(t, "derived recipient public key", wireOK(r.PublicKey().MarshalBinary()).must(t), f.Keys[pqc.KeyKindAuthRecipPK])
	checkWireSingle(t, f, pqc.ModeSingle, func(packet, aad []byte) ([]byte, error) {
		return r.OpenFrom(vk, packet, aad)
	})
	checkWireStream(t, f, pqc.ModeStream, func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(r.NewReaderFrom(src, vk, aad, authbox.WithChunkSize(wireChunk)))
	})
	if wireSLH(f.Spec.ID) {
		checkWireStream(t, f, pqc.ModeStreamDelegate, func(src io.Reader, aad []byte) (wireStreamReader, error) {
			return wireReader(r.NewReaderFrom(src, vk, aad, authbox.WithEphemeralDelegate(), authbox.WithChunkSize(wireChunk)))
		})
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
		defer r.Destroy()
	}
	if err != nil {
		return nil, err
	}
	return io.ReadAll(r)
}

func wireRejectStreamHeader(t *testing.T, what string, got wireResult[wireStreamReader], want error) {
	t.Helper()
	if got.value != nil {
		got.value.Destroy()
	}
	if got.value != nil || !errors.Is(got.err, want) {
		t.Fatalf("%s: got reader=%t and %v, want nil reader and %v", what, got.value != nil, got.err, want)
	}
}
