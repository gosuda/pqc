package suites_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"slices"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/suites"
)

// The limit applies to the whole packet, including the cascade, delegation,
// frame headers, and signatures, not just to the 64 KiB plaintext chunk.
const maxInput = 256 << 10

type fuzzV3Profile struct {
	seeds [][]byte
	run   func(*testing.T, []byte)
}

func FuzzV3Profiles(f *testing.F) {
	targets := collectFuzzV3Profiles(f)
	if len(targets) != 11 {
		f.Fatalf("got %d wire fuzz profiles, want 11", len(targets))
	}
	for i, profile := range targets {
		for _, packet := range profile.seeds {
			f.Add(uint8(i), packet)
		}
	}
	f.Fuzz(func(t *testing.T, profile uint8, packet []byte) {
		if len(packet) <= maxInput {
			targets[int(profile)%len(targets)].run(t, packet)
		}
	})
}

func collectFuzzV3Profiles(f *testing.F) []fuzzV3Profile {
	f.Helper()
	r := registry.NewDefault()
	wireNoError(f, r.Add(suites.All()...))
	var targets []fuzzV3Profile
	for _, box := range loadWireFixtures(f, wireBoxesFile) {
		id := box.Spec.ID
		switch {
		case id == 0x34 || id == 0x35:
			targets = append(targets, fuzzV3SealBox(f, r, box)...)
		case wireSLH(id):
			targets = append(targets, fuzzV3AuthBox(f, r, box)...)
		}
	}
	for _, history := range decodeWireFixture[[]wireCascadeFixture](f, wireCascadeFile) {
		if id := history.Spec.ID; id == 0x24 || id == 0x25 {
			targets = append(targets, fuzzV3Cascade(f, r, history))
		}
	}
	return targets
}

func fuzzV3SealBox(f *testing.F, r *registry.Registry, box wireFixture) []fuzzV3Profile {
	f.Helper()
	s, ok := r.LookupSealBox(box.Spec.ID)
	if !ok {
		f.Fatalf("missing SealBox suite %02x", box.Spec.ID)
	}
	raw := box.Keys[pqc.KeyKindSealSK]
	key := wireOK(s.UnmarshalPrivateKey(raw)).must(f)
	f.Cleanup(key.Destroy)
	wrong := wireOK(s.UnmarshalPrivateKey(fuzzV3OtherKey(raw))).must(f)
	defer wrong.Destroy()
	packet := box.Packets[pqc.ModeStream]
	checkFuzzV3Stream(f, func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(wrong.NewReader(src, aad, sealbox.WithChunkSize(wireChunk)))
	}, packet, &fuzzV3StreamCase{err: pqc.ErrOpenFailed})

	out := []fuzzV3Profile{newFuzzV3Stream(f, fuzzV3StreamSeed{spec: box.Spec, packet: packet, first: wirePlain},
		func(src io.Reader, aad []byte) (wireStreamReader, error) {
			return wireReader(key.NewReader(src, aad, sealbox.WithChunkSize(wireChunk)))
		})}
	if box.Spec.ID == 0x35 {
		psk := wireOK(sealbox.NewPSK(wirePSKBytes)).must(f)
		f.Cleanup(psk.Destroy)
		seed := fuzzV3StreamSeed{spec: box.Spec, packet: box.Packets[pqc.ModeStreamPSK], first: wirePlain}
		out = append(out, newFuzzV3Stream(f, seed,
			func(src io.Reader, aad []byte) (wireStreamReader, error) {
				return wireReader(key.NewReaderWithPSK(src, psk, aad, sealbox.WithChunkSize(wireChunk)))
			}))
	}
	return out
}

func fuzzV3AuthBox(f *testing.F, r *registry.Registry, box wireFixture) []fuzzV3Profile {
	f.Helper()
	s, ok := r.LookupAuthBox(box.Spec.ID)
	if !ok {
		f.Fatalf("missing AuthBox suite %02x", box.Spec.ID)
	}
	vk := wireOK(s.UnmarshalVerifyKey(box.Keys[pqc.KeyKindAuthVK])).must(f)
	raw := box.Keys[pqc.KeyKindAuthRecipSK]
	key := wireOK(s.UnmarshalRecipientPrivateKey(raw)).must(f)
	f.Cleanup(key.Destroy)
	wrong := wireOK(s.UnmarshalRecipientPrivateKey(fuzzV3OtherKey(raw))).must(f)
	defer wrong.Destroy()
	direct := box.Packets[pqc.ModeStream]
	checkFuzzV3Stream(f, func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(wrong.NewReaderFrom(src, vk, aad, authbox.WithChunkSize(wireChunk)))
	}, direct, &fuzzV3StreamCase{err: pqc.ErrOpenFailed})

	full := wireStreamFirst(box.Spec.ID, pqc.ModeStream)
	openDirect := func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(key.NewReaderFrom(src, vk, aad, authbox.WithChunkSize(wireChunk)))
	}
	openDelegate := func(src io.Reader, aad []byte) (wireStreamReader, error) {
		return wireReader(key.NewReaderFrom(src, vk, aad, authbox.WithChunkSize(wireChunk), authbox.WithEphemeralDelegate()))
	}
	return []fuzzV3Profile{
		newFuzzV3Stream(f, fuzzV3StreamSeed{box.Spec, direct, full, false}, openDirect),
		newFuzzV3Stream(f, fuzzV3StreamSeed{box.Spec, box.Packets[pqc.ModeStreamDelegate], wirePlain, true}, openDelegate),
		newFuzzV3Stream(f, fuzzV3StreamSeed{box.Spec, box.FullDelegate, full, true}, openDelegate),
	}
}

func fuzzV3OtherKey(raw []byte) []byte {
	other := bytes.Clone(raw)
	other[2] ^= 1
	return other
}

type fuzzV3StreamCase struct {
	packet []byte
	plain  []byte
	err    error
}

type fuzzV3StreamSeed struct {
	spec          pqc.SuiteSpec
	packet, first []byte
	delegated     bool
}

func (s fuzzV3StreamSeed) cases(f *testing.F) []fuzzV3StreamCase {
	f.Helper()
	packet, first := s.packet, s.first
	header := 2 + s.spec.EncOrSaltSize + 4
	if len(packet) <= header+5 || len(packet) >= maxInput {
		f.Fatalf("suite %02x: stream seed length %d does not fit corpus bounds", s.spec.ID, len(packet))
	}
	data := header
	if s.delegated {
		data = s.nextFrame(f, data, 3)
	}
	rekey := s.nextFrame(f, data, 0)
	final := s.nextFrame(f, rekey, 2)
	if end := s.nextFrame(f, final, 1); end != len(packet) {
		f.Fatalf("suite %02x: invalid final frame boundary %d", s.spec.ID, end)
	}

	badSuite := bytes.Clone(packet[:header])
	badSuite[1] ^= 1
	bigChunk := bytes.Clone(packet[:header])
	binary.BigEndian.PutUint32(bigChunk[header-4:], wireChunk+1)
	bigFrame := bytes.Clone(packet[:data+5])
	binary.BigEndian.PutUint32(bigFrame[data:], ^uint32(0))
	badRekey := bytes.Clone(packet[:final])
	badRekey[rekey+5] ^= 1
	return []fuzzV3StreamCase{
		{packet, slices.Concat(first, wirePlain), io.EOF},
		{packet[:header-1], nil, pqc.ErrTruncatedStream},
		{badSuite, nil, pqc.ErrSuiteMismatch},
		{bigChunk, nil, pqc.ErrInvalidInput},
		{bigFrame, nil, pqc.ErrOpenFailed},
		{badRekey, first, pqc.ErrOpenFailed},
		{packet[:len(packet)-1], first, pqc.ErrTruncatedStream},
		{slices.Concat(packet, []byte{0}), first, pqc.ErrTrailingData},
	}
}

func newFuzzV3Stream(f *testing.F, seed fuzzV3StreamSeed, open wireOpenStream) fuzzV3Profile {
	f.Helper()
	cases := seed.cases(f)
	seeds := make([][]byte, len(cases))
	for i := range cases {
		seeds[i] = cases[i].packet
	}
	return fuzzV3Profile{
		seeds: seeds,
		run: func(t *testing.T, packet []byte) {
			t.Helper()
			for i := range cases {
				if bytes.Equal(packet, cases[i].packet) {
					checkFuzzV3Stream(t, open, packet, &cases[i])
					return
				}
			}
			checkFuzzV3Stream(t, open, packet, nil)
		},
	}
}

// Locate mutation boundaries only in the trusted seed, never in fuzz input.
func (s fuzzV3StreamSeed) nextFrame(f *testing.F, off int, kind byte) int {
	f.Helper()
	packet := s.packet
	if len(packet)-off < 5 || packet[off+4] != kind {
		f.Fatalf("seed: missing frame type %d at %d", kind, off)
	}
	n := uint64(binary.BigEndian.Uint32(packet[off:])) + uint64(s.spec.TagSize)
	if n > uint64(len(packet)-off-5) {
		f.Fatalf("seed: frame type %d at %d ends past packet", kind, off)
	}
	return off + 5 + int(n)
}

func checkFuzzV3Stream(t testing.TB, open wireOpenStream, packet []byte, want *fuzzV3StreamCase) {
	t.Helper()
	src := bytes.NewReader(packet)
	r, err := open(src, wireAAD)
	if r != nil {
		defer r.Destroy()
	}
	var received int
	if err == nil {
		received, err = readFuzzV3Stream(t, r, src, want)
	} else if r != nil || errors.Is(err, io.EOF) {
		t.Fatalf("failed header returned a reader or EOF: reader=%t, err=%v", r != nil, err)
	}
	if want != nil && (received != len(want.plain) || !errors.Is(err, want.err)) {
		t.Fatalf("stream ended with %d bytes and %v, want %d bytes and %v", received, err, len(want.plain), want.err)
	}
}

func readFuzzV3Stream(t testing.TB, r wireStreamReader, src *bytes.Reader, want *fuzzV3StreamCase) (int, error) {
	t.Helper()
	var buf [4096]byte
	total, limit := 0, int(src.Size())
	for {
		n, err := r.Read(buf[:])
		checkFuzzV3Read(t, n, min(limit-total, len(buf)), err)
		if want != nil && (total+n > len(want.plain) || !bytes.Equal(buf[:n], want.plain[total:total+n])) {
			t.Fatal("stream returned bytes outside the expected authenticated prefix")
		}
		total += n
		if err != nil {
			checkFuzzV3Terminal(t, r, src.Len(), err)
			return total, err
		}
	}
}

func checkFuzzV3Read(t testing.TB, n, limit int, err error) {
	t.Helper()
	if n < 0 || n > limit || (n == 0 && err == nil) || (n != 0 && err != nil && !errors.Is(err, io.EOF)) {
		t.Fatalf("invalid stream read: %d bytes, %v", n, err)
	}
}

func checkFuzzV3Terminal(t testing.TB, r wireStreamReader, unread int, err error) {
	t.Helper()
	if errors.Is(err, io.EOF) && unread != 0 {
		t.Fatalf("stream ended with %d unread bytes", unread)
	}
	var buf [1]byte
	if n, next := r.Read(buf[:]); n != 0 || !errors.Is(next, err) {
		t.Fatalf("after terminal %v: read returned %d bytes, %v", err, n, next)
	}
}

func fuzzV3Cascade(f *testing.F, r *registry.Registry, history wireCascadeFixture) fuzzV3Profile {
	f.Helper()
	s, ok := r.LookupCascade(history.Spec.ID)
	if !ok {
		f.Fatalf("missing Cascade suite %02x", history.Spec.ID)
	}
	// The archive's responder seed and context are fixed. IK Flight 1 opens
	// the nested envelopes before the archive PSK is needed for Flight 2.
	seed := bytes.Repeat([]byte{0xb2}, len(history.Keys[pqc.KeyKindCascadeStaticSK])-2)
	bob := wireOK(s.ParseIdentitySeed(seed)).must(f)
	f.Cleanup(bob.Destroy)
	cfg := cascade.Config{Suite: s, LocalIdentity: bob, Context: []byte("archive channel\x00")}
	xx, ik := history.XX.Flights[0], history.IK.Flights[0]
	shortXX, shortIK := xx[:len(xx)-1], ik[:len(ik)-1]
	wrongSuite := []byte{ik[0], ik[1] ^ 1}
	return fuzzV3Profile{
		seeds: [][]byte{nil, xx, ik, shortXX, shortIK, wrongSuite},
		run: func(t *testing.T, packet []byte) {
			t.Helper()
			srv := wireOK(cascade.NewServer(&cfg)).must(t)
			defer srv.Destroy()
			payload, err := srv.ReadFlight(packet)
			if len(payload) != 0 || srv.Done() {
				t.Fatalf("first flight returned %d payload bytes or completed the handshake: %v", len(payload), err)
			}
			switch {
			case bytes.Equal(packet, xx), bytes.Equal(packet, ik):
				wireNoError(t, err)
			case len(packet) == 0, bytes.Equal(packet, shortXX), bytes.Equal(packet, shortIK), bytes.Equal(packet, wrongSuite):
				if !errors.Is(err, pqc.ErrOpenFailed) {
					t.Fatalf("malformed first flight: got %v, want ErrOpenFailed", err)
				}
			}
		},
	}
}
