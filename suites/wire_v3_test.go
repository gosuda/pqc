package suites_test

import (
	"bytes"
	"compress/gzip"
	"encoding"
	"encoding/json"
	"errors"
	"fmt"
	"go/version"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/suites"
)

// These are archival interoperability fixtures, not primitive KATs. All
// serialized secrets and PSKs here are public test values.
const wireBoxesFile = "wire-v3-boxes.json.gz"

var (
	wireAAD      = []byte("Wire v3 archive AAD\x00\xff")
	wirePlain    = []byte("Wire v3 archive payload\x00\x01\xff")
	wirePSKBytes = []byte("release wire fixture PSK bytes!!")
)

type wireFixture struct {
	Spec         pqc.SuiteSpec
	Keys         map[pqc.KeyKind][]byte
	Packets      map[pqc.Mode][]byte `json:",omitempty"`
	FullDelegate []byte              `json:",omitempty"`
}

func decodeWireFixture[T any](t testing.TB, name string) T {
	t.Helper()
	f := wireOK(os.Open(filepath.Join("testdata", name))).must(t)
	defer f.Close()
	r := wireOK(gzip.NewReader(f)).must(t)
	defer r.Close()
	d := json.NewDecoder(r)
	d.DisallowUnknownFields()
	var fixture T
	wireNoError(t, d.Decode(&fixture))
	if err := d.Decode(new(json.RawMessage)); err != io.EOF {
		t.Fatalf("%s: trailing data or invalid gzip trailer: %v", name, err)
	}
	return fixture
}

func loadWireFixtures(t testing.TB, name string) []wireFixture {
	t.Helper()
	return decodeWireFixture[[]wireFixture](t, name)
}

func wireRegistry(t testing.TB) *registry.Registry {
	t.Helper()
	b := registry.NewBuilder()
	wireNoError(t, b.AddBaseline())
	wireNoError(t, b.Add(suites.All()...))
	return b.Build()
}

func TestWireV3ArchivedBoxes(t *testing.T) {
	fixtures := loadWireFixtures(t, wireBoxesFile)
	ids := [...]pqc.SuiteID{0x11, 0x12, 0x13, 0x1a, 0x31, 0x32, 0x33, 0x34, 0x35, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46}
	if len(fixtures) != len(ids) {
		t.Fatalf("got %d box fixtures, want %d", len(fixtures), len(ids))
	}
	r := wireRegistry(t)
	for i, f := range fixtures {
		f.Spec = wireSpec(t, f.Spec, ids[i])
		t.Run(fmt.Sprintf("%02x", ids[i]), func(t *testing.T) { checkWireBox(t, r, f) })
	}
}

func wireSpec(t *testing.T, want pqc.SuiteSpec, id pqc.SuiteID) pqc.SuiteSpec {
	t.Helper()
	// The archive predates StatusUnknown. Only translate its three recorded codes.
	switch want.Security.Status {
	case 0:
		want.Security.Status = pqc.StatusFinal
	case 1:
		want.Security.Status = pqc.StatusProvisional
	case 2:
		want.Security.Status = pqc.StatusExperimental
	default:
		t.Fatalf("suite %02x: unknown archive status %d", id, want.Security.Status)
	}
	// v0.3.0 advertised standard-library ML-DSA only on Go 1.27+.
	if version.Lang(runtime.Version()) == "go1.26" && (id == 0x42 || id == 0x46) {
		want.Security.FIPS = pqc.FIPSNone
	}
	got, ok := pqc.LookupSuiteSpec(id)
	if !ok || got != want {
		t.Fatalf("suite %02x metadata = %+v, want v0.3.0 %+v", id, got, want)
	}
	return want
}

type wireResult[T any] struct {
	value T
	err   error
}

func wireOK[T any](value T, err error) wireResult[T] { return wireResult[T]{value, err} }

func (r wireResult[T]) must(t testing.TB) T {
	t.Helper()
	wireNoError(t, r.err)
	return r.value
}

func wireNoError(t testing.TB, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func wireEqual(t *testing.T, what string, got, want []byte) {
	t.Helper()
	if bytes.Equal(got, want) {
		return
	}
	for i := range min(len(got), len(want)) {
		if got[i] != want[i] {
			t.Fatalf("%s: byte %d = %02x, want %02x (length %d, want %d)", what, i, got[i], want[i], len(got), len(want))
		}
	}
	t.Fatalf("%s: length %d, want %d", what, len(got), len(want))
}

func wireKey[T any](t *testing.T, f wireFixture, kind pqc.KeyKind, parse func([]byte) (T, error)) T {
	t.Helper()
	b := f.Keys[kind]
	info := wireOK(pqc.InspectKey(b)).must(t)
	if info != (pqc.KeyInfo{Version: 3, Family: f.Spec.Family, KeyKind: kind, SuiteID: f.Spec.ID, Spec: f.Spec}) {
		t.Fatalf("key %d: %+v", kind, info)
	}
	a := wireOK(parse(b)).must(t)
	switch key := any(a).(type) {
	case interface {
		Destroy()
		ExportBinary() ([]byte, error)
	}:
		t.Cleanup(key.Destroy)
		if _, auto := any(a).(encoding.BinaryMarshaler); auto {
			t.Fatal("automatic export of secret key")
		}
		if _, auto := any(a).(encoding.BinaryAppender); auto {
			t.Fatal("automatic append of secret key")
		}
		raw := wireOK(key.ExportBinary()).must(t)
		defer pqc.ClearBytes(raw)
		wireEqual(t, "re-exported private key", raw, b)
	case interface {
		encoding.BinaryMarshaler
		encoding.BinaryAppender
	}:
		wireEqual(t, "re-encoded public key", wireOK(key.MarshalBinary()).must(t), b)
		wireEqual(t, "appended public key", wireOK(key.AppendBinary([]byte{1})).must(t), append([]byte{1}, b...))
	default:
		t.Fatalf("unsupported archived key type %T", a)
	}
	wireRejectKey(t, parse, b[:len(b)-1])
	wireRejectKey(t, parse, wireV2(b))
	return a
}

func wireRejectKey[T any](t *testing.T, parse func([]byte) (T, error), b []byte) {
	t.Helper()
	if _, err := parse(b); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("key prefix %x, length %d: %v, want ErrInvalidKey", b[:2], len(b), err)
	}
}

func wireV2(b []byte) []byte {
	old := bytes.Clone(b)
	old[0] = 0x20 | old[0]&0xf
	return old
}

func wirePacket(t *testing.T, f wireFixture, mode pqc.Mode) []byte {
	t.Helper()
	b := f.Packets[mode]
	info := wireOK(pqc.InspectPacket(b)).must(t)
	if info != (pqc.PacketInfo{Version: 3, Family: f.Spec.Family, Mode: mode, SuiteID: f.Spec.ID, Spec: f.Spec}) {
		t.Fatalf("packet mode %d: %+v", mode, info)
	}
	if _, err := pqc.InspectPacket(wireV2(b)); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("v2 packet inspection: %v, want ErrUnsupportedSuite", err)
	}
	return b
}
