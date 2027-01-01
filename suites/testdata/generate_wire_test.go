package suites_test

// This file lives in testdata so the ordinary test binary cannot rewrite the
// fixtures. To regenerate, export commit 00651a31f1de14f63f05686f19f7db3be37def34
// (https://github.com/gosuda/pqc/archive/refs/tags/v0.3.0.tar.gz) to a separate
// directory. Copy suites/wire*test.go and suites/testdata/generate_wire_test.go
// from v0.3.3 into its suites directory. These fixtures use the original API.
// Run go test ./suites -run '^TestGenerateWireV3$' -count=1 with Go 1.27.5
// and GODEBUG=fips140=off. Copy only the two resulting wire-v3-*.json.gz files.

import (
	"bytes"
	"cmp"
	"compress/gzip"
	"encoding"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"testing/cryptotest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

func TestGenerateWireV3(t *testing.T) {
	var boxes []wireFixture
	var sessions []wireCascadeFixture
	r := wireRegistry(t)
	specs := pqc.AllSuiteSpecs()
	slices.SortFunc(specs, func(a, b pqc.SuiteSpec) int { return cmp.Compare(a.ID, b.ID) })
	for _, spec := range specs {
		cryptotest.SetGlobalRandom(t, uint64(spec.ID))
		f := wireFixture{Spec: spec, Keys: make(map[pqc.KeyKind][]byte), Packets: make(map[pqc.Mode][]byte)}
		if spec.ID == 0x1a {
			k := wireOK(secretbox.GenerateDeterministicKey()).must(t)
			defer k.Destroy()
			archiveKey(t, f, pqc.KeyKindSymKey, k)
			f.Packets[pqc.ModeSingle] = wireOK(k.Seal(wirePlain, wireAAD)).must(t)
		} else {
			e, ok := r.Lookup(spec.ID)
			if !ok {
				t.Fatalf("missing suite %02x", spec.ID)
			}
			if e.Family == pqc.FamilyCascade {
				k := mustCascadeIdentity(t, e.Cascade)
				archiveKey(t, f, pqc.KeyKindCascadeStaticSK, k)
				archiveKey(t, f, pqc.KeyKindCascadeStaticPK, k.PublicKey())
				sessions = append(sessions, wireCascadeSessions(t, e.Cascade, f, nil))
				continue
			}
			archiveBox(t, e, f)
			if wireSLH(spec.ID) {
				f.FullDelegate = archiveFullDelegate(t, e.AuthBox, f)
			}
		}
		boxes = append(boxes, f)
	}
	wireNoError(t, os.MkdirAll("testdata", 0o755))
	writeWireFixture(t, wireBoxesFile, boxes)
	writeWireFixture(t, wireCascadeFile, sessions)
}

func writeWireFixture(t *testing.T, name string, v any) {
	t.Helper()
	f := wireOK(os.Create(filepath.Join("testdata", name))).must(t)
	zw := gzip.NewWriter(f)
	wireNoError(t, json.NewEncoder(zw).Encode(v))
	wireNoError(t, zw.Close())
	wireNoError(t, f.Close())
}

func archiveBox(t *testing.T, e registry.Entry, f wireFixture) {
	t.Helper()
	switch e.Family {
	case pqc.FamilySecretBox:
		archiveSecretBox(t, e.SecretBox, f)
	case pqc.FamilySealBox:
		archiveSealBox(t, e.SealBox, f)
	case pqc.FamilyAuthBox:
		archiveAuthBox(t, e.AuthBox, f)
	default:
		t.Fatalf("not a box: %02x", f.Spec.ID)
	}
}

func archiveKey(t *testing.T, f wireFixture, kind pqc.KeyKind, k encoding.BinaryMarshaler) {
	t.Helper()
	f.Keys[kind] = wireOK(k.MarshalBinary()).must(t)
}

func archiveStream(t *testing.T, f wireFixture, mode pqc.Mode, open func(io.Writer) wireStreamWriter) {
	t.Helper()
	var buf bytes.Buffer
	writeWireStream(t, open(&buf), wireStreamFirst(f.Spec.ID, mode))
	f.Packets[mode] = buf.Bytes()
}

func archiveSecretBox(t *testing.T, s secretbox.Suite, f wireFixture) {
	t.Helper()
	k := wireOK(s.GenerateKey()).must(t)
	defer k.Destroy()
	archiveKey(t, f, pqc.KeyKindSymKey, k)
	f.Packets[pqc.ModeSingle] = wireOK(k.Seal(wirePlain, wireAAD)).must(t)
	archiveStream(t, f, pqc.ModeStream, func(w io.Writer) wireStreamWriter {
		return wireOK(k.NewWriter(w, wireAAD, secretbox.WithChunkSize(wireChunk))).must(t)
	})
}

func archiveSealBox(t *testing.T, s sealbox.Suite, f wireFixture) {
	t.Helper()
	k := wireOK(s.GenerateKey()).must(t)
	defer k.Destroy()
	pk := k.PublicKey()
	archiveKey(t, f, pqc.KeyKindSealSK, k)
	archiveKey(t, f, pqc.KeyKindSealPK, pk)
	f.Packets[pqc.ModeSingle] = wireOK(pk.Seal(wirePlain, wireAAD)).must(t)
	archiveStream(t, f, pqc.ModeStream, func(w io.Writer) wireStreamWriter {
		return wireOK(pk.NewWriter(w, wireAAD, sealbox.WithChunkSize(wireChunk))).must(t)
	})
	if f.Spec.ID != 0x33 && f.Spec.ID != 0x35 {
		return
	}
	psk := wireOK(sealbox.NewPSK(wirePSKBytes)).must(t)
	defer psk.Destroy()
	f.Packets[pqc.ModeSinglePSK] = wireOK(pk.SealWithPSK(psk, wirePlain, wireAAD)).must(t)
	archiveStream(t, f, pqc.ModeStreamPSK, func(w io.Writer) wireStreamWriter {
		return wireOK(pk.NewWriterWithPSK(w, psk, wireAAD, sealbox.WithChunkSize(wireChunk))).must(t)
	})
}

func archiveFullDelegate(t *testing.T, s authbox.Suite, f wireFixture) []byte {
	t.Helper()
	sk := wireOK(s.UnmarshalSigningKey(f.Keys[pqc.KeyKindAuthSK])).must(t)
	defer sk.Destroy()
	pk := wireOK(s.UnmarshalRecipientPublicKey(f.Keys[pqc.KeyKindAuthRecipPK])).must(t)
	var buf bytes.Buffer
	w := wireOK(sk.NewWriterTo(&buf, pk, wireAAD, authbox.WithChunkSize(wireChunk), authbox.WithEphemeralDelegate())).must(t)
	writeWireStream(t, w, wireStreamFirst(f.Spec.ID, pqc.ModeStream))
	return buf.Bytes()
}

func archiveAuthBox(t *testing.T, s authbox.Suite, f wireFixture) {
	t.Helper()
	sk := wireOK(s.GenerateSigningKey()).must(t)
	defer sk.Destroy()
	r := wireOK(s.GenerateRecipientKey()).must(t)
	defer r.Destroy()
	pk := r.PublicKey()
	archiveKey(t, f, pqc.KeyKindAuthSK, sk)
	archiveKey(t, f, pqc.KeyKindAuthVK, sk.VerifyKey())
	archiveKey(t, f, pqc.KeyKindAuthRecipSK, r)
	archiveKey(t, f, pqc.KeyKindAuthRecipPK, pk)
	f.Packets[pqc.ModeSingle] = wireOK(sk.SealTo(pk, wirePlain, wireAAD)).must(t)
	archiveStream(t, f, pqc.ModeStream, func(w io.Writer) wireStreamWriter {
		return wireOK(sk.NewWriterTo(w, pk, wireAAD, authbox.WithChunkSize(wireChunk))).must(t)
	})
	if wireSLH(f.Spec.ID) {
		archiveStream(t, f, pqc.ModeStreamDelegate, func(w io.Writer) wireStreamWriter {
			return wireOK(sk.NewWriterTo(w, pk, wireAAD, authbox.WithChunkSize(wireChunk), authbox.WithEphemeralDelegate())).must(t)
		})
	}
}
