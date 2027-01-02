package hpke

import (
	"bytes"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strings"
	"testing"
)

const (
	pqDraft05Vectors = "testdata/hpke-pq-05.json"
	pqLegacyVectors  = "testdata/hpke-pq-legacy.json"
	rfc9180Vectors   = "testdata/rfc9180-schedule.json.gz"
)

type officialHPKEVector struct {
	Mode           uint8  `json:"mode"`
	KEMID          uint16 `json:"kem_id"`
	KDFID          uint16 `json:"kdf_id"`
	AEADID         uint16 `json:"aead_id"`
	Info           string `json:"info"`
	IKMR           string `json:"ikmR"`
	IKME           string `json:"ikmE"`
	PKR            string `json:"pkRm"`
	SKR            string `json:"skRm"`
	Enc            string `json:"enc"`
	PSK            string `json:"psk"`
	PSKID          string `json:"psk_id"`
	SharedSecret   string `json:"shared_secret"`
	SuiteID        string `json:"suite_id"`
	BaseNonce      string `json:"base_nonce"`
	ExporterSecret string `json:"exporter_secret"`
	Encryptions    []struct {
		Plaintext  string `json:"pt"`
		AAD        string `json:"aad"`
		Nonce      string `json:"nonce"`
		Ciphertext string `json:"ct"`
	} `json:"encryptions"`
	Exports []struct {
		Context string `json:"exporter_context"`
		Length  int    `json:"L"`
		Value   string `json:"exported_value"`
	} `json:"exports"`
}

func loadOfficialHPKE(t *testing.T, path string, count int) []officialHPKEVector {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if strings.HasSuffix(path, ".gz") {
		z, err := gzip.NewReader(bytes.NewReader(data))
		if err != nil {
			t.Fatal(err)
		}
		defer z.Close()
		data, err = io.ReadAll(z)
		if err != nil {
			t.Fatal(err)
		}
	}
	var vectors []officialHPKEVector
	if err := json.Unmarshal(data, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != count {
		t.Fatalf("got %d vectors, want %d", len(vectors), count)
	}
	return vectors
}

func (v officialHPKEVector) name() string {
	return fmt.Sprintf("mode%d/kem%04x/kdf%04x/aead%04x", v.Mode, v.KEMID, v.KDFID, v.AEADID)
}

func (v officialHPKEVector) scheduleArgs(t *testing.T) keyScheduleArgs {
	t.Helper()
	kdf, err := NewKDF(v.KDFID)
	if err != nil {
		t.Fatal(err)
	}
	aead, err := NewAEAD(v.AEADID)
	if err != nil {
		t.Fatal(err)
	}
	return keyScheduleArgs{
		mode: v.Mode, kemID: v.KEMID, kdf: kdf.hpkeKDF(), aead: aead.hpkeAEAD(),
		sharedSecret: mustDecodeHex(t, v.SharedSecret), info: mustDecodeHex(t, v.Info),
		psk: PSK{Key: mustDecodeHex(t, v.PSK), ID: mustDecodeHex(t, v.PSKID)},
	}
}

func (v officialHPKEVector) classicalKEM() bool {
	switch v.KEMID {
	case 0x0010, 0x0011, 0x0020, 0x0021:
		return true
	default:
		return false
	}
}

// The pinned working-group JSON agrees with draft-ietf-hpke-pq-05, Appendix A.
// The earlier working-group corpus contains the nine previously inline cases
// plus four classical suites. Their inputs differ from the regenerated -05 cases.
func TestOfficialHPKEPQDraftVectors(t *testing.T) {
	for _, file := range []string{pqDraft05Vectors, pqLegacyVectors} {
		t.Run(file, func(t *testing.T) {
			for _, v := range loadOfficialHPKE(t, file, 13) {
				t.Run(v.name(), func(t *testing.T) {
					if v.Mode != ModeBase || len(v.Encryptions) != 10 || len(v.Exports) != 5 {
						t.Fatal("incomplete PQ draft vector")
					}
					verifyOfficialHPKE(t, v, !v.classicalKEM())
				})
			}
		})
	}
}

// The published shared secrets exercise the local HPKE schedule and
// contexts for Base and PSK independently of the KEM implementation.
// Auth and AuthPSK are not implemented. Export-only suites have no ciphertexts.
func TestOfficialHPKERFC9180Vectors(t *testing.T) {
	for _, v := range loadOfficialHPKE(t, rfc9180Vectors, 64) {
		t.Run(v.name(), func(t *testing.T) {
			wantEncryptions := 257
			if v.AEADID == ExportOnly().ID() {
				wantEncryptions = 0
			}
			if (v.Mode != ModeBase && v.Mode != ModePSK) || len(v.Encryptions) != wantEncryptions || len(v.Exports) != 3 {
				t.Fatal("incomplete RFC 9180 vector")
			}
			verifyOfficialHPKE(t, v, false)
		})
	}
}

func verifyOfficialHPKE(t *testing.T, v officialHPKEVector, verifyKEM bool) {
	t.Helper()
	a := v.scheduleArgs(t)
	sendCtx, err := newContext(a)
	if err != nil {
		t.Fatal(err)
	}
	sender := &Sender{ctx: sendCtx}
	defer sender.Destroy()
	checkOfficialHPKEContext(t, sendCtx, v)

	var recipient *Recipient
	if verifyKEM {
		recipient = officialHPKERecipient(t, v, a)
	} else {
		recvCtx, err := newContext(a)
		if err != nil {
			t.Fatal(err)
		}
		recipient = &Recipient{ctx: recvCtx}
	}
	defer recipient.Destroy()
	verifyOfficialHPKEEncryptions(t, sender, recipient, v)
	verifyOfficialHPKEExports(t, sender, recipient, v)
}

func officialHPKERecipient(t *testing.T, v officialHPKEVector, a keyScheduleArgs) *Recipient {
	t.Helper()
	kem, err := NewKEM(v.KEMID)
	if err != nil {
		t.Fatal(err)
	}
	sk, err := kem.DeriveKeyPair(mustDecodeHex(t, v.IKMR))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if got, err := sk.Bytes(); err != nil || !bytes.Equal(got, mustDecodeHex(t, v.SKR)) {
		t.Fatalf("serialized recipient private key = %x, %v; want %s", got, err, v.SKR)
	}
	if !bytes.Equal(sk.PublicKey().Bytes(), mustDecodeHex(t, v.PKR)) {
		t.Fatal("derived recipient public key differs from fixture")
	}
	enc := mustDecodeHex(t, v.Enc)
	if got, err := sk.(*privateKey).decapsulate(enc); err != nil || !bytes.Equal(got, a.sharedSecret) {
		t.Fatalf("decapsulated secret = %x, %v; want %x", got, err, a.sharedSecret)
	}
	recipient, err := NewRecipient(enc, sk, a.kdf, a.aead, a.info)
	if err != nil {
		t.Fatal(err)
	}
	return recipient
}

func checkOfficialHPKEContext(t *testing.T, ctx *hpkeCtx, v officialHPKEVector) {
	t.Helper()
	wantNonce := mustDecodeHex(t, v.BaseNonce)
	wantExporterSecret := mustDecodeHex(t, v.ExporterSecret)
	wantSuiteID := mustDecodeHex(t, v.SuiteID)
	ctx.mu.Lock()
	nonceOK := bytes.Equal(ctx.baseNonce[:ctx.nonceLen], wantNonce)
	exporterOK := bytes.Equal(ctx.exporterSecret, wantExporterSecret)
	suiteOK := len(wantSuiteID) == 0 || bytes.Equal(ctx.suiteID, wantSuiteID)
	ctx.mu.Unlock()
	if !nonceOK || !exporterOK {
		t.Fatalf("context mismatch: base nonce correct=%t, exporter secret correct=%t", nonceOK, exporterOK)
	}
	if !suiteOK {
		t.Fatal("suite ID differs from fixture")
	}
}

func verifyOfficialHPKEEncryptions(t *testing.T, s *Sender, r *Recipient, v officialHPKEVector) {
	t.Helper()
	base := mustDecodeHex(t, v.BaseNonce)
	var baseNonce, nonce [12]byte
	copy(baseNonce[:], base)
	for seq, e := range v.Encryptions {
		if !computeHPKEXORNonceCore(&nonce, &baseNonce, len(base), uint64(seq)) || !bytes.Equal(nonce[:len(base)], mustDecodeHex(t, e.Nonce)) {
			t.Fatalf("sequence %d: nonce differs from fixture", seq)
		}
		aad, pt, ct := mustDecodeHex(t, e.AAD), mustDecodeHex(t, e.Plaintext), mustDecodeHex(t, e.Ciphertext)
		if got, err := s.Seal(aad, pt); err != nil || !bytes.Equal(got, ct) {
			t.Fatalf("sequence %d: Seal = %x, %v; want %x", seq, got, err, ct)
		}
		if got, err := r.Open(aad, ct); err != nil || !bytes.Equal(got, pt) {
			t.Fatalf("sequence %d: Open = %x, %v; want %x", seq, got, err, pt)
		}
	}
}

func verifyOfficialHPKEExports(t *testing.T, s *Sender, r *Recipient, v officialHPKEVector) {
	t.Helper()
	for i, e := range v.Exports {
		context := string(mustDecodeHex(t, e.Context))
		want := mustDecodeHex(t, e.Value)
		if got, err := s.Export(context, e.Length); err != nil || !bytes.Equal(got, want) {
			t.Fatalf("export %d: Sender.Export = %x, %v; want %x", i, got, err, want)
		}
		if got, err := r.Export(context, e.Length); err != nil || !bytes.Equal(got, want) {
			t.Fatalf("export %d: Recipient.Export = %x, %v; want %x", i, got, err, want)
		}
	}
}
