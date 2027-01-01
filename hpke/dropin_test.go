package hpke

import (
	"bytes"
	"crypto/ecdh"
	stdhpke "crypto/hpke"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"

	"gosuda.org/pqc"
)

func TestImportOnlyDropIn(t *testing.T) {
	fixture, err := os.ReadFile("testdata/dropin_test.go")
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"crypto/hpke", "gosuda.org/pqc/hpke"} {
		t.Run(path, func(t *testing.T) {
			source := bytes.Replace(fixture, []byte(`"crypto/hpke"`), []byte(`"`+path+`"`), 1)
			file := filepath.Join(t.TempDir(), "dropin_test.go")
			if err := os.WriteFile(file, source, 0o600); err != nil {
				t.Fatal(err)
			}
			cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", file)
			cmd.Env = append(os.Environ(), "GOTOOLCHAIN=local", "PQC_CONSUMER_GO="+runtime.Version())
			if out, err := cmd.CombinedOutput(); err != nil {
				t.Fatalf("import-only consumer: %v\n%s", err, out)
			}
		})
	}
}

func TestDropInCrossCommunication(t *testing.T) {
	for _, b := range makeParityBundles(t) {
		t.Run(b.sk.KEM().Name(), func(t *testing.T) {
			checkEncodingParity(t, b)
			verifyOneShot(t, b)
			verifySenderSequence(t, b)
			verifyRecipientSequence(t, b)
		})
	}
}

func checkEncodingParity(t *testing.T, b parityBundle) {
	t.Helper()
	k := b.sk.KEM()
	secret, err := b.stdSK.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(secret)
	private, err := b.sk.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(private)
	if !bytes.Equal(private, secret) || len(private) != k.PrivateKeySize() {
		t.Fatal("private encoding differs from the standard library")
	}
	pub := b.stdPK.Bytes()
	input := bytes.Clone(pub)
	pk, err := k.NewPublicKey(input)
	clear(input)
	if err != nil {
		t.Fatal(err)
	}
	raw := pk.Bytes()
	if len(raw) != k.PublicKeySize() || !bytes.Equal(raw, pub) {
		t.Fatal("public encoding differs after clearing the import buffer")
	}
	clear(raw)
	if !bytes.Equal(pk.Bytes(), pub) {
		t.Fatal("public key changed when its export was cleared")
	}
}

func TestStandardAlgorithmIDs(t *testing.T) {
	standard := []stdhpke.KEM{
		stdhpke.MLKEM768(), stdhpke.MLKEM1024(), stdhpke.MLKEM768P256(), stdhpke.MLKEM1024P384(),
		stdhpke.DHKEM(ecdh.P256()), stdhpke.DHKEM(ecdh.P384()), stdhpke.DHKEM(ecdh.P521()),
		stdhpke.MLKEM768X25519(), stdhpke.DHKEM(ecdh.X25519()),
	}
	for i, k := range dropInKEMs() {
		if k.ID() != standard[i].ID() {
			t.Errorf("%s: ID %d, want %d", k.Name(), k.ID(), standard[i].ID())
		}
	}
	kdfs := []stdhpke.KDF{stdhpke.HKDFSHA256(), stdhpke.HKDFSHA384(), stdhpke.HKDFSHA512(), stdhpke.SHAKE128(), stdhpke.SHAKE256()}
	for i, k := range []KDF{HKDFSHA256(), HKDFSHA384(), HKDFSHA512(), SHAKE128(), SHAKE256()} {
		if k.ID() != kdfs[i].ID() {
			t.Errorf("KDF ID %d, want %d", k.ID(), kdfs[i].ID())
		}
	}
	aeads := []stdhpke.AEAD{stdhpke.AES128GCM(), stdhpke.AES256GCM(), stdhpke.ChaCha20Poly1305(), stdhpke.ExportOnly()}
	for i, a := range []AEAD{AES128GCM(), AES256GCM(), ChaCha20Poly1305(), ExportOnly()} {
		if a.ID() != aeads[i].ID() {
			t.Errorf("AEAD ID %d, want %d", a.ID(), aeads[i].ID())
		}
	}
}

func verifyOneShot(t *testing.T, b parityBundle) {
	t.Helper()
	info, pt := []byte("one-shot application"), []byte("one-shot plaintext")
	wire, err := Seal(b.sk.PublicKey(), HKDFSHA256(), AES128GCM(), info, pt)
	if err != nil {
		t.Fatal(err)
	}
	if got, err := stdhpke.Open(b.stdSK, stdhpke.HKDFSHA256(), stdhpke.AES128GCM(), info, wire); err != nil || !bytes.Equal(pt, got) {
		t.Fatalf("standard Open = %q, %v", got, err)
	}
	wire, err = stdhpke.Seal(b.stdPK, stdhpke.HKDFSHA256(), stdhpke.AES128GCM(), info, pt)
	if err != nil {
		t.Fatal(err)
	}
	if got, err := Open(b.sk, HKDFSHA256(), AES128GCM(), info, wire); err != nil || !bytes.Equal(pt, got) {
		t.Fatalf("local Open = %q, %v", got, err)
	}
}

func verifySenderSequence(t *testing.T, b parityBundle) {
	t.Helper()
	info := []byte("local sender application")
	enc, s, err := NewSender(b.sk.PublicKey(), SHAKE256(), AES256GCM(), info)
	if err != nil {
		t.Fatal(err)
	}
	defer s.Destroy()
	r, err := stdhpke.NewRecipient(enc, b.stdSK, stdhpke.SHAKE256(), stdhpke.AES256GCM(), info)
	if err != nil {
		t.Fatal(err)
	}
	verifyDropInSequence(t, s.Seal, r.Open)
	assertExportEqual(t, [2]exportFn{s.Export, r.Export}, "local sender export", 37)
}

func verifyRecipientSequence(t *testing.T, b parityBundle) {
	t.Helper()
	info := []byte("standard sender application")
	enc, s, err := stdhpke.NewSender(b.stdPK, stdhpke.HKDFSHA384(), stdhpke.AES128GCM(), info)
	if err != nil {
		t.Fatal(err)
	}
	r, err := NewRecipient(enc, b.sk, HKDFSHA384(), AES128GCM(), info)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Destroy()
	verifyDropInSequence(t, s.Seal, r.Open)
	assertExportEqual(t, [2]exportFn{s.Export, r.Export}, "local recipient export", 43)
}

func verifyDropInSequence(t *testing.T, seal, open func([]byte, []byte) ([]byte, error)) {
	t.Helper()
	aad := []byte("authenticated header")
	for i, msg := range []string{"first message", "second message", "third message"} {
		ct, err := seal(aad, []byte(msg))
		if err != nil {
			t.Fatal(err)
		}
		if pt, err := open([]byte("wrong header"), ct); err == nil || pt != nil {
			t.Fatalf("message %d accepted the wrong AAD: %q, %v", i, pt, err)
		}
		if pt, err := open(aad, ct); err != nil || string(pt) != msg {
			t.Fatalf("message %d after failed Open = %q, %v", i, pt, err)
		}
	}
}

func TestContextSupport(t *testing.T) {
	sk := generateFIPSContractKey(t, DHKEM(ecdh.P256()))
	enc, sender, err := NewSender(sk.PublicKey(), HKDFSHA256(), ExportOnly(), nil)
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	recipient, err := NewRecipient(enc, sk, HKDFSHA256(), ExportOnly(), nil)
	if err != nil {
		t.Fatal(err)
	}
	defer recipient.Destroy()
	checkExportOnlySupport(t, sender, recipient)
	sender.Destroy()
	if got := sender.Support(pqc.OpExport); got.Allowed || !errors.Is(got.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed exporter support: %+v", got)
	}
}

func checkExportOnlySupport(t *testing.T, s *Sender, r *Recipient) {
	t.Helper()
	for _, got := range []pqc.OperationSupport{s.Support(pqc.OpExport), r.Support(pqc.OpExport)} {
		if !got.Allowed || got.Backend != pqc.BackendStandard || got.Reason != nil {
			t.Fatalf("standard exporter support: %+v", got)
		}
	}
	for _, got := range []pqc.OperationSupport{s.Support(pqc.OpSeal), r.Support(pqc.OpOpen)} {
		if got.Allowed || !errors.Is(got.Reason, pqc.ErrUnsupportedSuite) {
			t.Fatalf("export-only message support: %+v", got)
		}
	}
	assertExportEqual(t, [2]exportFn{s.Export, r.Export}, "export-only support", 32)
}

type opaqueECDH struct{ ecdh.KeyExchanger }

func TestOpaqueDHKEMPrivateKey(t *testing.T) {
	std, err := ecdh.P256().NewPrivateKey(bytes.Repeat([]byte{1}, 32))
	if err != nil {
		t.Fatal(err)
	}
	sk, err := NewDHKEMPrivateKey(opaqueECDH{std})
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	verifyOpaqueExportDenied(t, sk)
	wire, err := Seal(sk.PublicKey(), HKDFSHA256(), AES128GCM(), nil, []byte("opaque recipient"))
	if err != nil {
		t.Fatal(err)
	}
	if got, err := Open(sk, HKDFSHA256(), AES128GCM(), nil, wire); err != nil || string(got) != "opaque recipient" {
		t.Fatalf("opaque key Open: %q, %v", got, err)
	}
}

func verifyOpaqueExportDenied(t *testing.T, sk PrivateKey) {
	t.Helper()
	if support := sk.Support(pqc.OpExportRaw); support.Allowed || !errors.Is(support.Reason, pqc.ErrKeyNotExportable) {
		t.Fatalf("opaque key export support: %+v", support)
	}
	if b, err := sk.Bytes(); b != nil || !errors.Is(err, pqc.ErrKeyNotExportable) {
		t.Fatalf("opaque key Bytes = (%x, %v)", b, err)
	}
}

func TestTypedNilHPKEInputs(t *testing.T) {
	var pub *publicKey
	var priv *privateKey
	var exchange *ecdh.PrivateKey
	if _, _, err := NewSender(pub, HKDFSHA256(), AES128GCM(), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("typed nil public key: %v", err)
	}
	if _, err := NewRecipient(nil, priv, HKDFSHA256(), AES128GCM(), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("typed nil private key: %v", err)
	}
	if _, err := NewDHKEMPrivateKey(exchange); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("typed nil key exchanger: %v", err)
	}
	sk := generateFIPSContractKey(t, DHKEM(ecdh.P256()))
	var kdf *kdfAlgorithm
	var aead *aeadAlgorithm
	if _, _, err := NewSender(sk.PublicKey(), kdf, AES128GCM(), nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("typed nil KDF: %v", err)
	}
	if _, err := NewRecipient(nil, sk, HKDFSHA256(), aead, nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("typed nil AEAD: %v", err)
	}
}
