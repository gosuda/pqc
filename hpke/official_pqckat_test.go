//go:build pqckat

package hpke

import (
	"bytes"
	"crypto/ecdh"
	"testing"

	"gosuda.org/pqc"
)

func TestOfficialHPKEPQDeterministicEncapsulation(t *testing.T) {
	for _, file := range []string{pqDraft05Vectors, pqLegacyVectors} {
		t.Run(file, func(t *testing.T) {
			checked := 0
			for _, v := range loadOfficialHPKE(t, file, 13) {
				// Classical cases are covered at the HPKE schedule layer.
				if v.classicalKEM() {
					continue
				}
				checked++
				t.Run(v.name(), func(t *testing.T) { verifyOfficialEncapsulation(t, v) })
			}
			if checked != 9 {
				t.Fatalf("got %d built-in KEM vectors, want 9", checked)
			}
		})
	}
}

func verifyOfficialEncapsulation(t *testing.T, v officialHPKEVector) {
	t.Helper()
	kem, err := NewKEM(v.KEMID)
	if err != nil {
		t.Fatal(err)
	}
	wantPK := mustDecodeHex(t, v.PKR)
	pk, err := kem.NewPublicKey(wantPK)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(pk.Bytes(), wantPK) {
		t.Fatal("parsed recipient public key differs from fixture")
	}
	seed := mustDecodeHex(t, v.IKME)
	switch v.KEMID {
	case pqc.KEMIDMLKEM512, pqc.KEMIDMLKEM768, pqc.KEMIDMLKEM1024:
		verifyOfficialSenderKAT(t, v, pk, seed)
		return
	case pqc.KEMIDMLKEM768P256:
		seed = officialP256EncapsulationSeed(t, seed)
	}
	verifyOfficialHybridKAT(t, v, pk, seed)
}

func verifyOfficialHybridKAT(t *testing.T, v officialHPKEVector, pk *PublicKey, seed []byte) {
	t.Helper()
	encapsulator, ok := pk.Encapsulator().(interface {
		EncapsulateWithSeedForKAT([]byte) ([]byte, []byte, error)
	})
	if !ok {
		t.Fatal("missing deterministic encapsulation path")
	}
	ss, enc, err := encapsulator.EncapsulateWithSeedForKAT(seed)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(ss, mustDecodeHex(t, v.SharedSecret)) || !bytes.Equal(enc, mustDecodeHex(t, v.Enc)) {
		t.Fatal("deterministic encapsulation differs from fixture")
	}
}

func verifyOfficialSenderKAT(t *testing.T, v officialHPKEVector, pk *PublicKey, seed []byte) {
	t.Helper()
	a := v.scheduleArgs(t)
	enc, sender, err := NewSenderWithSeedForKAT(pk, a.kdf, a.aead, a.info, seed)
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	if !bytes.Equal(enc, mustDecodeHex(t, v.Enc)) {
		t.Fatal("deterministic sender encapsulation differs from fixture")
	}
	checkOfficialHPKEContext(t, sender.ctx, v)
}

func officialP256EncapsulationSeed(t *testing.T, seed []byte) []byte {
	t.Helper()
	// The draft supplies ML-KEM randomness followed by P-256 scalar
	// candidates. The local KAT API takes the selected scalar instead.
	const scalarLen = 32
	const mlkemLen = 32
	if len(seed) <= mlkemLen || (len(seed)-mlkemLen)%scalarLen != 0 {
		t.Fatal("invalid MLKEM768-P256 encapsulation randomness")
	}
	for i := mlkemLen; i < len(seed); i += scalarLen {
		candidate := seed[i : i+scalarLen]
		if _, err := ecdh.P256().NewPrivateKey(candidate); err == nil {
			if i == mlkemLen {
				return seed[:mlkemLen+scalarLen]
			}
			return append(seed[:mlkemLen:mlkemLen], candidate...)
		}
	}
	t.Fatal("no valid P-256 scalar in fixture")
	return nil
}
