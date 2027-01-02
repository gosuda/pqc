package hpke

import (
	"bytes"
	"crypto"
	"crypto/mlkem"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

type publicView struct {
	crypto.Encapsulator
	encoded []byte
}

func (v publicView) Bytes() []byte { return v.encoded }

func TestCustomPublicEncoding(t *testing.T) {
	desc := privateMLKEMDescriptor(0xff01, pqc.Security{})
	dk, err := mlkem.GenerateKey768()
	if err != nil {
		t.Fatal(err)
	}
	ek := dk.Encapsulator()
	original := ek.Bytes()
	desc.NewPublicKey = func(raw []byte) (crypto.Encapsulator, error) { return publicView{ek, raw}, nil }
	k, err := NewPrivateKEM(desc)
	if err != nil {
		t.Fatal(err)
	}
	input := bytes.Clone(original)
	pk, err := k.NewPublicKey(input)
	if err != nil {
		t.Fatal(err)
	}
	clear(input)
	out := pk.Bytes()
	if !bytes.Equal(out, original) {
		t.Fatal("input buffer retained by public key")
	}
	clear(out)
	if !bytes.Equal(pk.Bytes(), original) {
		t.Fatal("public encoding aliases the stored bytes")
	}
}

func TestCustomEncodingLength(t *testing.T) {
	desc := privateMLKEMDescriptor(0xff01, pqc.Security{})
	desc.PublicKeySize++
	calls := 0
	desc.DestroyPrivateKey = func(crypto.Decapsulator) { calls++ }
	k, err := NewPrivateKEM(desc)
	if err != nil {
		t.Fatal(err)
	}
	if sk, err := k.GenerateKey(); sk != nil || !errors.Is(err, pqc.ErrInvalidKey) || calls != 1 {
		t.Fatalf("wrong public length: err=%v destroyed=%d", err, calls)
	}
	t.Run("private", checkCustomPrivateLength)
}

func checkCustomPrivateLength(t *testing.T) {
	desc := privateMLKEMDescriptor(0xff01, pqc.Security{})
	partial := bytes.Repeat([]byte{1}, desc.PrivateKeySize-1)
	desc.PrivateKeyBytes = func(crypto.Decapsulator) ([]byte, error) { return partial, nil }
	k, err := NewPrivateKEM(desc)
	if err != nil {
		t.Fatal(err)
	}
	sk, err := k.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if raw, err := sk.Bytes(); raw != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("wrong private length: %v", err)
	}
	if !bytes.Equal(partial, make([]byte, len(partial))) {
		t.Fatal("invalid secret bytes left uncleared")
	}
}
