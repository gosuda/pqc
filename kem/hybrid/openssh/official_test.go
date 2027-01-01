package openssh

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"os"
	"slices"
	"testing"
)

// draft-ietf-sshm-ntruprime-ssh-06, Appendix A, Figure 1. No private keys
// are published, so this tests the wire components and combiner, not key exchange.
func TestOfficialOpenSSHAppendixA(t *testing.T) {
	data, err := os.ReadFile("testdata/ssh-06-appendix-a.json")
	if err != nil {
		t.Fatal(err)
	}
	var fields map[string]string
	if err := json.Unmarshal(data, &fields); err != nil {
		t.Fatal(err)
	}
	get := func(t *testing.T, name string) []byte {
		t.Helper()
		b, err := hex.DecodeString(fields[name])
		if err != nil || len(b) == 0 {
			t.Fatalf("invalid fixture field %q: %v", name, err)
		}
		return b
	}
	t.Run("combiner", func(t *testing.T) {
		pqSS, xSS := get(t, "client kem key"), get(t, "shared secret")
		var input [opensshCoreCombinerInputSize]byte
		if !buildOpenSSHCombinerInputCore(&input, pqSS, xSS) || !bytes.Equal(input[:], get(t, "concatenation of KEM key and ECDH shared key")) {
			t.Fatal("combiner input differs from Appendix A")
		}
		// Appendix A encodes the SHA-512 output as an SSH string. The KEM
		// returns only its payload, without the SSH uint32 length prefix.
		encoded := get(t, "encoded shared secret")
		if len(encoded) != 4+SharedKeySize || binary.BigEndian.Uint32(encoded) != SharedKeySize {
			t.Fatal("incorrect SSH string encoding in fixture")
		}
		var out [SharedKeySize]byte
		if !combineOpenSSH(&out, pqSS, xSS) || !bytes.Equal(out[:], encoded[4:]) {
			t.Fatalf("combined shared secret = %x, want %x", out, encoded[4:])
		}
	})
	t.Run("client-public-key", func(t *testing.T) {
		pq, x := get(t, "client public key sntrup761"), get(t, "client public key c25519")
		want := slices.Concat(pq, x)
		var packed [PublicKeySize]byte
		if !packOpenSSHPublicKeyCore(&packed, pq, x) || !bytes.Equal(packed[:], want) {
			t.Fatal("packed client public key differs from Appendix A")
		}
		pk, err := ImportPublicKey(want)
		if err != nil {
			t.Fatal(err)
		}
		pqRaw, pqErr := pk.pq.ExportRaw()
		raw, rawErr := pk.ExportRaw()
		if pqErr != nil || rawErr != nil || !bytes.Equal(pqRaw, pq) || !bytes.Equal(pk.x25.Bytes(), x) || !bytes.Equal(raw, want) {
			t.Fatal("parsed client public key differs from Appendix A")
		}
	})
	t.Run("server-ciphertext", func(t *testing.T) {
		pq, x := get(t, "server cipher text"), get(t, "server public key c25519")
		want := slices.Concat(pq, x)
		var packed [CiphertextSize]byte
		if !packOpenSSHCiphertextCore(&packed, pq, x) || !bytes.Equal(packed[:], want) {
			t.Fatal("packed server ciphertext differs from Appendix A")
		}
		var pqCT [opensshCoreSNTRUPCTSize]byte
		var xPK [opensshCoreX25519Size]byte
		if !splitOpenSSHCiphertextCore(&pqCT, &xPK, want) || !bytes.Equal(pqCT[:], pq) || !bytes.Equal(xPK[:], x) {
			t.Fatal("parsed server ciphertext differs from Appendix A")
		}
	})
}
