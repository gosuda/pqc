package xaes256gcm_test

import (
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/aead/xaes256gcm"
)

func TestFIPS140OnlyContract(t *testing.T) {
	if !fips140.Enforced() {
		t.Skip("requires GODEBUG=fips140=only")
	}
	for _, tc := range []struct {
		name string
		new  func([]byte) (pqc.AEAD, error)
	}{
		{"New", xaes256gcm.New},
		{"NewCTX", xaes256gcm.NewCTX},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var key [xaes256gcm.KeySize]byte
			if _, err := tc.new(key[:]); !errors.Is(err, pqc.ErrUnsupportedSuite) {
				t.Fatalf("valid key: got %v, want ErrUnsupportedSuite", err)
			}
			if _, err := tc.new(key[:len(key)-1]); !errors.Is(err, pqc.ErrInvalidKey) {
				t.Fatalf("short key: got %v, want ErrInvalidKey", err)
			}
		})
	}
}
