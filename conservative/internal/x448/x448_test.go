package x448

import (
	"testing"

	"gosuda.org/pqc/conservative/internal/subtleext"
)

func TestDelegateSmoke(t *testing.T) {
	var sk, pk, ss, zero [Size]byte
	sk[0] = 0x42
	sk[55] = 0x99
	ScalarBaseMult(&pk, &sk)
	ScalarMult(&ss, &sk, &pk)
	if subtleext.IsZero56(&ss) == 1 {
		t.Fatal("unexpected zero shared secret")
	}
	var z [32]byte
	z[0] = 0xAA
	var rej [Size]byte
	ScalarMultImplicitReject(&rej, &sk, &zero, RejectContext{Label: "lbl", Z: &z})
	if subtleext.IsZero56(&rej) == 1 {
		t.Fatal("implicit reject returned all zeros")
	}
}
