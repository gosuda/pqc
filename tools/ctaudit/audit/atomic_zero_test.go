package audit

import "testing"

func TestAtomicZeroization(t *testing.T) {
	for _, arch := range []string{"amd64", "arm64"} {
		t.Run(arch, func(t *testing.T) {
			err := CheckZeroizeObjdumpArch(t.Context(), testRepoRoot(t), []string{"./internal/subtleext", "./sign/slhdsa", "./sign/mldsa", "./rng/drbg"}, arch)
			if err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestAtomicStoreRequiresZeroSource(t *testing.T) {
	for _, tc := range []struct {
		inst string
		want bool
	}{
		{"STLR ZR, (R2)", true},
		{"STLR R3, (R5)", false},
		{"STLR ZR, (RSP)", false},
		{"XCHGQ AX, (DX)", true},
		{"XCHGQ CX, (DX)", false},
		{"XCHGQ AX, (SP)", false},
	} {
		if isStoreFromZeroReg(tc.inst, map[string]bool{"ZR": true, "AX": true}) != tc.want {
			t.Fatalf("bad store classification: %s", tc.inst)
		}
	}
	regs := map[string]bool{"AX": true}
	updateZeroRegs("XCHGQ AX, (SP)", regs)
	if isStoreFromZeroReg("MOVQ AX, (DX)", regs) {
		t.Fatal("XCHG result treated as a known zero")
	}
}
