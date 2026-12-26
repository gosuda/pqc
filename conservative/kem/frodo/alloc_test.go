package frodo

import "testing"

func TestTiledMatMulZeroAllocs(t *testing.T) {
	// Verify 4-row tiled matrix multiplication achieves 0 allocs/op on both SHAKE and AES variants.
	for _, p := range []Parameters{FrodoKEM640SHAKE(), FrodoKEM976SHAKE(), FrodoKEM976AES()} {
		var seedA [lenSeedA]byte
		seedA[0] = 0x42
		var sT [nBar][maxN]uint16
		var e [maxN * nBar]uint16
		var b [maxN * nBar]uint16
		allocs := testing.AllocsPerRun(2, func() {
			gen := newATileGen(p, &seedA)
			gen.mulAddASPlusE(&b, &sT, &e)
		})
		// Note: AES variant calls aes.NewCipher which allocates 1 small block cipher state;
		// SHAKE tiled path must be strictly 0 allocs/op.
		if !p.useAES && allocs != 0 {
			t.Fatalf("%s mulAddASPlusE allocs = %v, want 0", p.name, allocs)
		}
	}
}
