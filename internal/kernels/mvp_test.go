package kernels_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"testing"

	"gosuda.org/pqc/internal/kernels"
)

type edgeCorpusFile struct {
	Package   string  `json:"package"`
	Predicate string  `json:"predicate"`
	Values    []int64 `json:"values"`
}

func loadEdgeCorpus(t *testing.T, name string) []int64 {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join("..", "..", "testdata", "edge", "internal_kernels", name))
	if err != nil {
		t.Fatalf("read edge corpus %s: %v", name, err)
	}
	var c edgeCorpusFile
	if err := json.Unmarshal(raw, &c); err != nil {
		t.Fatalf("unmarshal edge corpus %s: %v", name, err)
	}
	return c.Values
}

func TestReplayEdgeCorpora(t *testing.T) {
	replayMontgomeryEdge(t)
	replayBarrettEdge(t)
	replayCompress4Edge(t)
}

func replayMontgomeryEdge(t *testing.T) {
	t.Helper()
	const q = 3329
	for _, a := range loadEdgeCorpus(t, "montgomery_reduce.json") {
		r := kernels.MontgomeryReduce(int32(a))
		if r <= -q || r >= q || ((int64(r)*65536-a)%q) != 0 {
			t.Fatalf("edge montgomery(%d) = %d", a, r)
		}
	}
}

func replayBarrettEdge(t *testing.T) {
	t.Helper()
	const q = 3329
	for _, a := range loadEdgeCorpus(t, "barrett_reduce.json") {
		r := kernels.BarrettReduce(int16(a))
		if r < -1664 || r > 1664 || ((a-int64(r))%q) != 0 {
			t.Fatalf("edge barrett(%d) = %d", a, r)
		}
	}
}

func replayCompress4Edge(t *testing.T) {
	t.Helper()
	const q = 3329
	for _, x := range loadEdgeCorpus(t, "compress4.json") {
		got := kernels.Compress4(uint16(x))
		want := uint8(((uint32(x)*32 + q) / (2 * q)) & 15)
		if got != want {
			t.Fatalf("edge compress4(%d) = %d, want %d", x, got, want)
		}
	}
}

func TestMontgomeryReduceExhaustiveBoundaries(t *testing.T) {
	const q = 3329
	const minA = -32768 * q
	const maxA = 32768*q - 1

	samples := []int32{
		minA, minA + 1, -1000000, -q * q, -65536, -q, -1, 0, 1, q, 65536, q * q, 1000000, maxA - 1, maxA,
	}
	for a := int32(minA); a <= maxA; a += 997 {
		samples = append(samples, a)
	}
	for _, a := range samples {
		r := kernels.MontgomeryReduce(a)
		if r <= -q || r >= q {
			t.Fatalf("MontgomeryReduce(%d) = %d out of (-%d, %d)", a, r, q, q)
		}
		lhs := (int64(r) * 65536) % q
		if lhs < 0 {
			lhs += q
		}
		rhs := int64(a) % q
		if rhs < 0 {
			rhs += q
		}
		if lhs != rhs {
			t.Fatalf("MontgomeryReduce(%d) = %d: congruence failed (%d != %d mod %d)", a, r, lhs, rhs, q)
		}
	}
}

func TestBarrettReduceExhaustive(t *testing.T) {
	const q = 3329
	for x := -32768; x <= 32767; x++ {
		a := int16(x)
		r := kernels.BarrettReduce(a)
		if r < -1664 || r > 1664 {
			t.Fatalf("BarrettReduce(%d) = %d out of [-1664, 1664]", a, r)
		}
		if (int(a)-int(r))%q != 0 {
			t.Fatalf("BarrettReduce(%d) = %d not congruent mod %d", a, r, q)
		}
	}
}

func TestCompress4Exhaustive(t *testing.T) {
	const q = 3329
	for x := range uint16(q) {
		got := kernels.Compress4(x)
		want := uint8(((uint32(x)*32 + q) / (2 * q)) & 15)
		if got != want {
			t.Fatalf("Compress4(%d) = %d, want %d", x, got, want)
		}
	}
}

func TestKeccakF1600RoundVector(t *testing.T) {
	// Single round on zero state with RC[0]=1 sets lane 0 to 1 and leaves other lanes 0.
	var zero [25]uint64
	kernels.KeccakF1600Round(&zero, 0x0000000000000001)
	if zero[0] != 1 {
		t.Fatalf("round 0 on zero state: lane 0 = %#x, want 1", zero[0])
	}
	// Second round with RC[1]=0x8082 exercises full theta/rho/pi/chi diffusion.
	kernels.KeccakF1600Round(&zero, 0x0000000000008082)
	if zero[0] == 0 || zero[1] == 0 || zero[10] == 0 {
		t.Fatalf("round 1 diffusion failed: %x", zero)
	}
}

func TestGF2XorBlock8ParityAndZeroAlloc(t *testing.T) {
	var dstA, dstB, src [8]uint64
	for i := range src {
		dstA[i] = uint64(i+1) * 0x0123456789ABCDEF
		dstB[i] = dstA[i]
		src[i] = uint64(i+17) * 0xFEDCBA9876543210
	}
	kernels.GF2XorBlock8PureGo(&dstA, &src)
	kernels.GF2XorBlock8(&dstB, &src)
	if dstA != dstB {
		t.Fatalf("GF2XorBlock8 mismatch:\nunsafe %x\npurego %x", dstB, dstA)
	}

	var kState [25]uint64
	if allocs := testing.AllocsPerRun(100, func() {
		kernels.GF2XorBlock8(&dstB, &src)
		kernels.KeccakF1600Round(&kState, 1)
		_ = kernels.MontgomeryReduce(123456)
		_ = kernels.BarrettReduce(12345)
		_ = kernels.Compress4(1664)
	}); allocs != 0 {
		t.Fatalf("kernel allocs = %v, want 0", allocs)
	}
}
