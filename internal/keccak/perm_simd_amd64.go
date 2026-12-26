//go:build amd64 && goexperiment.simd && go1.27 && !purego

package keccak

import (
	"runtime"
	"simd/archsimd"

	"gosuda.org/pqc/internal/cpu"
)

//ct:strict
//go:noinline
func permute24Arch(a *[25]uint64) {
	permute24PureGo(a)
}

//ct:strict
//go:noinline
func permute12Arch(a *[25]uint64) {
	permute12PureGo(a)
}

//ct:strict
//go:noinline
func clearLanes4SIMD(lanes *[25][4]uint64) {
	for i := range 25 { // ct:public-loop
		lanes[i][0] = 0
		lanes[i][1] = 0
		lanes[i][2] = 0
		lanes[i][3] = 0
	}
	runtime.KeepAlive(lanes)
}

//ct:strict
//go:noinline
func permute24x4Arch(s0, s1, s2, s3 *[25]uint64) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		var lanes [25][4]uint64 // ct:public-branch(stack-zero)
		for i := range 25 {     // ct:public-loop
			lanes[i][0] = s0[i]
			lanes[i][1] = s1[i]
			lanes[i][2] = s2[i]
			lanes[i][3] = s3[i]
		}
		permute24x4ArchSIMD(&lanes)
		for i := range 25 { // ct:public-loop
			s0[i] = lanes[i][0]
			s1[i] = lanes[i][1]
			s2[i] = lanes[i][2]
			s3[i] = lanes[i][3]
		}
		clearLanes4SIMD(&lanes)
		return
	}
	permute24PureGo(s0)
	permute24PureGo(s1)
	permute24PureGo(s2)
	permute24PureGo(s3)
}

// rotlAVX2 uses pure AVX2 ShiftAllLeft/ShiftAllRight (never AVX-512 VPROLQ) with compile-time constants.
func rotlAVX2(v archsimd.Uint64x4, k uint64) archsimd.Uint64x4 {
	return v.ShiftAllLeft(k).Or(v.ShiftAllRight(64 - k))
}

//ct:strict
//go:noinline
func simdRhoPiAVX2(a, b *[25]archsimd.Uint64x4, d *[5]archsimd.Uint64x4) {
	b[0] = a[0].Xor(d[0])
	b[10] = rotlAVX2(a[1].Xor(d[1]), 1)
	b[20] = rotlAVX2(a[2].Xor(d[2]), 62)
	b[5] = rotlAVX2(a[3].Xor(d[3]), 28)
	b[15] = rotlAVX2(a[4].Xor(d[4]), 27)
	b[16] = rotlAVX2(a[5].Xor(d[0]), 36)
	b[1] = rotlAVX2(a[6].Xor(d[1]), 44)
	b[11] = rotlAVX2(a[7].Xor(d[2]), 6)
	b[21] = rotlAVX2(a[8].Xor(d[3]), 55)
	b[6] = rotlAVX2(a[9].Xor(d[4]), 20)
	b[7] = rotlAVX2(a[10].Xor(d[0]), 3)
	b[17] = rotlAVX2(a[11].Xor(d[1]), 10)
	b[2] = rotlAVX2(a[12].Xor(d[2]), 43)
	b[12] = rotlAVX2(a[13].Xor(d[3]), 25)
	b[22] = rotlAVX2(a[14].Xor(d[4]), 39)
	b[23] = rotlAVX2(a[15].Xor(d[0]), 41)
	b[8] = rotlAVX2(a[16].Xor(d[1]), 45)
	b[18] = rotlAVX2(a[17].Xor(d[2]), 15)
	b[3] = rotlAVX2(a[18].Xor(d[3]), 21)
	b[13] = rotlAVX2(a[19].Xor(d[4]), 8)
	b[14] = rotlAVX2(a[20].Xor(d[0]), 18)
	b[24] = rotlAVX2(a[21].Xor(d[1]), 2)
	b[9] = rotlAVX2(a[22].Xor(d[2]), 61)
	b[19] = rotlAVX2(a[23].Xor(d[3]), 56)
	b[4] = rotlAVX2(a[24].Xor(d[4]), 14)
}

//ct:strict
//go:noinline
func clearSIMDVec25(v *[25]archsimd.Uint64x4) {
	z := archsimd.BroadcastUint64x4(0)
	for i := range 25 { // ct:public-loop
		v[i] = z
	}
	runtime.KeepAlive(v)
}

//ct:strict
//go:noinline
func clearSIMDVec5(v *[5]archsimd.Uint64x4) {
	z := archsimd.BroadcastUint64x4(0)
	for i := range 5 { // ct:public-loop
		v[i] = z
	}
	runtime.KeepAlive(v)
}

//ct:strict
//go:noinline
func permute24x4ArchSIMD(lanes *[25][4]uint64) {
	var a, b [25]archsimd.Uint64x4 // ct:public-branch(stack-zero)
	var c, d [5]archsimd.Uint64x4
	for i := range 25 { // ct:public-loop
		a[i] = archsimd.LoadUint64x4Array(&lanes[i])
	}
	for r := range 24 { // ct:public-loop
		for x := range 5 { // ct:public-loop
			c[x] = a[x].Xor(a[x+5]).Xor(a[x+10]).Xor(a[x+15]).Xor(a[x+20])
		}
		d[0] = c[4].Xor(rotlAVX2(c[1], 1))
		d[1] = c[0].Xor(rotlAVX2(c[2], 1))
		d[2] = c[1].Xor(rotlAVX2(c[3], 1))
		d[3] = c[2].Xor(rotlAVX2(c[4], 1))
		d[4] = c[3].Xor(rotlAVX2(c[0], 1))
		simdRhoPiAVX2(&a, &b, &d)
		for row := range 5 { // ct:public-loop
			base := row * 5
			a[base+0] = b[base+0].Xor(b[base+2].AndNot(b[base+1]))
			a[base+1] = b[base+1].Xor(b[base+3].AndNot(b[base+2]))
			a[base+2] = b[base+2].Xor(b[base+4].AndNot(b[base+3]))
			a[base+3] = b[base+3].Xor(b[base+0].AndNot(b[base+4]))
			a[base+4] = b[base+4].Xor(b[base+1].AndNot(b[base+0]))
		}
		a[0] = a[0].Xor(archsimd.BroadcastUint64x4(roundConstants[r]))
	}
	for i := range 25 { // ct:public-loop
		a[i].StoreArray(&lanes[i])
	}
	clearSIMDVec5(&c)
	clearSIMDVec5(&d)
	clearSIMDVec25(&a)
	clearSIMDVec25(&b)
}
