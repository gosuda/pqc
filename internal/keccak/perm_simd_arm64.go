//go:build arm64 && goexperiment.simd && go1.27 && !purego

package keccak

import (
	"runtime"
	"simd/archsimd"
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
func clearLanes2SIMD(lanes *[25][2]uint64) {
	for i := range 25 { // ct:public-loop
		lanes[i][0] = 0
		lanes[i][1] = 0
	}
	runtime.KeepAlive(lanes)
}

//ct:strict
//go:noinline
func clearSIMDVec25Arm64(v *[25]archsimd.Uint64x2) {
	z := archsimd.BroadcastUint64x2(0)
	for i := range 25 { // ct:public-loop
		v[i] = z
	}
	runtime.KeepAlive(v)
}

//ct:strict
//go:noinline
func clearSIMDVec5Arm64(v *[5]archsimd.Uint64x2) {
	z := archsimd.BroadcastUint64x2(0)
	for i := range 5 { // ct:public-loop
		v[i] = z
	}
	runtime.KeepAlive(v)
}

func rotlNEON(v archsimd.Uint64x2, k uint64) archsimd.Uint64x2 {
	return v.ShiftAllLeft(k).Or(v.ShiftAllRight(64 - k))
}

//ct:strict
//go:noinline
func simdRhoPiNEON(a, b *[25]archsimd.Uint64x2, d *[5]archsimd.Uint64x2) {
	b[0] = a[0].Xor(d[0])
	b[10] = rotlNEON(a[1].Xor(d[1]), 1)
	b[20] = rotlNEON(a[2].Xor(d[2]), 62)
	b[5] = rotlNEON(a[3].Xor(d[3]), 28)
	b[15] = rotlNEON(a[4].Xor(d[4]), 27)
	b[16] = rotlNEON(a[5].Xor(d[0]), 36)
	b[1] = rotlNEON(a[6].Xor(d[1]), 44)
	b[11] = rotlNEON(a[7].Xor(d[2]), 6)
	b[21] = rotlNEON(a[8].Xor(d[3]), 55)
	b[6] = rotlNEON(a[9].Xor(d[4]), 20)
	b[7] = rotlNEON(a[10].Xor(d[0]), 3)
	b[17] = rotlNEON(a[11].Xor(d[1]), 10)
	b[2] = rotlNEON(a[12].Xor(d[2]), 43)
	b[12] = rotlNEON(a[13].Xor(d[3]), 25)
	b[22] = rotlNEON(a[14].Xor(d[4]), 39)
	b[23] = rotlNEON(a[15].Xor(d[0]), 41)
	b[8] = rotlNEON(a[16].Xor(d[1]), 45)
	b[18] = rotlNEON(a[17].Xor(d[2]), 15)
	b[3] = rotlNEON(a[18].Xor(d[3]), 21)
	b[13] = rotlNEON(a[19].Xor(d[4]), 8)
	b[14] = rotlNEON(a[20].Xor(d[0]), 18)
	b[24] = rotlNEON(a[21].Xor(d[1]), 2)
	b[9] = rotlNEON(a[22].Xor(d[2]), 61)
	b[19] = rotlNEON(a[23].Xor(d[3]), 56)
	b[4] = rotlNEON(a[24].Xor(d[4]), 14)
}

//ct:strict
//go:noinline
func permute24x4Arch(s0, s1, s2, s3 *[25]uint64) {
	permute24x2ArchSIMD(s0, s1)
	permute24x2ArchSIMD(s2, s3)
}

//ct:strict
//go:noinline
func permute24x2ArchSIMD(s0, s1 *[25]uint64) {
	var lanes [25][2]uint64        // ct:public-branch(stack-zero)
	var a, b [25]archsimd.Uint64x2 // ct:public-branch(stack-zero)
	var c, d [5]archsimd.Uint64x2
	for i := range 25 { // ct:public-loop
		lanes[i][0] = s0[i]
		lanes[i][1] = s1[i]
		a[i] = archsimd.LoadUint64x2Array(&lanes[i])
	}
	for r := range 24 { // ct:public-loop
		for x := range 5 { // ct:public-loop
			c[x] = a[x].Xor(a[x+5]).Xor(a[x+10]).Xor(a[x+15]).Xor(a[x+20])
		}
		d[0] = c[4].Xor(rotlNEON(c[1], 1))
		d[1] = c[0].Xor(rotlNEON(c[2], 1))
		d[2] = c[1].Xor(rotlNEON(c[3], 1))
		d[3] = c[2].Xor(rotlNEON(c[4], 1))
		d[4] = c[3].Xor(rotlNEON(c[0], 1))
		simdRhoPiNEON(&a, &b, &d)
		for row := range 5 { // ct:public-loop
			base := row * 5
			a[base+0] = b[base+0].Xor(b[base+2].AndNot(b[base+1]))
			a[base+1] = b[base+1].Xor(b[base+3].AndNot(b[base+2]))
			a[base+2] = b[base+2].Xor(b[base+4].AndNot(b[base+3]))
			a[base+3] = b[base+3].Xor(b[base+0].AndNot(b[base+4]))
			a[base+4] = b[base+4].Xor(b[base+1].AndNot(b[base+0]))
		}
		a[0] = a[0].Xor(archsimd.BroadcastUint64x2(roundConstants[r]))
	}
	for i := range 25 { // ct:public-loop
		a[i].StoreArray(&lanes[i])
		s0[i] = lanes[i][0]
		s1[i] = lanes[i][1]
	}
	clearLanes2SIMD(&lanes)
	clearSIMDVec5Arm64(&c)
	clearSIMDVec5Arm64(&d)
	clearSIMDVec25Arm64(&a)
	clearSIMDVec25Arm64(&b)
}
