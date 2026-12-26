//go:build amd64 && !purego && (!goexperiment.simd || !go1.27)

package keccak

import (
	"runtime"

	"gosuda.org/pqc/internal/cpu"
)

//ct:strict
//go:noescape
func keccakF1600RoundX4AVX2(state, tmp *[25][4]uint64, rc uint64)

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
func clearLanes4(lanes *[25][4]uint64) {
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
		permute24x4AVX2(&lanes)
		for i := range 25 { // ct:public-loop
			s0[i] = lanes[i][0]
			s1[i] = lanes[i][1]
			s2[i] = lanes[i][2]
			s3[i] = lanes[i][3]
		}
		clearLanes4(&lanes)
		return
	}
	permute24PureGo(s0)
	permute24PureGo(s1)
	permute24PureGo(s2)
	permute24PureGo(s3)
}

//ct:strict
//go:noinline
func permute24x4AVX2(lanes *[25][4]uint64) {
	var tmp [25][4]uint64 // ct:public-branch(stack-zero)
	for r := range 24 {   // ct:public-loop
		keccakF1600RoundX4AVX2(lanes, &tmp, roundConstants[r])
	}
	clearLanes4(&tmp)
}
