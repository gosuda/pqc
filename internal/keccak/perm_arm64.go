//go:build arm64 && !purego && (!goexperiment.simd || !go1.27)

package keccak

import (
	"runtime"

	"gosuda.org/pqc/internal/cpu"
)

//ct:strict
//go:noescape
func keccakF1600x1SHA3_24(state *[25]uint64)

//ct:strict
//go:noescape
func keccakF1600x1SHA3_12(state *[25]uint64)

//ct:strict
//go:noescape
func keccakF1600x2SHA3_24(state *[25][2]uint64)

//ct:strict
//go:noinline
func permute24Arch(a *[25]uint64) {
	if cpu.HasARM64SHA3() { // ct:public-branch(cpu-dispatch)
		keccakF1600x1SHA3_24(a)
		return
	}
	permute24PureGo(a)
}

//ct:strict
//go:noinline
func permute12Arch(a *[25]uint64) {
	if cpu.HasARM64SHA3() { // ct:public-branch(cpu-dispatch)
		keccakF1600x1SHA3_12(a)
		return
	}
	permute12PureGo(a)
}

//ct:strict
//go:noinline
func permute24x4Arch(s0, s1, s2, s3 *[25]uint64) {
	if cpu.HasARM64SHA3() { // ct:public-branch(cpu-dispatch)
		permute24x2SHA3(s0, s1)
		permute24x2SHA3(s2, s3)
		return
	}
	permute24PureGo(s0)
	permute24PureGo(s1)
	permute24PureGo(s2)
	permute24PureGo(s3)
}

//ct:strict
//go:noinline
func clearLanes2(lanes *[25][2]uint64) {
	for i := range 25 { // ct:public-loop
		lanes[i][0] = 0
		lanes[i][1] = 0
	}
	runtime.KeepAlive(lanes)
}

//ct:strict
//go:noinline
func permute24x2SHA3(a, b *[25]uint64) {
	var lanes [25][2]uint64 // ct:public-branch(stack-zero)
	for i := range 25 {     // ct:public-loop
		lanes[i][0] = a[i]
		lanes[i][1] = b[i]
	}
	keccakF1600x2SHA3_24(&lanes)
	for i := range 25 { // ct:public-loop
		a[i] = lanes[i][0]
		b[i] = lanes[i][1]
	}
	clearLanes2(&lanes)
}
