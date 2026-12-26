//go:build amd64 && !purego

package kernels

import "gosuda.org/pqc/internal/cpu"

//ct:strict
//go:noescape
func mlkemNTTAsm(f *[256]int16)

//ct:strict
//go:noescape
func mlkemINTTAsm(f *[256]int16)

//ct:strict
//go:noescape
func mlkemBaseMulAccumAsm(acc, a, b *[256]int16)

//ct:strict
//go:noescape
func mldsaNTTAsm(f *[256]int32)

//ct:strict
//go:noescape
func mldsaINTTAsm(f *[256]int32)

//ct:strict
//go:noescape
func mldsaPointwiseMontAccumAsm(dst, a, b *[256]int32)

//ct:strict
//go:noinline
func mlkemNTTArch(f *[256]int16) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		mlkemNTTAsm(f)
		return
	}
	mlkemNTTPureGo(f)
}

//ct:strict
//go:noinline
func mlkemINTTArch(f *[256]int16) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		mlkemINTTAsm(f)
		return
	}
	mlkemINTTPureGo(f)
}

//ct:strict
//go:noinline
func mlkemBaseMulAccumArch(acc, a, b *[256]int16) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		mlkemBaseMulAccumAsm(acc, a, b)
		return
	}
	mlkemBaseMulAccumPureGo(acc, a, b)
}

//ct:strict
//go:noinline
func mldsaNTTArch(f *[256]int32) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		mldsaNTTAsm(f)
		return
	}
	mldsaNTTPureGo(f)
}

//ct:strict
//go:noinline
func mldsaINTTArch(f *[256]int32) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		mldsaINTTAsm(f)
		return
	}
	mldsaINTTPureGo(f)
}

//ct:strict
//go:noinline
func mldsaPointwiseMontAccumArch(dst, a, b *[256]int32) {
	if cpu.HasAVX2() { // ct:public-branch(cpu-dispatch)
		mldsaPointwiseMontAccumAsm(dst, a, b)
		return
	}
	mldsaPointwiseMontAccumPureGo(dst, a, b)
}
