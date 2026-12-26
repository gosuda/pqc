//go:build arm64 && !purego && go1.27

package kernels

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
func mlkemNTTArch(f *[256]int16) { mlkemNTTAsm(f) }

//ct:strict
//go:noinline
func mlkemINTTArch(f *[256]int16) { mlkemINTTAsm(f) }

//ct:strict
//go:noinline
func mlkemBaseMulAccumArch(acc, a, b *[256]int16) { mlkemBaseMulAccumAsm(acc, a, b) }

//ct:strict
//go:noinline
func mldsaNTTArch(f *[256]int32) { mldsaNTTAsm(f) }

//ct:strict
//go:noinline
func mldsaINTTArch(f *[256]int32) { mldsaINTTAsm(f) }

//ct:strict
//go:noinline
func mldsaPointwiseMontAccumArch(dst, a, b *[256]int32) { mldsaPointwiseMontAccumAsm(dst, a, b) }
