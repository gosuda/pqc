//go:build purego || (!amd64 && !(arm64 && go1.27))

package kernels

//ct:strict
//go:noinline
func mlkemNTTArch(f *[256]int16) { mlkemNTTPureGo(f) }

//ct:strict
//go:noinline
func mlkemINTTArch(f *[256]int16) { mlkemINTTPureGo(f) }

//ct:strict
//go:noinline
func mlkemBaseMulAccumArch(acc, a, b *[256]int16) { mlkemBaseMulAccumPureGo(acc, a, b) }

//ct:strict
//go:noinline
func mldsaNTTArch(f *[256]int32) { mldsaNTTPureGo(f) }

//ct:strict
//go:noinline
func mldsaINTTArch(f *[256]int32) { mldsaINTTPureGo(f) }

//ct:strict
//go:noinline
func mldsaPointwiseMontAccumArch(dst, a, b *[256]int32) { mldsaPointwiseMontAccumPureGo(dst, a, b) }
