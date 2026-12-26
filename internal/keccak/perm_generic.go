//go:build purego || (!arm64 && !amd64)

package keccak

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
func permute24x4Arch(s0, s1, s2, s3 *[25]uint64) {
	permute24PureGo(s0)
	permute24PureGo(s1)
	permute24PureGo(s2)
	permute24PureGo(s3)
}
