package audit

import (
	"runtime"
	"slices"
)

// RepoPackages holds the canonical audited package lists for the single root module
// (gosuda.org/pqc), shared by cmd/ctaudit and audit tests to prevent drift.
type RepoPackages struct {
	CTPkgs            []string
	ExpNonCTPkgs      []string
	ExpFixedWidthPkgs []string
	ExpObjdumpPkgs    []string
	ZeroizePkgs       []string
	AllPkgs           []string
}

var (
	defaultCTPkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/prehash", "./internal/ed448",
		"./internal/ctxaead",
		"./aead/aegis256", "./aead/aesgcmsiv", "./aead/xaes256gcm",
		"./curve/x448", "./curve/ed448", "./curve/decaf448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh", "./kem/hybrid/openssh",
		"./kem/sntrup", "./kem/hqc", "./kem/frodo", "./kem/mceliece",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./sign/stateful/lms", "./sign/stateful/xmss",
	}
	defaultExpNonCTPkgs = []string{
		"./sign/exp/internal/fndsaint", "./sign/exp/internal/voleith",
		"./sign/exp/fndsa", "./sign/exp/faest", "./sign/exp/mayo", "./sign/exp/sdith", "./sign/exp/uov",
	}
	defaultExpObjdumpPkgs = []string{
		"./sign/exp/internal/fndsaint", "./sign/exp/internal/voleith",
		"./sign/exp/faest", "./sign/exp/mayo", "./sign/exp/sdith", "./sign/exp/uov",
	}
	defaultZeroizePkgs = []string{
		".",
		"./rng/drbg",
		"./internal/subtleext", "./internal/keccak", "./internal/ed448",
		"./internal/cascade", "./internal/boxaead", "./internal/ctxaead",
		"./aead/aegis256", "./aead/aesgcmsiv", "./aead/xaes256gcm",
		"./curve/x448", "./curve/ed448", "./curve/decaf448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh", "./kem/hybrid/openssh",
		"./kem/sntrup", "./kem/hqc", "./kem/frodo", "./kem/mceliece",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./sign/stateful/lms", "./sign/stateful/xmss",
		"./sign/exp/internal/voleith",
		"./sign/exp/fndsa", "./sign/exp/faest", "./sign/exp/mayo", "./sign/exp/sdith", "./sign/exp/uov",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./cascade", "./cascade/cookie", "./cascade/netconn", "./x509key",
	}
	defaultAllPkgs = []string{
		".",
		"./rng", "./rng/drbg", "./internal/entropy", "./internal/policy", "./internal/signadapter", "./internal/streamio", "./pqcfile", "./kem/hybrid/internal/xkem",
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./internal/boxaead", "./internal/cascade", "./internal/ctxaead", "./internal/ed448",
		"./internal/cpu", "./internal/wire", "./internal/secretmem", "./internal/slicealias", "./internal/prehash",
		"./aead/aegis256", "./aead/aesgcmsiv", "./aead/xaes256gcm",
		"./curve/x448", "./curve/ed448", "./curve/decaf448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh", "./kem/hybrid/openssh",
		"./kem/sntrup", "./kem/hqc", "./kem/frodo", "./kem/mceliece",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./sign/stateful", "./sign/stateful/internal/statecore", "./sign/stateful/lms", "./sign/stateful/xmss", "./sign/stateful/statefultest",
		"./sign/exp/internal/fndsaint", "./sign/exp/internal/voleith", "./sign/exp/internal/sigapi", "./sign/exp/internal/sigtest",
		"./sign/exp/fndsa", "./sign/exp/faest", "./sign/exp/mayo", "./sign/exp/sdith", "./sign/exp/uov",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./cascade", "./cascade/cookie", "./cascade/netconn", "./suites", "./x509key", "./registry",
	}
)

func optionalGo127Pkgs() []string {
	v := runtime.Version()
	if len(v) >= 6 && v[:6] >= "go1.27" {
		return []string{"./sign/mldsa/stdinterop"}
	}
	return nil
}

// DefaultRepoPackages returns the canonical package lists for all ctaudit gates.
func DefaultRepoPackages() RepoPackages {
	opt := optionalGo127Pkgs()
	return RepoPackages{
		CTPkgs:            slices.Concat(defaultCTPkgs, opt),
		ExpNonCTPkgs:      slices.Clone(defaultExpNonCTPkgs),
		ExpFixedWidthPkgs: slices.Clone(defaultExpNonCTPkgs),
		ExpObjdumpPkgs:    slices.Clone(defaultExpObjdumpPkgs),
		ZeroizePkgs:       slices.Clone(defaultZeroizePkgs),
		AllPkgs:           slices.Concat(defaultAllPkgs, opt),
	}
}
