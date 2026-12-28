package audit

import (
	"runtime"
	"slices"
)

// RepoPackages holds the canonical audited package lists across all three repository modules
// (root, conservative, and exp), shared by cmd/ctaudit and audit tests to prevent drift.
type RepoPackages struct {
	RootBCE          []string
	RootFixedWidth   []string
	RootObjdump      []string
	RootZeroize      []string
	RootAll          []string
	ConservativeBCE  []string
	ConservativeFW   []string
	ConservativeObj  []string
	ConservativeZero []string
	ConservativeAll  []string
	ExpFixedWidth    []string
	ExpObjdump       []string
	ExpZeroize       []string
	ExpAll           []string
}

var (
	defaultRootCryptoPkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/prehash", "./internal/ed448",
		"./x448", "./ed448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
	}
	defaultRootAllPkgs = []string{
		".",
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/boxaead", "./internal/cascade", "./internal/ed448",
		"./internal/cpu", "./internal/wire", "./internal/secretmem", "./internal/slicealias", "./internal/prehash",
		"./x448", "./ed448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./authbox/psk", "./x509key", "./registry",
	}
	defaultRootZeroizePkgs = []string{
		".",
		"./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/ed448",
		"./internal/cascade", "./internal/boxaead",
		"./x448", "./ed448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./authbox/psk", "./x509key",
	}
	defaultConsCryptoPkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful/lms", "./sign/stateful/xmss",
	}
	defaultConsZeroizePkgs = []string{
		"./internal/subtleext", "./internal/keccak",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful/lms", "./sign/stateful/xmss",
	}
	defaultConsAllPkgs = []string{
		".",
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./internal/cpu", "./internal/secretmem", "./internal/slicealias",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful", "./sign/stateful/internal/statecore", "./sign/stateful/lms", "./sign/stateful/xmss", "./sign/stateful/statefultest",
		"./suite",
	}
	defaultExpCryptoPkgs = []string{
		"./internal/subtleext", "./internal/voleith", "./internal/fndsaint",
		"./sign/fndsa", "./sign/faest", "./sign/mayo", "./sign/sdith", "./sign/uov",
	}
	defaultExpObjdumpPkgs = []string{
		"./internal/subtleext", "./internal/voleith", "./internal/fndsaint",
		"./sign/faest", "./sign/mayo", "./sign/sdith", "./sign/uov",
	}
	defaultExpZeroizePkgs = []string{
		"./internal/subtleext", "./internal/voleith",
		"./cascade",
		"./sign/fndsa", "./sign/faest", "./sign/mayo", "./sign/sdith", "./sign/uov",
	}
	defaultExpAllPkgs = []string{
		".",
		"./internal/subtleext", "./internal/secretmem", "./internal/fndsaint",
		"./internal/voleith", "./internal/sigtest", "./internal/slicealias",
		"./cascade",
		"./sign/fndsa", "./sign/faest", "./sign/mayo", "./sign/sdith", "./sign/uov",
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
		RootBCE:          slices.Concat(defaultRootCryptoPkgs, opt),
		RootFixedWidth:   slices.Concat(defaultRootCryptoPkgs, opt),
		RootObjdump:      slices.Concat(defaultRootCryptoPkgs, opt),
		RootZeroize:      slices.Clone(defaultRootZeroizePkgs),
		RootAll:          slices.Concat(defaultRootAllPkgs, opt),
		ConservativeBCE:  slices.Clone(defaultConsCryptoPkgs),
		ConservativeFW:   slices.Clone(defaultConsCryptoPkgs),
		ConservativeObj:  slices.Clone(defaultConsCryptoPkgs),
		ConservativeZero: slices.Clone(defaultConsZeroizePkgs),
		ConservativeAll:  slices.Clone(defaultConsAllPkgs),
		ExpFixedWidth:    slices.Clone(defaultExpCryptoPkgs),
		ExpObjdump:       slices.Clone(defaultExpObjdumpPkgs),
		ExpZeroize:       slices.Clone(defaultExpZeroizePkgs),
		ExpAll:           slices.Clone(defaultExpAllPkgs),
	}
}
