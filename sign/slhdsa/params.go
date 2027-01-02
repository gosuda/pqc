package slhdsa

import "gosuda.org/pqc"

type paramID uint8

const (
	paramInvalid paramID = iota
	paramSHA2_128s
	paramSHA2_128f
	paramSHA2_192s
	paramSHA2_192f
	paramSHA2_256s
	paramSHA2_256f
	paramSHAKE_128s
	paramSHAKE_128f
	paramSHAKE_192s
	paramSHAKE_192f
	paramSHAKE_256s
	paramSHAKE_256f
)

// Parameters identifies a FIPS 205 parameter set and optional signature mode.
type Parameters struct {
	id    paramID
	ph    pqc.PreHash
	bound bool
}

// WithPreHash returns a copy of p bound to one signature mode. PreHashNone
// binds Pure SLH-DSA. The other supported values bind HashSLH-DSA to that
// hash. Not every FIPS 205 pre-hash has an X.509 OID for every parameter set.
func (p Parameters) WithPreHash(ph pqc.PreHash) (Parameters, error) {
	if _, err := p.spec(); err != nil {
		return Parameters{}, err
	}
	if ph != pqc.PreHashNone && ph.DigestSize() == 0 {
		return Parameters{}, pqc.ErrUnsupportedHash
	}
	p.ph, p.bound = ph, true
	return p, nil
}

// SignatureMode returns p's binding. An unbound parameter set defaults to
// Pure SLH-DSA for message operations but also accepts explicit pre-hashes.
func (p Parameters) SignatureMode() (ph pqc.PreHash, bound bool) {
	return p.ph, p.bound
}

// SLHDSASHA2_128s returns the FIPS 205 SLH-DSA-SHA2-128s parameter set.
func SLHDSASHA2_128s() Parameters { return Parameters{id: paramSHA2_128s} }

// SLHDSASHA2_128f returns the FIPS 205 SLH-DSA-SHA2-128f parameter set.
func SLHDSASHA2_128f() Parameters { return Parameters{id: paramSHA2_128f} }

// SLHDSASHA2_192s returns the FIPS 205 SLH-DSA-SHA2-192s parameter set.
func SLHDSASHA2_192s() Parameters { return Parameters{id: paramSHA2_192s} }

// SLHDSASHA2_192f returns the FIPS 205 SLH-DSA-SHA2-192f parameter set.
func SLHDSASHA2_192f() Parameters { return Parameters{id: paramSHA2_192f} }

// SLHDSASHA2_256s returns the FIPS 205 SLH-DSA-SHA2-256s parameter set.
func SLHDSASHA2_256s() Parameters { return Parameters{id: paramSHA2_256s} }

// SLHDSASHA2_256f returns the FIPS 205 SLH-DSA-SHA2-256f parameter set.
func SLHDSASHA2_256f() Parameters { return Parameters{id: paramSHA2_256f} }

// SLHDSASHAKE_128s returns the FIPS 205 SLH-DSA-SHAKE-128s parameter set.
func SLHDSASHAKE_128s() Parameters { return Parameters{id: paramSHAKE_128s} }

// SLHDSASHAKE_128f returns the FIPS 205 SLH-DSA-SHAKE-128f parameter set.
func SLHDSASHAKE_128f() Parameters { return Parameters{id: paramSHAKE_128f} }

// SLHDSASHAKE_192s returns the FIPS 205 SLH-DSA-SHAKE-192s parameter set.
func SLHDSASHAKE_192s() Parameters { return Parameters{id: paramSHAKE_192s} }

// SLHDSASHAKE_192f returns the FIPS 205 SLH-DSA-SHAKE-192f parameter set.
func SLHDSASHAKE_192f() Parameters { return Parameters{id: paramSHAKE_192f} }

// SLHDSASHAKE_256s returns the FIPS 205 SLH-DSA-SHAKE-256s parameter set.
func SLHDSASHAKE_256s() Parameters { return Parameters{id: paramSHAKE_256s} }

// SLHDSASHAKE_256f returns the FIPS 205 SLH-DSA-SHAKE-256f parameter set.
func SLHDSASHAKE_256f() Parameters { return Parameters{id: paramSHAKE_256f} }

var paramTable = [13]paramSpec{
	paramSHA2_128s:  {name: "SLH-DSA-SHA2-128s", isSHAKE: false, n: 16, h: 63, d: 7, hp: 9, a: 12, k: 14, m: 30, sigSize: 7856},
	paramSHA2_128f:  {name: "SLH-DSA-SHA2-128f", isSHAKE: false, n: 16, h: 66, d: 22, hp: 3, a: 6, k: 33, m: 34, sigSize: 17088},
	paramSHA2_192s:  {name: "SLH-DSA-SHA2-192s", isSHAKE: false, n: 24, h: 63, d: 7, hp: 9, a: 14, k: 17, m: 39, sigSize: 16224},
	paramSHA2_192f:  {name: "SLH-DSA-SHA2-192f", isSHAKE: false, n: 24, h: 66, d: 22, hp: 3, a: 8, k: 33, m: 42, sigSize: 35664},
	paramSHA2_256s:  {name: "SLH-DSA-SHA2-256s", isSHAKE: false, n: 32, h: 64, d: 8, hp: 8, a: 14, k: 22, m: 47, sigSize: 29792},
	paramSHA2_256f:  {name: "SLH-DSA-SHA2-256f", isSHAKE: false, n: 32, h: 68, d: 17, hp: 4, a: 9, k: 35, m: 49, sigSize: 49856},
	paramSHAKE_128s: {name: "SLH-DSA-SHAKE-128s", isSHAKE: true, n: 16, h: 63, d: 7, hp: 9, a: 12, k: 14, m: 30, sigSize: 7856},
	paramSHAKE_128f: {name: "SLH-DSA-SHAKE-128f", isSHAKE: true, n: 16, h: 66, d: 22, hp: 3, a: 6, k: 33, m: 34, sigSize: 17088},
	paramSHAKE_192s: {name: "SLH-DSA-SHAKE-192s", isSHAKE: true, n: 24, h: 63, d: 7, hp: 9, a: 14, k: 17, m: 39, sigSize: 16224},
	paramSHAKE_192f: {name: "SLH-DSA-SHAKE-192f", isSHAKE: true, n: 24, h: 66, d: 22, hp: 3, a: 8, k: 33, m: 42, sigSize: 35664},
	paramSHAKE_256s: {name: "SLH-DSA-SHAKE-256s", isSHAKE: true, n: 32, h: 64, d: 8, hp: 8, a: 14, k: 22, m: 47, sigSize: 29792},
	paramSHAKE_256f: {name: "SLH-DSA-SHAKE-256f", isSHAKE: true, n: 32, h: 68, d: 17, hp: 4, a: 9, k: 35, m: 49, sigSize: 49856},
}

func (s paramSpec) wotsLen() int { return wotsLenForN(s.n) }

func (p Parameters) spec() (paramSpec, error) {
	if p.id < paramSHA2_128s || p.id > paramSHAKE_256f {
		return paramSpec{}, pqc.ErrInvalidKey
	}
	return paramTable[p.id], nil
}

// String returns the canonical FIPS 205 parameter set name.
func (p Parameters) String() string {
	s, err := p.spec()
	if err != nil {
		return "SLH-DSA-invalid"
	}
	return s.name
}

// PublicKeySize returns 2*n bytes.
func (p Parameters) PublicKeySize() int { s, _ := p.spec(); return 2 * s.n }

// ExpandedPrivateKeySize returns 4*n bytes (SK.seed || SK.prf || PK.seed || PK.root).
func (p Parameters) ExpandedPrivateKeySize() int { s, _ := p.spec(); return 4 * s.n }

// SeedSize returns 3*n bytes (SK.seed || SK.prf || PK.seed) for deterministic key generation.
func (p Parameters) SeedSize() int { s, _ := p.spec(); return 3 * s.n }

// SignatureSize returns the fixed FIPS 205 signature length in bytes.
func (p Parameters) SignatureSize() int { s, _ := p.spec(); return s.sigSize }

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	s, err := p.spec()
	if err != nil {
		return pqc.Security{}
	}
	var cat pqc.Category
	var bits int
	switch s.n {
	case 16:
		cat = pqc.Category1
		bits = 128
	case 24:
		cat = pqc.Category3
		bits = 192
	case 32:
		cat = pqc.Category5
		bits = 256
	default:
		return pqc.Security{}
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: bits,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionHash,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
	}
}
