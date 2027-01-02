package xmss

import "gosuda.org/pqc"

// Parameters selects an RFC 8391 XMSS or XMSS^MT parameter set. Use [GenerateKey]
// for default randomness, [Parameters.GenerateKeyWithRNG] for a custom provider,
// or [Parameters.ImportPublicKey] to load a verification key.
type Parameters struct {
	oid      uint32
	isMT     bool
	name     string
	n        int
	w        int
	otsLen   int
	fullH    int
	layers   int
	treeH    int
	idxBytes int
	useSHAKE bool
	shake256 bool
}

// XMSSSHA2_10_256 returns RFC 8391 / SP 800-208 XMSS-SHA2_10_256 (1,024 signatures).
func XMSSSHA2_10_256() Parameters {
	return Parameters{
		oid: 0x00000001, name: "XMSS-SHA2_10_256",
		n: 32, w: 16, otsLen: 67, fullH: 10, layers: 1, treeH: 10, idxBytes: 4,
	}
}

// XMSSSHAKE_10_256 returns RFC 8391 XMSS-SHAKE_10_256 (SHAKE128, 1,024 signatures).
func XMSSSHAKE_10_256() Parameters {
	return Parameters{
		oid: 0x00000007, name: "XMSS-SHAKE_10_256",
		n: 32, w: 16, otsLen: 67, fullH: 10, layers: 1, treeH: 10, idxBytes: 4, useSHAKE: true,
	}
}

// XMSSSHAKE256_10_256 returns SP 800-208 XMSS-SHAKE256_10_256 (1,024 signatures).
func XMSSSHAKE256_10_256() Parameters {
	return Parameters{
		oid: 0x00000010, name: "XMSS-SHAKE256_10_256",
		n: 32, w: 16, otsLen: 67, fullH: 10, layers: 1, treeH: 10, idxBytes: 4, useSHAKE: true, shake256: true,
	}
}

// XMSSMTSHA2_20_4_256 returns RFC 8391 XMSSMT-SHA2_20/4_256 (4 layers of height 5, 2^20 signatures).
func XMSSMTSHA2_20_4_256() Parameters {
	return Parameters{
		oid: 0x00000002, isMT: true, name: "XMSSMT-SHA2_20/4_256",
		n: 32, w: 16, otsLen: 67, fullH: 20, layers: 4, treeH: 5, idxBytes: 3,
	}
}

// XMSSMTSHAKE256_20_4_256 returns SP 800-208 XMSSMT-SHAKE256_20/4_256 (4 layers of height 5, 2^20 signatures).
func XMSSMTSHAKE256_20_4_256() Parameters {
	return Parameters{
		oid: 0x0000002A, isMT: true, name: "XMSSMT-SHAKE256_20/4_256",
		n: 32, w: 16, otsLen: 67, fullH: 20, layers: 4, treeH: 5, idxBytes: 3, useSHAKE: true, shake256: true,
	}
}

func (p Parameters) dims() xmssParamDims {
	return xmssParamDims{
		oid:      p.oid,
		isMT:     p.isMT,
		n:        int32(p.n),        //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
		w:        int32(p.w),        //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
		otsLen:   int32(p.otsLen),   //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
		fullH:    int32(p.fullH),    //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
		layers:   int32(p.layers),   //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
		treeH:    int32(p.treeH),    //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
		idxBytes: int32(p.idxBytes), //nolint:gosec // parameter dimensions validated by validXMSSDimsCore
	}
}

func (p Parameters) valid() bool {
	return validXMSSDimsCore(p.dims())
}

func (p Parameters) paramID() uint32 {
	mtBit := uint32(0)
	if p.isMT {
		mtBit = 1 << 31
	}
	return mtBit | p.oid
}

func lookupParamsByID(id uint32) (Parameters, bool) {
	all := []Parameters{
		XMSSSHA2_10_256(),
		XMSSSHAKE_10_256(),
		XMSSSHAKE256_10_256(),
		XMSSMTSHA2_20_4_256(),
		XMSSMTSHAKE256_20_4_256(),
	}
	for _, p := range all {
		if p.paramID() == id {
			return p, true
		}
	}
	return Parameters{}, false
}

// String returns the canonical RFC 8391 / SP 800-208 parameter set name, or "xmss-invalid" for zero values.
func (p Parameters) String() string {
	if !p.valid() {
		return "xmss-invalid"
	}
	return p.name
}

// MaxSignatures returns 2^fullH, or 0 for zero values.
func (p Parameters) MaxSignatures() uint64 {
	if !p.valid() {
		return 0
	}
	return uint64(1) << uint8(p.fullH&63)
}

// PublicKeySize returns the RFC 8391 encoded public key size (68 bytes), or 0 for zero values.
func (p Parameters) PublicKeySize() int {
	pkSize, _, _, _, _, ok := xmssSizesCore(p.dims())
	if !ok {
		return 0
	}
	return pkSize
}

// SignatureSize returns the RFC 8391 encoded signature size in bytes, or 0 for zero values.
func (p Parameters) SignatureSize() int {
	_, _, _, _, sigSize, ok := xmssSizesCore(p.dims())
	if !ok {
		return 0
	}
	return sigSize
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	if !p.valid() {
		return pqc.Security{}
	}
	cat := pqc.Category5
	bits := 256
	if p.useSHAKE && !p.shake256 {
		cat = pqc.Category1
		bits = 128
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
		Attrs:         pqc.AttrEUFCMA | pqc.AttrStateful,
	}
}
