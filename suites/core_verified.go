package suites

// Layer 1 Gobra-verified non-baseline serial cascaded box and CascadePQS
// suite metadata, wire v3 2-byte header/mode discipline, overhead bounds, and
// 2-/3-stage layout validation core.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	consStartHeaderSize       = 2
	consCascadeDatagramHdrSz  = 9
	consCascadeDatagramTypeSz = 1
	consWireVersion           = uint8(0x03)
	consX448PKSize            = 56
	consDecaf448PKSize        = 56
	consP521PKSize            = 133
	consAESGCMTagSize         = 16
	consAEGISTagSize          = 32
	consCTXTagSize            = 48

	consFamilyCascade uint8 = 2
	consFamilySealBox uint8 = 3
	consFamilyAuthBox uint8 = 4

	consModeSingle         uint8 = 0x0
	consModeStream         uint8 = 0x1
	consModeSinglePSK      uint8 = 0x2
	consModeStreamPSK      uint8 = 0x3
	consModeStreamDelegate uint8 = 0x2
	consModeXX             uint8 = 0x0
	consModeIK             uint8 = 0x1

	consMaxStagePK = 600000
	consMaxStageCT = 65536

	consSigPKSize    = 2649
	consSigSKSize    = 32
	consSigSize      = 4741
	consSLHSigPKSize = 64
	consSLHSigSKSize = 96
	consSLHSigSize   = 29792

	consSuiteIDCascadeNonNIST             uint16 = 0x23
	consSuiteIDCascadeConservative        uint16 = 0x24
	consSuiteIDCascadeConservativeNonNIST uint16 = 0x25
	consSuiteIDCascadeHybridAES           uint16 = 0x26
	consSuiteIDSealNonNIST                uint16 = 0x33
	consSuiteIDSealConservative           uint16 = 0x34
	consSuiteIDSealSNTRUP1277HQC5         uint16 = 0x35
	consSuiteIDAuthAlternative            uint16 = 0x43
	consSuiteIDAuthConservative           uint16 = 0x44
	consSuiteIDAuthSNTRUP1277HQC5         uint16 = 0x45
	consSuiteIDAuthHybridFIPS             uint16 = 0x46
)

type consStageDims struct {
	SeedSize int
	PKSize   int
	CTSize   int
	SSSize   int
}

type consSuiteMeta struct {
	SuiteID         uint16
	Family          uint8
	StageCount      int
	ClassicalPKSize int
	KEMPKSize       int
	EncOrSaltSize   int
	TagSize         int
	SigPKSize       int
	SigSKSize       int
	SigSize         int
	IsAuthBox       bool
}

type consStageLayout struct {
	PKTotal      int
	EncTotal     int
	Stage1PKOff  int
	Stage1PKEnd  int
	Stage2PKOff  int
	Stage2PKEnd  int
	Stage1EncOff int
	Stage1EncEnd int
	Stage2EncOff int
	Stage2EncEnd int
}

type consHeaderCheck struct {
	Version uint8
	Family  uint8
	Mode    uint8
	SuiteID uint16
}

/*@
pure
decreases
@*/

func isCascadePresetIDCore(id uint16) bool {
	return id == consSuiteIDCascadeHybridAES ||
		id == consSuiteIDCascadeNonNIST ||
		id == consSuiteIDCascadeConservative ||
		id == consSuiteIDCascadeConservativeNonNIST
}

/*@
pure
decreases
@*/

func isSealBoxNonNISTIDCore(id uint16) bool {
	return id == consSuiteIDSealNonNIST ||
		id == consSuiteIDSealConservative ||
		id == consSuiteIDSealSNTRUP1277HQC5
}

/*@
pure
decreases
@*/

func isConsSLHAuthIDCore(id uint16) bool {
	return id == consSuiteIDAuthConservative || id == consSuiteIDAuthSNTRUP1277HQC5
}

/*@
pure
decreases
@*/

func isAuthBoxPresetIDCore(id uint16) bool {
	return id == consSuiteIDAuthAlternative || isConsSLHAuthIDCore(id) || id == consSuiteIDAuthHybridFIPS
}

/*@
pure
decreases
@*/

func isConservativeSuiteIDCore(id uint16) bool {
	return isCascadePresetIDCore(id) || isSealBoxNonNISTIDCore(id) || isAuthBoxPresetIDCore(id)
}

/*@
pure
decreases
@*/

func validConsStageDimsCore(st consStageDims) bool {
	return st.SeedSize >= 32 &&
		0 < st.PKSize && st.PKSize <= consMaxStagePK &&
		0 < st.CTSize && st.CTSize <= consMaxStageCT &&
		24 <= st.SSSize && st.SSSize <= 64
}

/*@
pure
decreases
@*/

func validConsAuthMetaCore(m consSuiteMeta) bool {
	return m.Family == consFamilyAuthBox &&
		((isConsSLHAuthIDCore(m.SuiteID) &&
			m.SigPKSize == consSLHSigPKSize && m.SigSKSize == consSLHSigSKSize && m.SigSize == consSLHSigSize) ||
			(!isConsSLHAuthIDCore(m.SuiteID) &&
				m.SigPKSize == consSigPKSize && m.SigSKSize == consSigSKSize && m.SigSize == consSigSize))
}

/*@
pure
decreases
@*/

func validConsSealMetaCore(m consSuiteMeta) bool {
	return m.Family == consFamilySealBox &&
		m.SigPKSize == 0 && m.SigSKSize == 0 && m.SigSize == 0
}

/*@
pure
decreases
@*/

func validConsCascadeMetaCore(m consSuiteMeta) bool {
	return m.Family == consFamilyCascade &&
		m.EncOrSaltSize == 0 &&
		m.SigPKSize == 0 && m.SigSKSize == 0 && m.SigSize == 0
}

/*@
pure
decreases
@*/

func validConsSuiteFamilyCore(m consSuiteMeta) bool {
	return (m.IsAuthBox && validConsAuthMetaCore(m)) ||
		(!m.IsAuthBox && (validConsSealMetaCore(m) || validConsCascadeMetaCore(m)))
}

/*@
pure
decreases
@*/

func isConsCTXBoxIDCore(id uint16) bool {
	return id == consSuiteIDSealConservative || id == consSuiteIDAuthConservative || id == consSuiteIDAuthHybridFIPS
}

/*@
pure
decreases
@*/

func validConsBoxSizesCore(m consSuiteMeta) bool {
	return m.Family != consFamilyCascade &&
		((isConsCTXBoxIDCore(m.SuiteID) && m.TagSize == consCTXTagSize) ||
			(!isConsCTXBoxIDCore(m.SuiteID) && m.TagSize == consAEGISTagSize)) &&
		validConsBoxClassicalSizeCore(m) && m.EncOrSaltSize > m.ClassicalPKSize
}

/*@
pure
decreases
@*/

func validConsBoxClassicalSizeCore(m consSuiteMeta) bool {
	return (m.SuiteID == consSuiteIDAuthHybridFIPS && m.ClassicalPKSize == consP521PKSize) ||
		(m.SuiteID != consSuiteIDAuthHybridFIPS && m.ClassicalPKSize == consX448PKSize)
}

/*@
pure
decreases
@*/

func validConsCascadeSizesCore(m consSuiteMeta) bool {
	return m.Family == consFamilyCascade &&
		m.ClassicalPKSize == consDecaf448PKSize &&
		(((m.SuiteID == consSuiteIDCascadeHybridAES || m.SuiteID == consSuiteIDCascadeConservative) && m.TagSize == consAESGCMTagSize) ||
			((m.SuiteID == consSuiteIDCascadeNonNIST || m.SuiteID == consSuiteIDCascadeConservativeNonNIST) && m.TagSize == consAEGISTagSize)) &&
		m.EncOrSaltSize == 0
}

/*@
pure
decreases
@*/

func validConsSuiteSizesCore(m consSuiteMeta) bool {
	return (m.StageCount == 2 || m.StageCount == 3) &&
		m.KEMPKSize > m.ClassicalPKSize &&
		(validConsBoxSizesCore(m) || validConsCascadeSizesCore(m))
}

/*@
pure
decreases
@*/

func validConsFamilyIDCore(m consSuiteMeta) bool {
	return (m.Family == consFamilyCascade && isCascadePresetIDCore(m.SuiteID)) ||
		(m.Family == consFamilySealBox && isSealBoxNonNISTIDCore(m.SuiteID)) ||
		(m.Family == consFamilyAuthBox && isAuthBoxPresetIDCore(m.SuiteID))
}

/*@
pure
decreases
@*/

func validConsSuiteMetaCore(m consSuiteMeta) bool {
	return validConsFamilyIDCore(m) &&
		validConsSuiteFamilyCore(m) &&
		validConsSuiteSizesCore(m)
}

/*@
requires true
ensures  ok == isCascadePresetIDCore(id)
ensures  ok ==> (validConsSuiteMetaCore(m) && m.SuiteID == id && m.Family == consFamilyCascade && !m.IsAuthBox)
ensures  !ok ==> m.SuiteID == 0
@*/

func lookupCascadePresetCore(id uint16) (m consSuiteMeta, ok bool) {
	if id == consSuiteIDCascadeHybridAES {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyCascade, StageCount: 2,
			ClassicalPKSize: consDecaf448PKSize, KEMPKSize: 1624,
			TagSize: consAESGCMTagSize,
		}, true
	}
	if id == consSuiteIDCascadeNonNIST {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyCascade, StageCount: 2,
			ClassicalPKSize: consDecaf448PKSize, KEMPKSize: 2123,
			TagSize: consAEGISTagSize,
		}, true
	}
	if id == consSuiteIDCascadeConservative {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyCascade, StageCount: 3,
			ClassicalPKSize: consDecaf448PKSize, KEMPKSize: 8861,
			TagSize: consAESGCMTagSize,
		}, true
	}
	if id == consSuiteIDCascadeConservativeNonNIST {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyCascade, StageCount: 3,
			ClassicalPKSize: consDecaf448PKSize, KEMPKSize: 9360,
			TagSize: consAEGISTagSize,
		}, true
	}
	return consSuiteMeta{}, false
}

/*@
requires true
ensures  ok == isSealBoxNonNISTIDCore(id)
ensures  ok ==> (validConsSuiteMetaCore(m) && m.SuiteID == id && !m.IsAuthBox)
ensures  !ok ==> m.SuiteID == 0
@*/

func lookupSealBoxNonNISTCore(id uint16) (m consSuiteMeta, ok bool) {
	if id == consSuiteIDSealNonNIST {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilySealBox, StageCount: 2,
			ClassicalPKSize: consX448PKSize, KEMPKSize: 2123, EncOrSaltSize: 1935,
			TagSize: consAEGISTagSize,
		}, true
	}
	if id == consSuiteIDSealConservative {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilySealBox, StageCount: 3,
			ClassicalPKSize: consX448PKSize, KEMPKSize: 8861, EncOrSaltSize: 16141,
			TagSize: consCTXTagSize,
		}, true
	}
	if id == consSuiteIDSealSNTRUP1277HQC5 {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilySealBox, StageCount: 3,
			ClassicalPKSize: consX448PKSize, KEMPKSize: 9360, EncOrSaltSize: 16388,
			TagSize: consAEGISTagSize,
		}, true
	}
	return consSuiteMeta{}, false
}

/*@
requires true
ensures  ok == isAuthBoxPresetIDCore(id)
ensures  ok ==> (validConsSuiteMetaCore(m) && m.SuiteID == id && m.IsAuthBox)
ensures  !ok ==> m.SuiteID == 0
@*/

func lookupAuthBoxPresetCore(id uint16) (m consSuiteMeta, ok bool) {
	if id == consSuiteIDAuthAlternative {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyAuthBox, StageCount: 2,
			ClassicalPKSize: consX448PKSize, KEMPKSize: 2123, EncOrSaltSize: 1935,
			TagSize: consAEGISTagSize, SigPKSize: consSigPKSize, SigSKSize: consSigSKSize, SigSize: consSigSize,
			IsAuthBox: true,
		}, true
	}
	if id == consSuiteIDAuthHybridFIPS {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyAuthBox, StageCount: 2,
			ClassicalPKSize: consP521PKSize, KEMPKSize: 1701, EncOrSaltSize: 1749,
			TagSize: consCTXTagSize, SigPKSize: consSigPKSize, SigSKSize: consSigSKSize, SigSize: consSigSize,
			IsAuthBox: true,
		}, true
	}
	if id == consSuiteIDAuthConservative {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyAuthBox, StageCount: 3,
			ClassicalPKSize: consX448PKSize, KEMPKSize: 8861, EncOrSaltSize: 16141,
			TagSize: consCTXTagSize, SigPKSize: consSLHSigPKSize, SigSKSize: consSLHSigSKSize, SigSize: consSLHSigSize,
			IsAuthBox: true,
		}, true
	}
	if id == consSuiteIDAuthSNTRUP1277HQC5 {
		return consSuiteMeta{
			SuiteID: id, Family: consFamilyAuthBox, StageCount: 3,
			ClassicalPKSize: consX448PKSize, KEMPKSize: 9360, EncOrSaltSize: 16388,
			TagSize: consAEGISTagSize, SigPKSize: consSLHSigPKSize, SigSKSize: consSLHSigSKSize, SigSize: consSLHSigSize,
			IsAuthBox: true,
		}, true
	}
	return consSuiteMeta{}, false
}

/*@
requires true
ensures  ok == isConservativeSuiteIDCore(id)
ensures  ok ==> (validConsSuiteMetaCore(m) && m.SuiteID == id)
ensures  !ok ==> m.SuiteID == 0
@*/

func lookupConservativeSuiteCore(id uint16) (m consSuiteMeta, ok bool) {
	if isCascadePresetIDCore(id) {
		return lookupCascadePresetCore(id)
	}
	if isSealBoxNonNISTIDCore(id) {
		return lookupSealBoxNonNISTCore(id)
	}
	return lookupAuthBoxPresetCore(id)
}

/*@
requires true
ensures  ok == validConsSuiteMetaCore(m)
ensures  ok ==> (headerLen == consStartHeaderSize+m.EncOrSaltSize && consStartHeaderSize <= headerLen)
ensures  ok ==> (m.Family == consFamilyCascade ==> (headerLen == consStartHeaderSize && sealOverhead == consCascadeDatagramHdrSz+consCascadeDatagramTypeSz+m.TagSize))
ensures  ok ==> (m.Family == consFamilySealBox ==> (consStartHeaderSize < headerLen && sealOverhead == headerLen+m.TagSize))
ensures  ok ==> (m.Family == consFamilyAuthBox ==> (consStartHeaderSize < headerLen && sealOverhead == headerLen+m.TagSize+m.SigSize))
ensures  ok ==> (headerLen < sealOverhead && minCTLen == sealOverhead)
ensures  !ok ==> (headerLen == 0 && sealOverhead == 0 && minCTLen == 0)
@*/

func computeConsSuiteOverheadCore(m consSuiteMeta) (headerLen, sealOverhead, minCTLen int, ok bool) {
	if !validConsSuiteMetaCore(m) {
		return 0, 0, 0, false
	}
	headerLen = consStartHeaderSize + m.EncOrSaltSize
	if m.Family == consFamilyCascade {
		sealOverhead = consCascadeDatagramHdrSz + consCascadeDatagramTypeSz + m.TagSize
	} else if m.IsAuthBox {
		sealOverhead = headerLen + m.TagSize + m.SigSize
	} else {
		sealOverhead = headerLen + m.TagSize
	}
	return headerLen, sealOverhead, sealOverhead, true
}

/*@
requires true
ensures  ok ==> (validConsSuiteMetaCore(m) && m.StageCount == 2 && validConsStageDimsCore(st1))
ensures  ok ==> (lay.Stage1PKOff == m.ClassicalPKSize && lay.Stage1PKEnd == m.KEMPKSize && lay.PKTotal == m.KEMPKSize)
ensures  ok ==> (m.Family != consFamilyCascade ==> (lay.Stage1EncOff == m.ClassicalPKSize && lay.Stage1EncEnd == m.EncOrSaltSize && lay.EncTotal == m.EncOrSaltSize))
ensures  ok ==> (m.Family == consFamilyCascade ==> (lay.Stage1EncOff == 0 && lay.Stage1EncEnd == 0 && lay.EncTotal == 0))
ensures  !ok ==> (lay.PKTotal == 0 && lay.EncTotal == 0)
@*/

func validateCons2StageLayoutCore(m consSuiteMeta, st1 consStageDims) (lay consStageLayout, ok bool) {
	if !validConsSuiteMetaCore(m) || m.StageCount != 2 || !validConsStageDimsCore(st1) {
		return consStageLayout{}, false
	}
	pkEnd1 := m.ClassicalPKSize + st1.PKSize
	if pkEnd1 != m.KEMPKSize {
		return consStageLayout{}, false
	}
	if m.Family == consFamilyCascade {
		return consStageLayout{
			PKTotal:     pkEnd1,
			Stage1PKOff: m.ClassicalPKSize,
			Stage1PKEnd: pkEnd1,
		}, true
	}
	encEnd1 := m.ClassicalPKSize + st1.CTSize + m.TagSize
	if encEnd1 != m.EncOrSaltSize {
		return consStageLayout{}, false
	}
	return consStageLayout{
		PKTotal:      pkEnd1,
		EncTotal:     encEnd1,
		Stage1PKOff:  m.ClassicalPKSize,
		Stage1PKEnd:  pkEnd1,
		Stage1EncOff: m.ClassicalPKSize,
		Stage1EncEnd: encEnd1,
	}, true
}

/*@
requires true
ensures  ok ==> (validConsSuiteMetaCore(m) && m.StageCount == 3 && validConsStageDimsCore(st1) && validConsStageDimsCore(st2))
ensures  ok ==> (lay.Stage1PKOff == m.ClassicalPKSize && lay.Stage1PKEnd == lay.Stage2PKOff && lay.Stage2PKEnd == m.KEMPKSize && lay.PKTotal == m.KEMPKSize)
ensures  ok ==> (m.Family != consFamilyCascade ==> (lay.Stage1EncOff == m.ClassicalPKSize && lay.Stage1EncEnd == lay.Stage2EncOff && lay.Stage2EncEnd == m.EncOrSaltSize && lay.EncTotal == m.EncOrSaltSize))
ensures  ok ==> (m.Family == consFamilyCascade ==> (lay.Stage1EncOff == 0 && lay.Stage1EncEnd == 0 && lay.Stage2EncOff == 0 && lay.Stage2EncEnd == 0 && lay.EncTotal == 0))
ensures  !ok ==> (lay.PKTotal == 0 && lay.EncTotal == 0)
@*/

func validateCons3StageLayoutCore(m consSuiteMeta, st1, st2 consStageDims) (lay consStageLayout, ok bool) {
	if !validConsSuiteMetaCore(m) || m.StageCount != 3 || !validConsStageDimsCore(st1) || !validConsStageDimsCore(st2) {
		return consStageLayout{}, false
	}
	pkEnd1 := m.ClassicalPKSize + st1.PKSize
	pkEnd2 := pkEnd1 + st2.PKSize
	if pkEnd2 != m.KEMPKSize {
		return consStageLayout{}, false
	}
	if m.Family == consFamilyCascade {
		return consStageLayout{
			PKTotal:     pkEnd2,
			Stage1PKOff: m.ClassicalPKSize,
			Stage1PKEnd: pkEnd1,
			Stage2PKOff: pkEnd1,
			Stage2PKEnd: pkEnd2,
		}, true
	}
	encEnd1 := m.ClassicalPKSize + st1.CTSize + m.TagSize
	encEnd2 := encEnd1 + st2.CTSize + m.TagSize
	if encEnd2 != m.EncOrSaltSize {
		return consStageLayout{}, false
	}
	return consStageLayout{
		PKTotal:      pkEnd2,
		EncTotal:     encEnd2,
		Stage1PKOff:  m.ClassicalPKSize,
		Stage1PKEnd:  pkEnd1,
		Stage2PKOff:  pkEnd1,
		Stage2PKEnd:  pkEnd2,
		Stage1EncOff: m.ClassicalPKSize,
		Stage1EncEnd: encEnd1,
		Stage2EncOff: encEnd1,
		Stage2EncEnd: encEnd2,
	}, true
}

/*@
requires forall k int :: 0 <= k && k < len(stages) ==> acc(&stages[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(stages) ==> acc(&stages[k], 1/8)
ensures  ok ==> (validConsSuiteMetaCore(m) && len(stages) == m.StageCount-1 && pkTotal == m.KEMPKSize && encTotal == m.EncOrSaltSize)
ensures  !ok ==> (pkTotal == 0 && encTotal == 0)
@*/

func validateConsStagesSliceCore(m consSuiteMeta, stages []consStageDims) (pkTotal, encTotal int, ok bool) {
	if !validConsSuiteMetaCore(m) || len(stages) != m.StageCount-1 {
		return 0, 0, false
	}
	pkSum := m.ClassicalPKSize
	encSum := m.ClassicalPKSize
	n := len(stages)
	//@ invariant 0 <= i && i <= n && n == m.StageCount-1
	//@ invariant m.ClassicalPKSize <= pkSum && pkSum <= m.ClassicalPKSize+i*consMaxStagePK
	//@ invariant m.ClassicalPKSize <= encSum && encSum <= m.ClassicalPKSize+i*(consMaxStageCT+m.TagSize)
	//@ invariant forall k int :: 0 <= k && k < len(stages) ==> acc(&stages[k], 1/8)
	for i := 0; i < n; {
		st := stages[i]
		if !validConsStageDimsCore(st) {
			return 0, 0, false
		}
		pkSum += st.PKSize
		encSum += st.CTSize + m.TagSize
		i++
	}
	if m.Family == consFamilyCascade {
		encSum = 0
	}
	if pkSum != m.KEMPKSize || encSum != m.EncOrSaltSize {
		return 0, 0, false
	}
	return pkSum, encSum, true
}

/*@
pure
decreases
@*/

func validConsHeaderModeCore(m consSuiteMeta, mode uint8) bool {
	return uint8(0) <= mode &&
		((m.Family == consFamilyCascade && mode <= consModeIK) ||
			(m.Family == consFamilySealBox && mode <= consModeStreamPSK) ||
			(m.Family == consFamilyAuthBox && mode <= consModeStreamDelegate))
}

/*@
requires 0 <= hdr.Mode
ensures  ok ==> (validConsSuiteMetaCore(m) && hdr.Version == consWireVersion && hdr.SuiteID == m.SuiteID && hdr.Family == m.Family)
ensures  ok ==> (m.Family == consFamilyCascade ==> hdr.Mode <= consModeIK)
ensures  ok ==> (m.Family == consFamilySealBox ==> hdr.Mode <= consModeStreamPSK)
ensures  ok ==> (m.Family == consFamilyAuthBox ==> hdr.Mode <= consModeStreamDelegate)
@*/

func validateConsHeaderCore(m consSuiteMeta, hdr consHeaderCheck) (ok bool) {
	if !validConsSuiteMetaCore(m) || hdr.Version != consWireVersion || hdr.SuiteID != m.SuiteID || hdr.Family != m.Family {
		return false
	}
	return validConsHeaderModeCore(m, hdr.Mode)
}
