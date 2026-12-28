package hpke

// Layer 1 Gobra-subset pure core for RFC 9180bis and draft-ietf-hpke-pq:
// KEM/KDF/AEAD/mode validation, suite_id encoding, KeySchedule context/label
// length bounds, exporter bounds, overflow-free sequence counter state machine,
// and RFC 9180 XOR-nonce construction.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	hpkeCoreModeBase uint8 = 0x00
	hpkeCoreModePSK  uint8 = 0x01

	hpkeCoreKEMMLKEM512      uint16 = 0x0040
	hpkeCoreKEMMLKEM768      uint16 = 0x0041
	hpkeCoreKEMMLKEM1024     uint16 = 0x0042
	hpkeCoreKEMMLKEM768P256  uint16 = 0x0050
	hpkeCoreKEMMLKEM1024P384 uint16 = 0x0051
	hpkeCoreKEMXWing         uint16 = 0x647A
	hpkeCoreKEMPrivateMin    uint16 = 0xFF00

	hpkeCoreKDFHKDFSHA256    uint16 = 0x0001
	hpkeCoreKDFHKDFSHA384    uint16 = 0x0002
	hpkeCoreKDFHKDFSHA512    uint16 = 0x0003
	hpkeCoreKDFSHAKE128      uint16 = 0x0010
	hpkeCoreKDFSHAKE256      uint16 = 0x0011
	hpkeCoreKDFTurboSHAKE128 uint16 = 0x0012
	hpkeCoreKDFTurboSHAKE256 uint16 = 0x0013

	hpkeCoreAEADAES128GCM        uint16 = 0x0001
	hpkeCoreAEADAES256GCM        uint16 = 0x0002
	hpkeCoreAEADChaCha20Poly1305 uint16 = 0x0003
	hpkeCoreAEADExportOnly       uint16 = 0xFFFF

	hpkeCoreMinPSKLen      = 32
	hpkeCoreMaxUint16      = 65535
	hpkeCoreMaxNonceLen    = 12
	hpkeCoreStdSuiteIDLen  = 10
	hpkeCorePrivSuiteIDLen = 18
	hpkeCoreKEMSuiteIDLen  = 5

	hpkeCoreMaxAESGCMPlaintext uint64 = 68719476704
	hpkeCoreMaxAESGCMAAD       uint64 = 2305843009213693951
	hpkeCoreMaxChaChaPlaintext uint64 = 274877906880
	hpkeCoreMaxSeq             uint64 = 18446744073709551615

	hpkeCoreErrOK          uint8 = 0
	hpkeCoreErrDestroyed   uint8 = 1
	hpkeCoreErrUnsupported uint8 = 2
	hpkeCoreErrOverflow    uint8 = 3
	hpkeCoreErrOpenFailed  uint8 = 4
)

// hpkeKEMDescCheck holds scalar metadata for private KEM registration validation.
type hpkeKEMDescCheck struct {
	ID                 uint16
	NameLen            int
	PublicKeySize      int
	PrivateKeySize     int
	EncSize            int
	SharedSecretSize   int
	HasPrivateKeyBytes bool
	HasCallbacks       bool
}

// hpkeKeyScheduleCheck groups scalar KeySchedule parameter lengths for bounds validation.
type hpkeKeyScheduleCheck struct {
	KDFID     uint16
	AEADID    uint16
	Mode      uint8
	SSLen     int
	PSKKeyLen int
	PSKIDLen  int
	InfoLen   int
}

// hpkeKeyScheduleLayout holds verified KeySchedule buffer lengths for one-stage and two-stage KDFs.
type hpkeKeyScheduleLayout struct {
	OneStage   bool
	ExportOnly bool
	KeySize    int
	NonceSize  int
	HashSize   int
	SecretsLen int
	KSCtxLen   int
	DeriveLen  int
}

// hpkeSeqState captures the verified HPKE per-context sequence counter and lifecycle state.
type hpkeSeqState struct {
	Seq        uint64
	NonceLen   int
	ExportOnly bool
	Destroyed  bool
}

/*@
pure
decreases
@*/

func isBuiltInHPKEKEMIDCore(id uint16) bool {
	return id == hpkeCoreKEMMLKEM512 ||
		id == hpkeCoreKEMMLKEM768 ||
		id == hpkeCoreKEMMLKEM1024 ||
		id == hpkeCoreKEMMLKEM768P256 ||
		id == hpkeCoreKEMMLKEM1024P384 ||
		id == hpkeCoreKEMXWing
}

/*@
pure
decreases
@*/

func isPrivateHPKEKEMIDCore(id uint16) bool {
	return id >= hpkeCoreKEMPrivateMin
}

/*@
pure
decreases
@*/

func validHPKEKEMIDCore(id uint16) bool {
	return isBuiltInHPKEKEMIDCore(id) || isPrivateHPKEKEMIDCore(id)
}

/*@
pure
decreases
@*/

func validHPKEKEMSizesCore(desc hpkeKEMDescCheck) bool {
	return desc.NameLen > 0 &&
		desc.PublicKeySize > 0 &&
		desc.EncSize > 0 &&
		desc.SharedSecretSize > 0 &&
		desc.PrivateKeySize >= 0 &&
		(!desc.HasPrivateKeyBytes || desc.PrivateKeySize > 0)
}

/*@
pure
decreases
@*/

func validHPKEOneStageLensCore(inp hpkeKeyScheduleCheck) bool {
	return 0 <= inp.PSKKeyLen && inp.PSKKeyLen <= hpkeCoreMaxUint16 &&
		0 <= inp.SSLen && inp.SSLen <= hpkeCoreMaxUint16 &&
		0 <= inp.PSKIDLen && inp.PSKIDLen <= hpkeCoreMaxUint16 &&
		0 <= inp.InfoLen && inp.InfoLen <= hpkeCoreMaxUint16
}

/*@
requires true
ensures  ok ==> (nh == 32 || nh == 48 || nh == 64)
ensures  !ok ==> (nh == 0 && !oneStage)
ensures  (id == hpkeCoreKDFHKDFSHA256) ==> (ok && nh == 32 && !oneStage)
ensures  (id == hpkeCoreKDFHKDFSHA384) ==> (ok && nh == 48 && !oneStage)
ensures  (id == hpkeCoreKDFHKDFSHA512) ==> (ok && nh == 64 && !oneStage)
ensures  (id == hpkeCoreKDFSHAKE128 || id == hpkeCoreKDFTurboSHAKE128) ==> (ok && nh == 32 && oneStage)
ensures  (id == hpkeCoreKDFSHAKE256 || id == hpkeCoreKDFTurboSHAKE256) ==> (ok && nh == 64 && oneStage)
@*/

func lookupHPKEKDFCore(id uint16) (nh int, oneStage bool, ok bool) {
	if id == hpkeCoreKDFHKDFSHA256 {
		return 32, false, true
	}
	if id == hpkeCoreKDFHKDFSHA384 {
		return 48, false, true
	}
	if id == hpkeCoreKDFHKDFSHA512 {
		return 64, false, true
	}
	if id == hpkeCoreKDFSHAKE128 || id == hpkeCoreKDFTurboSHAKE128 {
		return 32, true, true
	}
	if id == hpkeCoreKDFSHAKE256 || id == hpkeCoreKDFTurboSHAKE256 {
		return 64, true, true
	}
	return 0, false, false
}

/*@
requires true
ensures  (ok && exportOnly) ==> (id == hpkeCoreAEADExportOnly && nk == 0 && nn == 0 && overhead == 0)
ensures  (ok && !exportOnly) ==> ((nk == 16 || nk == 32) && nn == hpkeCoreMaxNonceLen && overhead == 16)
ensures  !ok ==> (nk == 0 && nn == 0 && overhead == 0 && !exportOnly)
@*/

func lookupHPKEAEADCore(id uint16) (nk int, nn int, overhead int, exportOnly bool, ok bool) {
	if id == hpkeCoreAEADAES128GCM {
		return 16, hpkeCoreMaxNonceLen, 16, false, true
	}
	if id == hpkeCoreAEADAES256GCM || id == hpkeCoreAEADChaCha20Poly1305 {
		return 32, hpkeCoreMaxNonceLen, 16, false, true
	}
	if id == hpkeCoreAEADExportOnly {
		return 0, 0, 0, true, true
	}
	return 0, 0, 0, false, false
}

/*@
requires true
ensures  modeOK == (mode == hpkeCoreModeBase || mode == hpkeCoreModePSK)
ensures  mode == hpkeCoreModeBase ==> argsOK == (pskKeyLen == 0 && pskIDLen == 0)
ensures  mode == hpkeCoreModePSK ==> argsOK == (pskKeyLen >= hpkeCoreMinPSKLen && pskIDLen > 0)
ensures  !modeOK ==> !argsOK
@*/

func validateHPKEModeAndPSKCore(mode uint8, pskKeyLen int, pskIDLen int) (modeOK bool, argsOK bool) {
	if mode == hpkeCoreModeBase {
		return true, pskKeyLen == 0 && pskIDLen == 0
	}
	if mode != hpkeCoreModePSK {
		return false, false
	}
	return true, pskKeyLen >= hpkeCoreMinPSKLen && pskIDLen > 0
}

/*@
requires true
ensures  idOK == isPrivateHPKEKEMIDCore(desc.ID)
ensures  descOK == (idOK && validHPKEKEMSizesCore(desc) && desc.HasCallbacks)
@*/

func validateHPKEKEMDescCore(desc hpkeKEMDescCheck) (idOK bool, descOK bool) {
	if !isPrivateHPKEKEMIDCore(desc.ID) {
		return false, false
	}
	if !validHPKEKEMSizesCore(desc) || !desc.HasCallbacks {
		return true, false
	}
	return true, true
}

/*@
requires true
ensures  ok == (0 <= n && n <= hpkeCoreMaxUint16)
ensures  ok ==> int(val) == n
ensures  !ok ==> val == 0
@*/

func checkHPKEUint16LenCore(n int) (val uint16, ok bool) {
	if n < 0 || n > hpkeCoreMaxUint16 {
		return 0, false
	}
	return uint16(n), true
}

/*@
requires true
ensures  (ptLen < 0 || aadLen < 0) ==> (!inputOK && !withinLimits)
ensures  (ptLen >= 0 && aadLen >= 0) ==> inputOK
ensures  !supported ==> !withinLimits
ensures  withinLimits ==> (supported && inputOK)
@*/

func validateHPKEAEADLimitsCore(aeadID uint16, ptLen int, aadLen int) (supported bool, inputOK bool, withinLimits bool) {
	if ptLen < 0 || aadLen < 0 {
		return false, false, false
	}
	ptU := uint64(ptLen)
	aadU := uint64(aadLen)
	if aeadID == hpkeCoreAEADAES128GCM || aeadID == hpkeCoreAEADAES256GCM {
		if ptU > hpkeCoreMaxAESGCMPlaintext || aadU > hpkeCoreMaxAESGCMAAD {
			return true, true, false
		}
		return true, true, true
	}
	if aeadID == hpkeCoreAEADChaCha20Poly1305 {
		if ptU > hpkeCoreMaxChaChaPlaintext {
			return true, true, false
		}
		return true, true, true
	}
	return false, true, false
}

/*@
requires true
ensures  ok ==> (0 <= length && length <= hpkeCoreMaxUint16)
@*/

func validateHPKEExportLenCore(kdfID uint16, length int) (ok bool) {
	nh, oneStage, kdfOK := lookupHPKEKDFCore(kdfID)
	if !kdfOK || length < 0 || length > hpkeCoreMaxUint16 {
		return false
	}
	if !oneStage && length > 255*nh {
		return false
	}
	return true
}

/*@
requires true
ensures  ok ==> (lay.HashSize == 32 || lay.HashSize == 48 || lay.HashSize == 64)
ensures  (ok && lay.OneStage) ==> (validHPKEOneStageLensCore(inp) && lay.SecretsLen == 4 + inp.PSKKeyLen + inp.SSLen && lay.KSCtxLen == 5 + inp.PSKIDLen + inp.InfoLen && lay.DeriveLen == lay.KeySize + lay.NonceSize + lay.HashSize && lay.DeriveLen <= hpkeCoreMaxUint16)
ensures  (ok && !lay.OneStage) ==> (lay.KSCtxLen == 1 + 2*lay.HashSize && lay.DeriveLen == lay.HashSize && lay.KeySize <= 255*lay.HashSize && lay.NonceSize <= 255*lay.HashSize)
ensures  !ok ==> (lay.HashSize == 0 && lay.DeriveLen == 0)
@*/

func validateHPKEKeyScheduleLayoutCore(inp hpkeKeyScheduleCheck) (lay hpkeKeyScheduleLayout, ok bool) {
	nh, oneStage, kdfOK := lookupHPKEKDFCore(inp.KDFID)
	nk, nn, _, exportOnly, aeadOK := lookupHPKEAEADCore(inp.AEADID)
	modeOK, argsOK := validateHPKEModeAndPSKCore(inp.Mode, inp.PSKKeyLen, inp.PSKIDLen)
	if !kdfOK || !aeadOK || !modeOK || !argsOK || inp.SSLen < 0 || inp.InfoLen < 0 {
		return hpkeKeyScheduleLayout{}, false
	}
	if oneStage {
		if !validHPKEOneStageLensCore(inp) {
			return hpkeKeyScheduleLayout{}, false
		}
		return hpkeKeyScheduleLayout{
			OneStage: true, ExportOnly: exportOnly, KeySize: nk, NonceSize: nn, HashSize: nh,
			SecretsLen: 4 + inp.PSKKeyLen + inp.SSLen,
			KSCtxLen:   5 + inp.PSKIDLen + inp.InfoLen,
			DeriveLen:  nk + nn + nh,
		}, true
	}
	return hpkeKeyScheduleLayout{
		OneStage: false, ExportOnly: exportOnly, KeySize: nk, NonceSize: nn, HashSize: nh,
		SecretsLen: inp.PSKKeyLen, KSCtxLen: 1 + 2*nh, DeriveLen: nh,
	}, true
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  !isPrivateHPKEKEMIDCore(kemID) ==> (n == hpkeCoreStdSuiteIDLen && dst[0] == 0x48 && dst[1] == 0x50 && dst[2] == 0x4B && dst[3] == 0x45)
ensures  isPrivateHPKEKEMIDCore(kemID) ==> (n == hpkeCorePrivSuiteIDLen && dst[0] == 0x47 && dst[1] == 0x50 && dst[2] == 0x51 && dst[3] == 0x43)
@*/

func encodeHPKESuiteIDCore(dst *[hpkeCorePrivSuiteIDLen]byte, kemID uint16, kdfID uint16, aeadID uint16) (n int) {
	if isPrivateHPKEKEMIDCore(kemID) {
		// "GPQC-HPKE-v1"
		dst[0] = 0x47
		dst[1] = 0x50
		dst[2] = 0x51
		dst[3] = 0x43
		dst[4] = 0x2D
		dst[5] = 0x48
		dst[6] = 0x50
		dst[7] = 0x4B
		dst[8] = 0x45
		dst[9] = 0x2D
		dst[10] = 0x76
		dst[11] = 0x31
		dst[12] = byte((kemID >> 8) & 0xFF)
		dst[13] = byte(kemID & 0xFF)
		dst[14] = byte((kdfID >> 8) & 0xFF)
		dst[15] = byte(kdfID & 0xFF)
		dst[16] = byte((aeadID >> 8) & 0xFF)
		dst[17] = byte(aeadID & 0xFF)
		return hpkeCorePrivSuiteIDLen
	}
	// "HPKE"
	dst[0] = 0x48
	dst[1] = 0x50
	dst[2] = 0x4B
	dst[3] = 0x45
	dst[4] = byte((kemID >> 8) & 0xFF)
	dst[5] = byte(kemID & 0xFF)
	dst[6] = byte((kdfID >> 8) & 0xFF)
	dst[7] = byte(kdfID & 0xFF)
	dst[8] = byte((aeadID >> 8) & 0xFF)
	dst[9] = byte(aeadID & 0xFF)
	return hpkeCoreStdSuiteIDLen
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  dst[0] == 0x4B && dst[1] == 0x45 && dst[2] == 0x4D
@*/

func encodeHPKEKEMSuiteIDCore(dst *[hpkeCoreKEMSuiteIDLen]byte, kemID uint16) {
	// "KEM"
	dst[0] = 0x4B
	dst[1] = 0x45
	dst[2] = 0x4D
	dst[3] = byte((kemID >> 8) & 0xFF)
	dst[4] = byte(kemID & 0xFF)
}

/*@
requires true
ensures  ok ==> (st.Seq == 0 && !st.Destroyed)
ensures  (ok && st.ExportOnly) ==> st.NonceLen == 0
ensures  (ok && !st.ExportOnly) ==> st.NonceLen == hpkeCoreMaxNonceLen
ensures  !ok ==> (st.Destroyed && st.NonceLen == 0 && st.Seq == 0)
@*/

func initHPKESeqStateCore(aeadID uint16) (st hpkeSeqState, ok bool) {
	_, nn, _, exportOnly, valid := lookupHPKEAEADCore(aeadID)
	if !valid {
		return hpkeSeqState{Destroyed: true}, false
	}
	return hpkeSeqState{
		Seq:        0,
		NonceLen:   nn,
		ExportOnly: exportOnly,
		Destroyed:  false,
	}, true
}

/*@
requires 0 <= st.Seq
ensures  st.Destroyed ==> (!ok && errCode == hpkeCoreErrDestroyed)
ensures  (!st.Destroyed && (st.ExportOnly || st.NonceLen != hpkeCoreMaxNonceLen)) ==> (!ok && errCode == hpkeCoreErrUnsupported)
ensures  (!st.Destroyed && !st.ExportOnly && st.NonceLen == hpkeCoreMaxNonceLen && st.Seq >= hpkeCoreMaxSeq) ==> (!ok && errCode == hpkeCoreErrOverflow)
ensures  (!st.Destroyed && !st.ExportOnly && st.NonceLen == hpkeCoreMaxNonceLen && st.Seq < hpkeCoreMaxSeq) ==> (ok && errCode == hpkeCoreErrOK)
@*/

func canStepHPKESeqCore(st hpkeSeqState) (errCode uint8, ok bool) {
	if st.Destroyed {
		return hpkeCoreErrDestroyed, false
	}
	if st.ExportOnly || st.NonceLen != hpkeCoreMaxNonceLen {
		return hpkeCoreErrUnsupported, false
	}
	if st.Seq >= hpkeCoreMaxSeq {
		return hpkeCoreErrOverflow, false
	}
	return hpkeCoreErrOK, true
}

/*@
requires 0 <= st.Seq
ensures  (st.Destroyed || st.ExportOnly || st.NonceLen != hpkeCoreMaxNonceLen || st.Seq >= hpkeCoreMaxSeq) ==> (!ok && next == st && assignedSeq == 0 && errCode != hpkeCoreErrOK)
ensures  (!st.Destroyed && !st.ExportOnly && st.NonceLen == hpkeCoreMaxNonceLen && st.Seq < hpkeCoreMaxSeq && !aeadOK) ==> (!ok && next == st && assignedSeq == st.Seq && errCode == hpkeCoreErrOpenFailed)
ensures  (!st.Destroyed && !st.ExportOnly && st.NonceLen == hpkeCoreMaxNonceLen && st.Seq < hpkeCoreMaxSeq && aeadOK) ==> (ok && errCode == hpkeCoreErrOK && assignedSeq == st.Seq && next.Seq == st.Seq + 1 && next.NonceLen == st.NonceLen && !next.Destroyed && !next.ExportOnly)
@*/

func stepHPKESeqCore(st hpkeSeqState, aeadOK bool) (next hpkeSeqState, assignedSeq uint64, errCode uint8, ok bool) {
	code, allow := canStepHPKESeqCore(st)
	if !allow {
		return st, 0, code, false
	}
	if !aeadOK {
		return st, st.Seq, hpkeCoreErrOpenFailed, false
	}
	next = st
	next.Seq = st.Seq + 1
	return next, st.Seq, hpkeCoreErrOK, true
}

/*@
requires acc(dst) && acc(baseNonce, 1/8)
ensures  acc(dst) && acc(baseNonce, 1/8)
ensures  ok == (nonceLen == hpkeCoreMaxNonceLen)
ensures  ok ==> forall k int :: 0 <= k && k < 4 ==> dst[k] == baseNonce[k]
@*/

func computeHPKEXORNonceCore(dst *[hpkeCoreMaxNonceLen]byte, baseNonce *[hpkeCoreMaxNonceLen]byte, nonceLen int, seqNum uint64) (ok bool) {
	if nonceLen != hpkeCoreMaxNonceLen {
		return false
	}
	//@ invariant 0 <= i && i <= 4 && acc(dst) && acc(baseNonce, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == baseNonce[k]
	for i := 0; i < 4; {
		dst[i] = baseNonce[i]
		i++
	}
	var seqBytes [8]byte
	seqBytes[0] = byte((seqNum >> 56) & 0xFF)
	seqBytes[1] = byte((seqNum >> 48) & 0xFF)
	seqBytes[2] = byte((seqNum >> 40) & 0xFF)
	seqBytes[3] = byte((seqNum >> 32) & 0xFF)
	seqBytes[4] = byte((seqNum >> 24) & 0xFF)
	seqBytes[5] = byte((seqNum >> 16) & 0xFF)
	seqBytes[6] = byte((seqNum >> 8) & 0xFF)
	seqBytes[7] = byte(seqNum & 0xFF)
	//@ invariant 0 <= j && j <= 8 && acc(dst) && acc(baseNonce, 1/8)
	//@ invariant forall k int :: 0 <= k && k < 4 ==> dst[k] == baseNonce[k]
	for j := 0; j < 8; {
		dst[4+j] = baseNonce[4+j] ^ seqBytes[j]
		j++
	}
	return true
}
