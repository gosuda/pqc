import Std.Tactic.BVDecide

namespace Spec.HPKE

-- =============================================================================
-- 1. RFC 9180 / RFC 9180bis Cipher Suite Identifiers & Parameter Tables
-- =============================================================================

def hpkeMaxSeq : Nat := 2 ^ 64 - 1
def hpkeNonceLen : Nat := 12
def hpkeMaxUint16 : Nat := 65535
def hpkeMinPSKLen : Nat := 32
def hpkePrivateKEMMin : Nat := 0xFF00

def hpkeModeBase : Nat := 0
def hpkeModePSK : Nat := 1

def hpkeMaxAESGCMPlaintext : Nat := 68719476704
def hpkeMaxAESGCMAAD : Nat := 2305843009213693951
def hpkeMaxChaChaPlaintext : Nat := 274877906880

structure HPKEKDFParams where
  nh : Nat
  oneStage : Bool
  deriving Repr, BEq, DecidableEq

structure HPKEAEADParams where
  nk : Nat
  nn : Nat
  nt : Nat
  exportOnly : Bool
  deriving Repr, BEq, DecidableEq

def lookupKDFSpec (id : Nat) : Option HPKEKDFParams :=
  match id with
  | 0x0001 => some { nh := 32, oneStage := false } -- HKDF-SHA256
  | 0x0002 => some { nh := 48, oneStage := false } -- HKDF-SHA384
  | 0x0003 => some { nh := 64, oneStage := false } -- HKDF-SHA512
  | 0x0010 => some { nh := 32, oneStage := true }  -- SHAKE128
  | 0x0011 => some { nh := 64, oneStage := true }  -- SHAKE256
  | 0x0012 => some { nh := 32, oneStage := true }  -- TurboSHAKE128
  | 0x0013 => some { nh := 64, oneStage := true }  -- TurboSHAKE256
  | _ => none

def lookupAEADSpec (id : Nat) : Option HPKEAEADParams :=
  match id with
  | 0x0001 => some { nk := 16, nn := 12, nt := 16, exportOnly := false } -- AES-128-GCM
  | 0x0002 => some { nk := 32, nn := 12, nt := 16, exportOnly := false } -- AES-256-GCM
  | 0x0003 => some { nk := 32, nn := 12, nt := 16, exportOnly := false } -- ChaCha20Poly1305
  | 0xFFFF => some { nk := 0, nn := 0, nt := 0, exportOnly := true }     -- Export-only
  | _ => none

def isBuiltInKEMID (id : Nat) : Bool :=
  id == 0x0040 || id == 0x0041 || id == 0x0042 ||
    id == 0x0050 || id == 0x0051 || id == 0x647a

def isPrivateKEMID (id : Nat) : Bool :=
  decide (hpkePrivateKEMMin ≤ id) && decide (id ≤ 0xFFFF)

def i2osp2 (n : Nat) : List Nat :=
  [(n / 256) % 256, n % 256]

-- ASCII "KEM"
def kemPrefix : List Nat := [75, 69, 77]
-- ASCII "HPKE"
def stdSuitePrefix : List Nat := [72, 80, 75, 69]
-- ASCII "GPQC-HPKE-v1"
def privSuitePrefix : List Nat := [71, 80, 81, 67, 45, 72, 80, 75, 69, 45, 118, 49]

def encodeKEMSuiteIDSpec (kemID : Nat) : List Nat :=
  kemPrefix ++ i2osp2 kemID

def encodeSuiteIDSpec (kemID kdfID aeadID : Nat) : List Nat :=
  let prefixBytes := if kemID ≥ hpkePrivateKEMMin then privSuitePrefix else stdSuitePrefix
  prefixBytes ++ i2osp2 kemID ++ i2osp2 kdfID ++ i2osp2 aeadID

theorem i2osp2_injective (a b : Nat) (ha : a < 65536) (hb : b < 65536)
    (heq : i2osp2 a = i2osp2 b) : a = b := by
  unfold i2osp2 at heq
  injection heq with hhi htl
  injection htl with hlo _
  have hdiv : a / 256 < 256 := by omega
  have hdivb : b / 256 < 256 := by omega
  rw [Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt hdivb] at hhi
  omega

#print axioms Spec.HPKE.i2osp2_injective

theorem encodeKEMSuiteIDSpec_injective (k1 k2 : Nat) (h1 : k1 < 65536) (h2 : k2 < 65536)
    (heq : encodeKEMSuiteIDSpec k1 = encodeKEMSuiteIDSpec k2) : k1 = k2 := by
  unfold encodeKEMSuiteIDSpec kemPrefix at heq
  simp only [List.cons_append, List.nil_append] at heq
  injection heq with _ h1'
  injection h1' with _ h2'
  injection h2' with _ htail
  exact i2osp2_injective k1 k2 h1 h2 htail

#print axioms Spec.HPKE.encodeKEMSuiteIDSpec_injective

theorem encodeSuiteIDSpec_length (kemID kdfID aeadID : Nat) :
    (encodeSuiteIDSpec kemID kdfID aeadID).length =
      if kemID ≥ hpkePrivateKEMMin then 18 else 10 := by
  unfold encodeSuiteIDSpec privSuitePrefix stdSuitePrefix i2osp2
  by_cases h : kemID ≥ hpkePrivateKEMMin
  · simp [h]
  · simp [h]

#print axioms Spec.HPKE.encodeSuiteIDSpec_length

theorem encodeSuiteIDSpec_injective (k1 d1 a1 k2 d2 a2 : Nat)
    (hk1 : k1 < 65536) (hd1 : d1 < 65536) (ha1 : a1 < 65536)
    (hk2 : k2 < 65536) (hd2 : d2 < 65536) (ha2 : a2 < 65536)
    (heq : encodeSuiteIDSpec k1 d1 a1 = encodeSuiteIDSpec k2 d2 a2) :
    k1 = k2 ∧ d1 = d2 ∧ a1 = a2 := by
  have hlen := congrArg List.length heq
  rw [encodeSuiteIDSpec_length, encodeSuiteIDSpec_length] at hlen
  by_cases hp1 : k1 ≥ hpkePrivateKEMMin <;> by_cases hp2 : k2 ≥ hpkePrivateKEMMin
  · unfold encodeSuiteIDSpec privSuitePrefix i2osp2 at heq
    simp only [hp1, hp2, ↓reduceIte, List.cons_append, List.nil_append] at heq
    injection heq with _ t1; injection t1 with _ t2; injection t2 with _ t3
    injection t3 with _ t4; injection t4 with _ t5; injection t5 with _ t6
    injection t6 with _ t7; injection t7 with _ t8; injection t8 with _ t9
    injection t9 with _ t10; injection t10 with _ t11; injection t11 with _ t12
    injection t12 with hkHi t13; injection t13 with hkLo t14
    injection t14 with hdHi t15; injection t15 with hdLo t16
    injection t16 with haHi t17; injection t17 with haLo _
    refine ⟨i2osp2_injective k1 k2 hk1 hk2 (by unfold i2osp2; rw [hkHi, hkLo]),
            i2osp2_injective d1 d2 hd1 hd2 (by unfold i2osp2; rw [hdHi, hdLo]),
            i2osp2_injective a1 a2 ha1 ha2 (by unfold i2osp2; rw [haHi, haLo])⟩
  · simp [hp1, hp2] at hlen
  · simp [hp1, hp2] at hlen
  · unfold encodeSuiteIDSpec stdSuitePrefix i2osp2 at heq
    simp only [hp1, hp2, ↓reduceIte, List.cons_append, List.nil_append] at heq
    injection heq with _ t1; injection t1 with _ t2; injection t2 with _ t3
    injection t3 with _ t4
    injection t4 with hkHi t5; injection t5 with hkLo t6
    injection t6 with hdHi t7; injection t7 with hdLo t8
    injection t8 with haHi t9; injection t9 with haLo _
    refine ⟨i2osp2_injective k1 k2 hk1 hk2 (by unfold i2osp2; rw [hkHi, hkLo]),
            i2osp2_injective d1 d2 hd1 hd2 (by unfold i2osp2; rw [hdHi, hdLo]),
            i2osp2_injective a1 a2 ha1 ha2 (by unfold i2osp2; rw [haHi, haLo])⟩

#print axioms Spec.HPKE.encodeSuiteIDSpec_injective

-- =============================================================================
-- 2. RFC 9180 Section 5.2: Nonce XOR Construction & Sequence Counter Monotonicity
-- =============================================================================

-- Big-endian 96-bit nonce construction: base_nonce XOR (0^32 || I2OSP(seq, 8)).
def computeNonce96 (baseNonce : BitVec 96) (seq : BitVec 64) : BitVec 96 :=
  baseNonce ^^^ seq.zeroExtend 96

theorem computeNonce96_zero (baseNonce : BitVec 96) :
    computeNonce96 baseNonce (BitVec.ofNat 64 0) = baseNonce := by
  unfold computeNonce96
  bv_decide

#print axioms Spec.HPKE.computeNonce96_zero

theorem computeNonce96_preserves_top32 (baseNonce : BitVec 96) (seq : BitVec 64) :
    (computeNonce96 baseNonce seq >>> 64) = (baseNonce >>> 64) := by
  unfold computeNonce96
  bv_decide

#print axioms Spec.HPKE.computeNonce96_preserves_top32

-- Nonce uniqueness: distinct 64-bit sequence numbers ALWAYS yield distinct 96-bit nonces.
theorem computeNonce96_injective (baseNonce : BitVec 96) (s1 s2 : BitVec 64)
    (hne : s1 ≠ s2) :
    computeNonce96 baseNonce s1 ≠ computeNonce96 baseNonce s2 := by
  unfold computeNonce96
  bv_decide

#print axioms Spec.HPKE.computeNonce96_injective

theorem computeNonce96_cancel (baseNonce : BitVec 96) (seq : BitVec 64) :
    computeNonce96 (computeNonce96 baseNonce seq) seq = baseNonce := by
  unfold computeNonce96
  bv_decide

#print axioms Spec.HPKE.computeNonce96_cancel

structure HPKESeqModel where
  seq : Nat
  nonceLen : Nat
  exportOnly : Bool
  destroyed : Bool
  deriving Repr, BEq, DecidableEq

def hpkeCanStep (st : HPKESeqModel) : Bool :=
  !st.destroyed && !st.exportOnly && (st.nonceLen == hpkeNonceLen) && decide (st.seq < hpkeMaxSeq)

def hpkeStepSeq (st : HPKESeqModel) (aeadOK : Bool) : HPKESeqModel × Option Nat :=
  if !hpkeCanStep st then
    (st, none)
  else if !aeadOK then
    (st, none)
  else
    ({ st with seq := st.seq + 1 }, some st.seq)

theorem hpkeStepSeq_strictly_monotonic (st : HPKESeqModel) (aeadOK : Bool) (assigned : Nat)
    (h : (hpkeStepSeq st aeadOK).2 = some assigned) :
    assigned = st.seq ∧
      (hpkeStepSeq st aeadOK).1.seq = st.seq + 1 ∧
      st.seq < (hpkeStepSeq st aeadOK).1.seq ∧
      st.seq < hpkeMaxSeq ∧
      st.destroyed = false ∧
      st.exportOnly = false := by
  unfold hpkeStepSeq at h ⊢
  by_cases hcan : hpkeCanStep st = true
  · by_cases ha : aeadOK = true
    · simp only [hcan, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      unfold hpkeCanStep at hcan
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcan
      exact ⟨h.symm, trivial, by omega, hcan.2, hcan.1.1.1, hcan.1.1.2⟩
    · simp [hcan, ha] at h
  · simp [hcan] at h

#print axioms Spec.HPKE.hpkeStepSeq_strictly_monotonic

theorem hpkeStepSeq_rejects_overflow (st : HPKESeqModel) (aeadOK : Bool)
    (hMax : hpkeMaxSeq ≤ st.seq) :
    hpkeCanStep st = false ∧ (hpkeStepSeq st aeadOK).2 = none := by
  have hlt : ¬ (st.seq < hpkeMaxSeq) := by omega
  have hcan : hpkeCanStep st = false := by
    unfold hpkeCanStep
    simp [hlt]
  refine ⟨hcan, ?_⟩
  unfold hpkeStepSeq
  simp [hcan]

#print axioms Spec.HPKE.hpkeStepSeq_rejects_overflow

theorem hpkeStepSeq_failed_aead_preserves_state (st : HPKESeqModel) :
    hpkeStepSeq st false = (st, none) := by
  unfold hpkeStepSeq
  by_cases hcan : hpkeCanStep st = true
  · simp [hcan]
  · simp [hcan]

#print axioms Spec.HPKE.hpkeStepSeq_failed_aead_preserves_state

-- =============================================================================
-- 3. RFC 9180 / 9180bis Key Schedule Layout, Mode/PSK, and Export Length Specs
-- =============================================================================

structure HPKEKeyScheduleSpec where
  oneStage : Bool
  exportOnly : Bool
  keySize : Nat
  nonceSize : Nat
  hashSize : Nat
  secretsLen : Nat
  ksCtxLen : Nat
  deriveLen : Nat
  deriving Repr, BEq, DecidableEq

def validModeAndPSKSpec (mode pskKeyLen pskIDLen : Nat) : Bool × Bool :=
  if mode == hpkeModeBase then
    (true, (pskKeyLen == 0) && (pskIDLen == 0))
  else if mode == hpkeModePSK then
    (true, decide (hpkeMinPSKLen ≤ pskKeyLen) && decide (0 < pskIDLen))
  else
    (false, false)

def validExportLenSpec (kdfID length : Nat) : Bool :=
  match lookupKDFSpec kdfID with
  | none => false
  | some kdf =>
    if length > hpkeMaxUint16 then false
    else if !kdf.oneStage && length > 255 * kdf.nh then false
    else true

def computeKeyScheduleSpec (kdfID aeadID mode ssLen pskKeyLen pskIDLen infoLen : Nat) :
    Option HPKEKeyScheduleSpec :=
  match lookupKDFSpec kdfID, lookupAEADSpec aeadID with
  | some kdf, some aead =>
    let (mOK, aOK) := validModeAndPSKSpec mode pskKeyLen pskIDLen
    if !mOK || !aOK then none
    else if kdf.oneStage then
      if pskKeyLen > hpkeMaxUint16 || ssLen > hpkeMaxUint16 ||
         pskIDLen > hpkeMaxUint16 || infoLen > hpkeMaxUint16 then
        none
      else
        some { oneStage := true, exportOnly := aead.exportOnly,
               keySize := aead.nk, nonceSize := aead.nn, hashSize := kdf.nh,
               secretsLen := 4 + pskKeyLen + ssLen,
               ksCtxLen := 5 + pskIDLen + infoLen,
               deriveLen := aead.nk + aead.nn + kdf.nh }
    else
      some { oneStage := false, exportOnly := aead.exportOnly,
             keySize := aead.nk, nonceSize := aead.nn, hashSize := kdf.nh,
             secretsLen := pskKeyLen,
             ksCtxLen := 1 + 2 * kdf.nh,
             deriveLen := kdf.nh }
  | _, _ => none

theorem validExportLenSpec_hkdf_bound (kdfID length : Nat) (kdf : HPKEKDFParams)
    (hlookup : lookupKDFSpec kdfID = some kdf)
    (htwo : kdf.oneStage = false)
    (hok : validExportLenSpec kdfID length = true) :
    length ≤ 255 * kdf.nh ∧ length ≤ hpkeMaxUint16 := by
  unfold validExportLenSpec at hok
  rw [hlookup] at hok
  simp only [htwo, Bool.not_false, Bool.true_and] at hok
  by_cases h1 : length > hpkeMaxUint16
  · simp [h1] at hok
  · by_cases h2 : length > 255 * kdf.nh
    · simp [h1, h2] at hok
    · exact ⟨by omega, by omega⟩

#print axioms Spec.HPKE.validExportLenSpec_hkdf_bound

theorem validModeAndPSKSpec_base_empty_psk (pskKeyLen pskIDLen : Nat) :
    (validModeAndPSKSpec hpkeModeBase pskKeyLen pskIDLen).2 = true ↔
      pskKeyLen = 0 ∧ pskIDLen = 0 := by
  unfold validModeAndPSKSpec hpkeModeBase
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]

#print axioms Spec.HPKE.validModeAndPSKSpec_base_empty_psk

theorem validModeAndPSKSpec_psk_nonempty (pskKeyLen pskIDLen : Nat) :
    (validModeAndPSKSpec hpkeModePSK pskKeyLen pskIDLen).2 = true ↔
      hpkeMinPSKLen ≤ pskKeyLen ∧ 0 < pskIDLen := by
  unfold validModeAndPSKSpec hpkeModePSK hpkeModeBase
  simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq]

#print axioms Spec.HPKE.validModeAndPSKSpec_psk_nonempty

end Spec.HPKE
