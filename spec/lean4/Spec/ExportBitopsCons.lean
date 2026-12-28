import Std.Tactic.BVDecide

namespace Spec.ExportBitopsCons

-- =============================================================================
-- 1. conservative/internal/subtleext constant-time scalar leaves (10 leaves)
-- =============================================================================

def consSubtleIsZeroU8 (v : BitVec 8) : BitVec 8 :=
  let nonZero := (v ||| ((v ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 1 ^^^ nonZero

def consSubtleIsNonZeroU32 (v : BitVec 32) : BitVec 8 :=
  ((v ||| ((v ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31).truncate 8

def consSubtleIsNonZeroU64 (v : BitVec 64) : BitVec 8 :=
  ((v ||| ((v ^^^ BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) + BitVec.ofNat 64 1)) >>> 63).truncate 8

def consSubtleSelectMaskU8 (cond : BitVec 8) : BitVec 8 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 0 - nonZero

def consSubtleSelectMaskU16 (cond : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  BitVec.ofNat 16 0 - nonZero

def consSubtleSelectMaskU32 (cond : BitVec 32) : BitVec 32 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31
  BitVec.ofNat 32 0 - nonZero

def consSubtleSelectI16 (cond a b : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  let mask := BitVec.ofNat 16 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def consSubtleSelectI32 (cond a b : BitVec 32) : BitVec 32 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31
  let mask := BitVec.ofNat 32 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def consSubtleToI16 (u : BitVec 16) : BitVec 16 :=
  let half := (u &&& BitVec.ofNat 16 0x8000) >>> 1
  (u &&& BitVec.ofNat 16 0x7FFF) - half - half

def consSubtleToI8 (u : BitVec 8) : BitVec 8 :=
  let half := (u &&& BitVec.ofNat 8 0x80) >>> 1
  (u &&& BitVec.ofNat 8 0x7F) - half - half

theorem consSubtleIsZeroU8_spec (v : BitVec 8) :
    consSubtleIsZeroU8 v = (if v == BitVec.ofNat 8 0 then BitVec.ofNat 8 1 else BitVec.ofNat 8 0) ∧
    BitVec.ule (consSubtleIsZeroU8 v) (BitVec.ofNat 8 1) = true := by
  simp only [consSubtleIsZeroU8]
  bv_decide

#print axioms consSubtleIsZeroU8_spec

theorem consSubtleIsNonZeroU32_spec (v : BitVec 32) :
    consSubtleIsNonZeroU32 v = (if v == BitVec.ofNat 32 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (consSubtleIsNonZeroU32 v) (BitVec.ofNat 8 1) = true := by
  simp only [consSubtleIsNonZeroU32]
  bv_decide

#print axioms consSubtleIsNonZeroU32_spec

theorem consSubtleIsNonZeroU64_spec (v : BitVec 64) :
    consSubtleIsNonZeroU64 v = (if v == BitVec.ofNat 64 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (consSubtleIsNonZeroU64 v) (BitVec.ofNat 8 1) = true := by
  simp only [consSubtleIsNonZeroU64]
  bv_decide

#print axioms consSubtleIsNonZeroU64_spec

theorem consSubtleSelectMaskU8_spec (cond : BitVec 8) :
    consSubtleSelectMaskU8 cond =
      (if cond == BitVec.ofNat 8 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 0xFF) := by
  simp only [consSubtleSelectMaskU8]
  bv_decide

#print axioms consSubtleSelectMaskU8_spec

theorem consSubtleSelectMaskU16_spec (cond : BitVec 16) :
    consSubtleSelectMaskU16 cond =
      (if cond == BitVec.ofNat 16 0 then BitVec.ofNat 16 0 else BitVec.ofNat 16 0xFFFF) := by
  simp only [consSubtleSelectMaskU16]
  bv_decide

#print axioms consSubtleSelectMaskU16_spec

theorem consSubtleSelectMaskU32_spec (cond : BitVec 32) :
    consSubtleSelectMaskU32 cond =
      (if cond == BitVec.ofNat 32 0 then BitVec.ofNat 32 0 else BitVec.ofNat 32 0xFFFFFFFF) := by
  simp only [consSubtleSelectMaskU32]
  bv_decide

#print axioms consSubtleSelectMaskU32_spec

theorem consSubtleSelectI16_spec (cond a b : BitVec 16) :
    consSubtleSelectI16 cond a b = (if cond == BitVec.ofNat 16 0 then b else a) := by
  simp only [consSubtleSelectI16]
  bv_decide

#print axioms consSubtleSelectI16_spec

theorem consSubtleSelectI32_spec (cond a b : BitVec 32) :
    consSubtleSelectI32 cond a b = (if cond == BitVec.ofNat 32 0 then b else a) := by
  simp only [consSubtleSelectI32]
  bv_decide

#print axioms consSubtleSelectI32_spec

theorem consSubtleToI16_spec (u : BitVec 16) :
    let r := consSubtleToI16 u
    r = u ∧
    BitVec.sle (BitVec.ofInt 16 (-32768)) r = true ∧
    BitVec.sle r (BitVec.ofNat 16 32767) = true ∧
    r.signExtend 32 =
      (if BitVec.ult u (BitVec.ofNat 16 0x8000) then u.zeroExtend 32 else u.zeroExtend 32 - BitVec.ofNat 32 65536) := by
  simp only [consSubtleToI16]
  bv_decide

#print axioms consSubtleToI16_spec

theorem consSubtleToI8_spec (u : BitVec 8) :
    let r := consSubtleToI8 u
    r = u ∧
    BitVec.sle (BitVec.ofInt 8 (-128)) r = true ∧
    BitVec.sle r (BitVec.ofNat 8 127) = true ∧
    r.signExtend 16 =
      (if BitVec.ult u (BitVec.ofNat 8 0x80) then u.zeroExtend 16 else u.zeroExtend 16 - BitVec.ofNat 16 256) := by
  simp only [consSubtleToI8]
  bv_decide

#print axioms consSubtleToI8_spec

-- =============================================================================
-- 2. Boundary sample checks and Layer 0 -> Layer 1/2 exporters
-- =============================================================================

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def checkBitopsConsBoundarySamples : Bool :=
  let s0 := consSubtleIsZeroU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 1
  let s1 := consSubtleIsZeroU8 (BitVec.ofNat 8 0x80) == BitVec.ofNat 8 0
  let s2 := consSubtleIsNonZeroU32 (BitVec.ofNat 32 0) == BitVec.ofNat 8 0
  let s3 := consSubtleIsNonZeroU32 (BitVec.ofNat 32 0x80000000) == BitVec.ofNat 8 1
  let s4 := consSubtleIsNonZeroU64 (BitVec.ofNat 64 0) == BitVec.ofNat 8 0
  let s5 := consSubtleIsNonZeroU64 (BitVec.ofNat 64 0x8000000000000000) == BitVec.ofNat 8 1
  let s6 := consSubtleSelectMaskU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 0
  let s7 := consSubtleSelectMaskU8 (BitVec.ofNat 8 5) == BitVec.ofNat 8 0xFF
  let s8 := consSubtleSelectMaskU16 (BitVec.ofNat 16 0) == BitVec.ofNat 16 0
  let s9 := consSubtleSelectMaskU16 (BitVec.ofNat 16 3) == BitVec.ofNat 16 0xFFFF
  let s10 := consSubtleSelectMaskU32 (BitVec.ofNat 32 0) == BitVec.ofNat 32 0
  let s11 := consSubtleSelectMaskU32 (BitVec.ofNat 32 7) == BitVec.ofNat 32 0xFFFFFFFF
  let s12 := consSubtleSelectI16 (BitVec.ofNat 16 1) (BitVec.ofInt 16 (-1234)) (BitVec.ofInt 16 5678) == BitVec.ofInt 16 (-1234)
  let s13 := consSubtleSelectI32 (BitVec.ofNat 32 0) (BitVec.ofInt 32 (-99)) (BitVec.ofInt 32 77) == BitVec.ofInt 32 77
  let s14 := consSubtleToI16 (BitVec.ofNat 16 0x7FFF) == BitVec.ofInt 16 32767
  let s15 := consSubtleToI16 (BitVec.ofNat 16 0x8000) == BitVec.ofInt 16 (-32768)
  let s16 := consSubtleToI16 (BitVec.ofNat 16 0xFFFF) == BitVec.ofInt 16 (-1)
  let s17 := consSubtleToI8 (BitVec.ofNat 8 0x7F) == BitVec.ofInt 8 127
  let s18 := consSubtleToI8 (BitVec.ofNat 8 0x80) == BitVec.ofInt 8 (-128)
  let s19 := consSubtleToI8 (BitVec.ofNat 8 0xFF) == BitVec.ofInt 8 (-1)
  s0 && s1 && s2 && s3 && s4 && s5 && s6 && s7 && s8 && s9 &&
    s10 && s11 && s12 && s13 && s14 && s15 && s16 && s17 && s18 && s19

def consBitopsSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/ExportBitopsCons.lean (Layer 0 -> Layer 2 bridge)\n" ++
  "(define-fun spec_cons_subtle_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00) #x01 #x00))\n\n" ++
  "(define-fun spec_cons_subtle_is_nonzero_u32 ((v (_ BitVec 32))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00000000) #x00 #x01))\n\n" ++
  "(define-fun spec_cons_subtle_is_nonzero_u64 ((v (_ BitVec 64))) (_ BitVec 8)\n" ++
  "  (ite (= v #x0000000000000000) #x00 #x01))\n\n" ++
  "(define-fun spec_cons_subtle_select_mask_u8 ((cond (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= cond #x00) #x00 #xff))\n\n" ++
  "(define-fun spec_cons_subtle_select_mask_u16 ((cond (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) #x0000 #xffff))\n\n" ++
  "(define-fun spec_cons_subtle_select_mask_u32 ((cond (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (ite (= cond #x00000000) #x00000000 #xffffffff))\n\n" ++
  "(define-fun spec_cons_subtle_select_i16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) b a))\n\n" ++
  "(define-fun spec_cons_subtle_select_i32 ((cond (_ BitVec 32)) (a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (ite (= cond #x00000000) b a))\n\n" ++
  "(define-fun spec_cons_subtle_to_i16 ((u (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  u)\n\n" ++
  "(define-fun spec_cons_subtle_to_i8 ((u (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  u)\n"

def consSubtleextScalarGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/ExportBitopsCons.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv_cons_bitops.yml.\n" ++
  "package subtleext\n\n" ++
  "ensures res == 0 || res == 1\n" ++
  "ensures (v == 0) ==> (res == 1)\n" ++
  "ensures (v != 0) ==> (res == 0)\n" ++
  "decreases\n" ++
  "pure func IsZeroU8(v uint8) (res uint8)\n\n" ++
  "ensures res == 0 || res == 1\n" ++
  "ensures (v == 0) ==> (res == 0)\n" ++
  "ensures (v != 0) ==> (res == 1)\n" ++
  "decreases\n" ++
  "pure func IsNonZeroU32(v uint32) (res uint8)\n\n" ++
  "ensures res == 0 || res == 1\n" ++
  "ensures (v == 0) ==> (res == 0)\n" ++
  "ensures (v != 0) ==> (res == 1)\n" ++
  "decreases\n" ++
  "pure func IsNonZeroU64(v uint64) (res uint8)\n\n" ++
  "ensures (cond == 0) ==> (res == 0)\n" ++
  "ensures (cond != 0) ==> (res == 255)\n" ++
  "decreases\n" ++
  "pure func SelectMaskU8(cond uint8) (res uint8)\n\n" ++
  "ensures (cond == 0) ==> (res == 0)\n" ++
  "ensures (cond != 0) ==> (res == 65535)\n" ++
  "decreases\n" ++
  "pure func SelectMaskU16(cond uint16) (res uint16)\n\n" ++
  "ensures (cond == 0) ==> (res == 0)\n" ++
  "ensures (cond != 0) ==> (res == 4294967295)\n" ++
  "decreases\n" ++
  "pure func SelectMaskU32(cond uint32) (res uint32)\n\n" ++
  "ensures (cond == 0) ==> (res == b)\n" ++
  "ensures (cond != 0) ==> (res == a)\n" ++
  "decreases\n" ++
  "pure func SelectI16(cond uint16, a, b int16) (res int16)\n\n" ++
  "ensures (cond == 0) ==> (res == b)\n" ++
  "ensures (cond != 0) ==> (res == a)\n" ++
  "decreases\n" ++
  "pure func SelectI32(cond uint32, a, b int32) (res int32)\n\n" ++
  "ensures -32768 <= res && res <= 32767\n" ++
  "ensures (u < 32768) ==> (int(res) == int(u))\n" ++
  "ensures (u >= 32768) ==> (int(res) == int(u) - 65536)\n" ++
  "decreases\n" ++
  "pure func ToI16(u uint16) (res int16)\n\n" ++
  "ensures -128 <= res && res <= 127\n" ++
  "ensures (u < 128) ==> (int(res) == int(u))\n" ++
  "ensures (u >= 128) ==> (int(res) == int(u) - 256)\n" ++
  "decreases\n" ++
  "pure func ToI8(u uint8) (res int8)\n"

def checkBitopsConsExportConsistency : Bool :=
  let smtDefs : List String := [
    "spec_cons_subtle_is_zero_u8",
    "spec_cons_subtle_is_nonzero_u32",
    "spec_cons_subtle_is_nonzero_u64",
    "spec_cons_subtle_select_mask_u8",
    "spec_cons_subtle_select_mask_u16",
    "spec_cons_subtle_select_mask_u32",
    "spec_cons_subtle_select_i16",
    "spec_cons_subtle_select_i32",
    "spec_cons_subtle_to_i16",
    "spec_cons_subtle_to_i8"
  ]
  let subtleStubs : List String := [
    "IsZeroU8", "IsNonZeroU32", "IsNonZeroU64",
    "SelectMaskU8", "SelectMaskU16", "SelectMaskU32",
    "SelectI16", "SelectI32", "ToI16", "ToI8"
  ]
  smtDefs.all (containsSubstr consBitopsSMTLib) &&
  subtleStubs.all (containsSubstr consSubtleextScalarGobraStubs)

end Spec.ExportBitopsCons
