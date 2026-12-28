import Std.Tactic.BVDecide

set_option autoImplicit false

namespace Spec.ExportBitopsExp

-- =============================================================================
-- 1. exp/internal/subtleext constant-time scalar leaves (12 leaves)
-- =============================================================================

def expSubtleIsZeroU8 (v : BitVec 8) : BitVec 8 :=
  let nonZero := (v ||| ((v ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 1 ^^^ nonZero

def expSubtleIsNonZeroU8 (v : BitVec 8) : BitVec 8 :=
  (v ||| ((v ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7

def expSubtleIsNonZeroU32 (v : BitVec 32) : BitVec 8 :=
  ((v ||| ((v ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31).truncate 8

def expSubtleSelectMaskU8 (cond : BitVec 8) : BitVec 8 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 0 - nonZero

def expSubtleSelectMaskU16 (cond : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  BitVec.ofNat 16 0 - nonZero

def expSubtleSelectMaskU32 (cond : BitVec 32) : BitVec 32 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31
  BitVec.ofNat 32 0 - nonZero

def expSubtleSelectU8 (cond a b : BitVec 8) : BitVec 8 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  let mask := BitVec.ofNat 8 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def expSubtleSelectU16 (cond a b : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  let mask := BitVec.ofNat 16 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def expSubtleSelectI16 (cond a b : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  let mask := BitVec.ofNat 16 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def expSubtleSelectI32 (cond a b : BitVec 32) : BitVec 32 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31
  let mask := BitVec.ofNat 32 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def expSubtleEqMaskU8 (a b : BitVec 8) : BitVec 8 :=
  let d := a ^^^ b
  let nonZero := (d ||| ((d ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 0 - (BitVec.ofNat 8 1 ^^^ nonZero)

def expSubtleEqMaskU16 (a b : BitVec 16) : BitVec 16 :=
  let d := a ^^^ b
  let nonZero := (d ||| ((d ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  BitVec.ofNat 16 0 - (BitVec.ofNat 16 1 ^^^ nonZero)

theorem expSubtleIsZeroU8_spec (v : BitVec 8) :
    expSubtleIsZeroU8 v = (if v == BitVec.ofNat 8 0 then BitVec.ofNat 8 1 else BitVec.ofNat 8 0) ∧
    BitVec.ule (expSubtleIsZeroU8 v) (BitVec.ofNat 8 1) = true := by
  simp only [expSubtleIsZeroU8]
  bv_decide

#print axioms expSubtleIsZeroU8_spec

theorem expSubtleIsNonZeroU8_spec (v : BitVec 8) :
    expSubtleIsNonZeroU8 v = (if v == BitVec.ofNat 8 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (expSubtleIsNonZeroU8 v) (BitVec.ofNat 8 1) = true := by
  simp only [expSubtleIsNonZeroU8]
  bv_decide

#print axioms expSubtleIsNonZeroU8_spec

theorem expSubtleIsNonZeroU32_spec (v : BitVec 32) :
    expSubtleIsNonZeroU32 v = (if v == BitVec.ofNat 32 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (expSubtleIsNonZeroU32 v) (BitVec.ofNat 8 1) = true := by
  simp only [expSubtleIsNonZeroU32]
  bv_decide

#print axioms expSubtleIsNonZeroU32_spec

theorem expSubtleSelectMaskU8_spec (cond : BitVec 8) :
    expSubtleSelectMaskU8 cond =
      (if cond == BitVec.ofNat 8 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 0xFF) := by
  simp only [expSubtleSelectMaskU8]
  bv_decide

#print axioms expSubtleSelectMaskU8_spec

theorem expSubtleSelectMaskU16_spec (cond : BitVec 16) :
    expSubtleSelectMaskU16 cond =
      (if cond == BitVec.ofNat 16 0 then BitVec.ofNat 16 0 else BitVec.ofNat 16 0xFFFF) := by
  simp only [expSubtleSelectMaskU16]
  bv_decide

#print axioms expSubtleSelectMaskU16_spec

theorem expSubtleSelectMaskU32_spec (cond : BitVec 32) :
    expSubtleSelectMaskU32 cond =
      (if cond == BitVec.ofNat 32 0 then BitVec.ofNat 32 0 else BitVec.ofNat 32 0xFFFFFFFF) := by
  simp only [expSubtleSelectMaskU32]
  bv_decide

#print axioms expSubtleSelectMaskU32_spec

theorem expSubtleSelectU8_spec (cond a b : BitVec 8) :
    expSubtleSelectU8 cond a b = (if cond == BitVec.ofNat 8 0 then b else a) := by
  simp only [expSubtleSelectU8]
  bv_decide

#print axioms expSubtleSelectU8_spec

theorem expSubtleSelectU16_spec (cond a b : BitVec 16) :
    expSubtleSelectU16 cond a b = (if cond == BitVec.ofNat 16 0 then b else a) := by
  simp only [expSubtleSelectU16]
  bv_decide

#print axioms expSubtleSelectU16_spec

theorem expSubtleSelectI16_spec (cond a b : BitVec 16) :
    expSubtleSelectI16 cond a b = (if cond == BitVec.ofNat 16 0 then b else a) := by
  simp only [expSubtleSelectI16]
  bv_decide

#print axioms expSubtleSelectI16_spec

theorem expSubtleSelectI32_spec (cond a b : BitVec 32) :
    expSubtleSelectI32 cond a b = (if cond == BitVec.ofNat 32 0 then b else a) := by
  simp only [expSubtleSelectI32]
  bv_decide

#print axioms expSubtleSelectI32_spec

theorem expSubtleEqMaskU8_spec (a b : BitVec 8) :
    expSubtleEqMaskU8 a b =
      (if a == b then BitVec.ofNat 8 0xFF else BitVec.ofNat 8 0) := by
  simp only [expSubtleEqMaskU8]
  bv_decide

#print axioms expSubtleEqMaskU8_spec

theorem expSubtleEqMaskU16_spec (a b : BitVec 16) :
    expSubtleEqMaskU16 a b =
      (if a == b then BitVec.ofNat 16 0xFFFF else BitVec.ofNat 16 0) := by
  simp only [expSubtleEqMaskU16]
  bv_decide

#print axioms expSubtleEqMaskU16_spec

-- =============================================================================
-- 2. Boundary sample checks and Layer 0 -> Layer 1/2 exporters
-- =============================================================================

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def checkBitopsExpBoundarySamples : Bool :=
  let s0 := expSubtleIsZeroU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 1
  let s1 := expSubtleIsZeroU8 (BitVec.ofNat 8 0x80) == BitVec.ofNat 8 0
  let s2 := expSubtleIsNonZeroU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 0
  let s3 := expSubtleIsNonZeroU8 (BitVec.ofNat 8 0x80) == BitVec.ofNat 8 1
  let s4 := expSubtleIsNonZeroU32 (BitVec.ofNat 32 0) == BitVec.ofNat 8 0
  let s5 := expSubtleIsNonZeroU32 (BitVec.ofNat 32 0x80000000) == BitVec.ofNat 8 1
  let s6 := expSubtleSelectMaskU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 0
  let s7 := expSubtleSelectMaskU8 (BitVec.ofNat 8 5) == BitVec.ofNat 8 0xFF
  let s8 := expSubtleSelectMaskU16 (BitVec.ofNat 16 0) == BitVec.ofNat 16 0
  let s9 := expSubtleSelectMaskU16 (BitVec.ofNat 16 3) == BitVec.ofNat 16 0xFFFF
  let s10 := expSubtleSelectMaskU32 (BitVec.ofNat 32 0) == BitVec.ofNat 32 0
  let s11 := expSubtleSelectMaskU32 (BitVec.ofNat 32 7) == BitVec.ofNat 32 0xFFFFFFFF
  let s12 := expSubtleSelectU8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 0xA5) (BitVec.ofNat 8 0x5A) == BitVec.ofNat 8 0xA5
  let s13 := expSubtleSelectU8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 0xA5) (BitVec.ofNat 8 0x5A) == BitVec.ofNat 8 0x5A
  let s14 := expSubtleSelectU16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 0x1234) (BitVec.ofNat 16 0xABCD) == BitVec.ofNat 16 0x1234
  let s15 := expSubtleSelectU16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 0x1234) (BitVec.ofNat 16 0xABCD) == BitVec.ofNat 16 0xABCD
  let s16 := expSubtleSelectI16 (BitVec.ofNat 16 1) (BitVec.ofInt 16 (-1234)) (BitVec.ofInt 16 5678) == BitVec.ofInt 16 (-1234)
  let s17 := expSubtleSelectI32 (BitVec.ofNat 32 0) (BitVec.ofInt 32 (-99)) (BitVec.ofInt 32 77) == BitVec.ofInt 32 77
  let s18 := expSubtleEqMaskU8 (BitVec.ofNat 8 0x42) (BitVec.ofNat 8 0x42) == BitVec.ofNat 8 0xFF
  let s19 := expSubtleEqMaskU8 (BitVec.ofNat 8 0x42) (BitVec.ofNat 8 0x43) == BitVec.ofNat 8 0
  let s20 := expSubtleEqMaskU16 (BitVec.ofNat 16 0xBEEF) (BitVec.ofNat 16 0xBEEF) == BitVec.ofNat 16 0xFFFF
  let s21 := expSubtleEqMaskU16 (BitVec.ofNat 16 0xBEEF) (BitVec.ofNat 16 0xCAFE) == BitVec.ofNat 16 0
  s0 && s1 && s2 && s3 && s4 && s5 && s6 && s7 && s8 && s9 && s10 &&
    s11 && s12 && s13 && s14 && s15 && s16 && s17 && s18 && s19 && s20 && s21

def expBitopsSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/ExportBitopsExp.lean (Layer 0 -> Layer 2 bridge)\n" ++
  "(define-fun spec_exp_subtle_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00) #x01 #x00))\n\n" ++
  "(define-fun spec_exp_subtle_is_nonzero_u8 ((v (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00) #x00 #x01))\n\n" ++
  "(define-fun spec_exp_subtle_is_nonzero_u32 ((v (_ BitVec 32))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00000000) #x00 #x01))\n\n" ++
  "(define-fun spec_exp_subtle_select_mask_u8 ((cond (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= cond #x00) #x00 #xff))\n\n" ++
  "(define-fun spec_exp_subtle_select_mask_u16 ((cond (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) #x0000 #xffff))\n\n" ++
  "(define-fun spec_exp_subtle_select_mask_u32 ((cond (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (ite (= cond #x00000000) #x00000000 #xffffffff))\n\n" ++
  "(define-fun spec_exp_subtle_select_u8 ((cond (_ BitVec 8)) (a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= cond #x00) b a))\n\n" ++
  "(define-fun spec_exp_subtle_select_u16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) b a))\n\n" ++
  "(define-fun spec_exp_subtle_select_i16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) b a))\n\n" ++
  "(define-fun spec_exp_subtle_select_i32 ((cond (_ BitVec 32)) (a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (ite (= cond #x00000000) b a))\n\n" ++
  "(define-fun spec_exp_subtle_eq_mask_u8 ((a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= a b) #xff #x00))\n\n" ++
  "(define-fun spec_exp_subtle_eq_mask_u16 ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= a b) #xffff #x0000))\n"

def exportExpBitopsSMT : String :=
  expBitopsSMTLib

def expSubtleextScalarGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/ExportBitopsExp.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv_exp_bitops.yml.\n" ++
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
  "pure func IsNonZeroU8(v uint8) (res uint8)\n\n" ++
  "ensures res == 0 || res == 1\n" ++
  "ensures (v == 0) ==> (res == 0)\n" ++
  "ensures (v != 0) ==> (res == 1)\n" ++
  "decreases\n" ++
  "pure func IsNonZeroU32(v uint32) (res uint8)\n\n" ++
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
  "pure func SelectU8(cond, a, b uint8) (res uint8)\n\n" ++
  "ensures (cond == 0) ==> (res == b)\n" ++
  "ensures (cond != 0) ==> (res == a)\n" ++
  "decreases\n" ++
  "pure func SelectU16(cond, a, b uint16) (res uint16)\n\n" ++
  "ensures (cond == 0) ==> (res == b)\n" ++
  "ensures (cond != 0) ==> (res == a)\n" ++
  "decreases\n" ++
  "pure func SelectI16(cond uint16, a, b int16) (res int16)\n\n" ++
  "ensures (cond == 0) ==> (res == b)\n" ++
  "ensures (cond != 0) ==> (res == a)\n" ++
  "decreases\n" ++
  "pure func SelectI32(cond uint32, a, b int32) (res int32)\n\n" ++
  "ensures (a == b) ==> (res == 255)\n" ++
  "ensures (a != b) ==> (res == 0)\n" ++
  "decreases\n" ++
  "pure func EqMaskU8(a, b uint8) (res uint8)\n\n" ++
  "ensures (a == b) ==> (res == 65535)\n" ++
  "ensures (a != b) ==> (res == 0)\n" ++
  "decreases\n" ++
  "pure func EqMaskU16(a, b uint16) (res uint16)\n"

def exportExpSubtleGobra : String :=
  expSubtleextScalarGobraStubs

def writeExpBitopsArtifacts : IO Unit :=
  Bind.bind (IO.FS.writeFile "../generated/exp_bitops.smt2" exportExpBitopsSMT) (fun _ =>
  IO.FS.writeFile "../../verify/gobra/stubs/exp/internal/subtleext/scalar_leaves.gobra" exportExpSubtleGobra)

def checkBitopsExpExportConsistency : Bool :=
  let smtDefs : List String := [
    "spec_exp_subtle_is_zero_u8",
    "spec_exp_subtle_is_nonzero_u8",
    "spec_exp_subtle_is_nonzero_u32",
    "spec_exp_subtle_select_mask_u8",
    "spec_exp_subtle_select_mask_u16",
    "spec_exp_subtle_select_mask_u32",
    "spec_exp_subtle_select_u8",
    "spec_exp_subtle_select_u16",
    "spec_exp_subtle_select_i16",
    "spec_exp_subtle_select_i32",
    "spec_exp_subtle_eq_mask_u8",
    "spec_exp_subtle_eq_mask_u16"
  ]
  let subtleStubs : List String := [
    "IsZeroU8", "IsNonZeroU8", "IsNonZeroU32",
    "SelectMaskU8", "SelectMaskU16", "SelectMaskU32",
    "SelectU8", "SelectU16", "SelectI16", "SelectI32",
    "EqMaskU8", "EqMaskU16"
  ]
  smtDefs.all (containsSubstr expBitopsSMTLib) &&
  subtleStubs.all (containsSubstr expSubtleextScalarGobraStubs)

end Spec.ExportBitopsExp
