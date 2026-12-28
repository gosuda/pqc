import Std.Tactic.BVDecide

namespace Spec.ExportBitopsRoot

-- =============================================================================
-- 1. internal/subtleext constant-time scalar leaves (15 leaves)
-- =============================================================================

def subtleIsZeroU8 (v : BitVec 8) : BitVec 8 :=
  let nonZero := (v ||| ((v ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 1 ^^^ nonZero

def subtleIsNonZeroU8 (v : BitVec 8) : BitVec 8 :=
  (v ||| ((v ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7

def subtleIsNonZeroU32 (v : BitVec 32) : BitVec 8 :=
  ((v ||| ((v ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31).truncate 8

def subtleIsNonZeroU64 (v : BitVec 64) : BitVec 8 :=
  ((v ||| ((v ^^^ BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) + BitVec.ofNat 64 1)) >>> 63).truncate 8

def subtleSelectMaskU8 (cond : BitVec 8) : BitVec 8 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 0 - nonZero

def subtleSelectMaskU16 (cond : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  BitVec.ofNat 16 0 - nonZero

def subtleSelectMaskU32 (cond : BitVec 32) : BitVec 32 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31
  BitVec.ofNat 32 0 - nonZero

def subtleSelectU8 (cond a b : BitVec 8) : BitVec 8 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  let mask := BitVec.ofNat 8 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def subtleSelectU16 (cond a b : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  let mask := BitVec.ofNat 16 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def subtleSelectI16 (cond a b : BitVec 16) : BitVec 16 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  let mask := BitVec.ofNat 16 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def subtleSelectI32 (cond a b : BitVec 32) : BitVec 32 :=
  let nonZero := (cond ||| ((cond ^^^ BitVec.ofNat 32 0xFFFFFFFF) + BitVec.ofNat 32 1)) >>> 31
  let mask := BitVec.ofNat 32 0 - nonZero
  b ^^^ ((a ^^^ b) &&& mask)

def subtleEqMaskU8 (a b : BitVec 8) : BitVec 8 :=
  let d := a ^^^ b
  let nonZero := (d ||| ((d ^^^ BitVec.ofNat 8 0xFF) + BitVec.ofNat 8 1)) >>> 7
  BitVec.ofNat 8 0 - (BitVec.ofNat 8 1 ^^^ nonZero)

def subtleEqMaskU16 (a b : BitVec 16) : BitVec 16 :=
  let d := a ^^^ b
  let nonZero := (d ||| ((d ^^^ BitVec.ofNat 16 0xFFFF) + BitVec.ofNat 16 1)) >>> 15
  BitVec.ofNat 16 0 - (BitVec.ofNat 16 1 ^^^ nonZero)

def subtleToI16 (u : BitVec 16) : BitVec 16 :=
  let half := (u &&& BitVec.ofNat 16 0x8000) >>> 1
  (u &&& BitVec.ofNat 16 0x7FFF) - half - half

def subtleToI8 (u : BitVec 8) : BitVec 8 :=
  let half := (u &&& BitVec.ofNat 8 0x80) >>> 1
  (u &&& BitVec.ofNat 8 0x7F) - half - half

theorem subtleIsZeroU8_spec (v : BitVec 8) :
    subtleIsZeroU8 v = (if v == BitVec.ofNat 8 0 then BitVec.ofNat 8 1 else BitVec.ofNat 8 0) ∧
    BitVec.ule (subtleIsZeroU8 v) (BitVec.ofNat 8 1) = true := by
  simp only [subtleIsZeroU8]
  bv_decide

#print axioms subtleIsZeroU8_spec

theorem subtleIsNonZeroU8_spec (v : BitVec 8) :
    subtleIsNonZeroU8 v = (if v == BitVec.ofNat 8 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (subtleIsNonZeroU8 v) (BitVec.ofNat 8 1) = true := by
  simp only [subtleIsNonZeroU8]
  bv_decide

#print axioms subtleIsNonZeroU8_spec

theorem subtleIsNonZeroU32_spec (v : BitVec 32) :
    subtleIsNonZeroU32 v = (if v == BitVec.ofNat 32 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (subtleIsNonZeroU32 v) (BitVec.ofNat 8 1) = true := by
  simp only [subtleIsNonZeroU32]
  bv_decide

#print axioms subtleIsNonZeroU32_spec

theorem subtleIsNonZeroU64_spec (v : BitVec 64) :
    subtleIsNonZeroU64 v = (if v == BitVec.ofNat 64 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 1) ∧
    BitVec.ule (subtleIsNonZeroU64 v) (BitVec.ofNat 8 1) = true := by
  simp only [subtleIsNonZeroU64]
  bv_decide

#print axioms subtleIsNonZeroU64_spec

theorem subtleSelectMaskU8_spec (cond : BitVec 8) :
    subtleSelectMaskU8 cond =
      (if cond == BitVec.ofNat 8 0 then BitVec.ofNat 8 0 else BitVec.ofNat 8 0xFF) := by
  simp only [subtleSelectMaskU8]
  bv_decide

#print axioms subtleSelectMaskU8_spec

theorem subtleSelectMaskU16_spec (cond : BitVec 16) :
    subtleSelectMaskU16 cond =
      (if cond == BitVec.ofNat 16 0 then BitVec.ofNat 16 0 else BitVec.ofNat 16 0xFFFF) := by
  simp only [subtleSelectMaskU16]
  bv_decide

#print axioms subtleSelectMaskU16_spec

theorem subtleSelectMaskU32_spec (cond : BitVec 32) :
    subtleSelectMaskU32 cond =
      (if cond == BitVec.ofNat 32 0 then BitVec.ofNat 32 0 else BitVec.ofNat 32 0xFFFFFFFF) := by
  simp only [subtleSelectMaskU32]
  bv_decide

#print axioms subtleSelectMaskU32_spec

theorem subtleSelectU8_spec (cond a b : BitVec 8) :
    subtleSelectU8 cond a b = (if cond == BitVec.ofNat 8 0 then b else a) := by
  simp only [subtleSelectU8]
  bv_decide

#print axioms subtleSelectU8_spec

theorem subtleSelectU16_spec (cond a b : BitVec 16) :
    subtleSelectU16 cond a b = (if cond == BitVec.ofNat 16 0 then b else a) := by
  simp only [subtleSelectU16]
  bv_decide

#print axioms subtleSelectU16_spec

theorem subtleSelectI16_spec (cond a b : BitVec 16) :
    subtleSelectI16 cond a b = (if cond == BitVec.ofNat 16 0 then b else a) := by
  simp only [subtleSelectI16]
  bv_decide

#print axioms subtleSelectI16_spec

theorem subtleSelectI32_spec (cond a b : BitVec 32) :
    subtleSelectI32 cond a b = (if cond == BitVec.ofNat 32 0 then b else a) := by
  simp only [subtleSelectI32]
  bv_decide

#print axioms subtleSelectI32_spec

theorem subtleEqMaskU8_spec (a b : BitVec 8) :
    subtleEqMaskU8 a b =
      (if a == b then BitVec.ofNat 8 0xFF else BitVec.ofNat 8 0) := by
  simp only [subtleEqMaskU8]
  bv_decide

#print axioms subtleEqMaskU8_spec

theorem subtleEqMaskU16_spec (a b : BitVec 16) :
    subtleEqMaskU16 a b =
      (if a == b then BitVec.ofNat 16 0xFFFF else BitVec.ofNat 16 0) := by
  simp only [subtleEqMaskU16]
  bv_decide

#print axioms subtleEqMaskU16_spec

theorem subtleToI16_spec (u : BitVec 16) :
    let r := subtleToI16 u
    r = u ∧
    BitVec.sle (BitVec.ofInt 16 (-32768)) r = true ∧
    BitVec.sle r (BitVec.ofNat 16 32767) = true ∧
    r.signExtend 32 =
      (if BitVec.ult u (BitVec.ofNat 16 0x8000) then u.zeroExtend 32 else u.zeroExtend 32 - BitVec.ofNat 32 65536) := by
  simp only [subtleToI16]
  bv_decide

#print axioms subtleToI16_spec

theorem subtleToI8_spec (u : BitVec 8) :
    let r := subtleToI8 u
    r = u ∧
    BitVec.sle (BitVec.ofInt 8 (-128)) r = true ∧
    BitVec.sle r (BitVec.ofNat 8 127) = true ∧
    r.signExtend 16 =
      (if BitVec.ult u (BitVec.ofNat 8 0x80) then u.zeroExtend 16 else u.zeroExtend 16 - BitVec.ofNat 16 256) := by
  simp only [subtleToI8]
  bv_decide

#print axioms subtleToI8_spec

-- =============================================================================
-- 2. kem/mlkem bitpack scalar leaves (12 leaves)
-- =============================================================================

def mlkemExtractBit (b j : BitVec 8) : BitVec 8 :=
  let m4 := BitVec.ofNat 8 0 - ((j >>> 2) &&& BitVec.ofNat 8 1)
  let b1 := (b &&& (m4 ^^^ BitVec.ofNat 8 0xFF)) ||| ((b >>> 4) &&& m4)
  let m2 := BitVec.ofNat 8 0 - ((j >>> 1) &&& BitVec.ofNat 8 1)
  let b2 := (b1 &&& (m2 ^^^ BitVec.ofNat 8 0xFF)) ||| ((b1 >>> 2) &&& m2)
  let m1 := BitVec.ofNat 8 0 - (j &&& BitVec.ofNat 8 1)
  let b3 := (b2 &&& (m1 ^^^ BitVec.ofNat 8 0xFF)) ||| ((b2 >>> 1) &&& m1)
  b3 &&& BitVec.ofNat 8 1

def mlkemExtractBitRef (b j : BitVec 8) : BitVec 8 :=
  if j == BitVec.ofNat 8 0 then b &&& BitVec.ofNat 8 1
  else if j == BitVec.ofNat 8 1 then (b >>> 1) &&& BitVec.ofNat 8 1
  else if j == BitVec.ofNat 8 2 then (b >>> 2) &&& BitVec.ofNat 8 1
  else if j == BitVec.ofNat 8 3 then (b >>> 3) &&& BitVec.ofNat 8 1
  else if j == BitVec.ofNat 8 4 then (b >>> 4) &&& BitVec.ofNat 8 1
  else if j == BitVec.ofNat 8 5 then (b >>> 5) &&& BitVec.ofNat 8 1
  else if j == BitVec.ofNat 8 6 then (b >>> 6) &&& BitVec.ofNat 8 1
  else (b >>> 7) &&& BitVec.ofNat 8 1

theorem mlkemExtractBit_spec (b j : BitVec 8)
    (hj : BitVec.ule j (BitVec.ofNat 8 7) = true) :
    mlkemExtractBit b j = mlkemExtractBitRef b j ∧
    BitVec.ule (mlkemExtractBit b j) (BitVec.ofNat 8 1) = true := by
  simp only [mlkemExtractBit, mlkemExtractBitRef]
  bv_decide

#print axioms mlkemExtractBit_spec

def mlkemUnpack4PairPacked (b : BitVec 8) : BitVec 16 :=
  (b &&& BitVec.ofNat 8 0x0F).zeroExtend 16 ||| ((b >>> 4).zeroExtend 16 <<< 8)

theorem mlkemUnpack4PairPacked_bounds (b : BitVec 8) :
    let p := mlkemUnpack4PairPacked b
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 16) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 16) = true := by
  simp only [mlkemUnpack4PairPacked]
  bv_decide

#print axioms mlkemUnpack4PairPacked_bounds

def mlkemUnpack10PairLo (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  let c0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& BitVec.ofNat 32 1023
  let c1 := ((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& BitVec.ofNat 32 1023
  c0 ||| (c1 <<< 16)

def mlkemUnpack10PairHi (b2 b3 b4 : BitVec 8) : BitVec 32 :=
  let c2 := ((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4)) &&& BitVec.ofNat 32 1023
  let c3 := ((b3.zeroExtend 32 >>> 6) ||| (b4.zeroExtend 32 <<< 2)) &&& BitVec.ofNat 32 1023
  c2 ||| (c3 <<< 16)

theorem mlkemUnpack10PairLo_bounds (b0 b1 b2 : BitVec 8) :
    let p := mlkemUnpack10PairLo b0 b1 b2
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 1024) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 1024) = true := by
  simp only [mlkemUnpack10PairLo]
  bv_decide

#print axioms mlkemUnpack10PairLo_bounds

theorem mlkemUnpack10PairHi_bounds (b2 b3 b4 : BitVec 8) :
    let p := mlkemUnpack10PairHi b2 b3 b4
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 1024) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 1024) = true := by
  simp only [mlkemUnpack10PairHi]
  bv_decide

#print axioms mlkemUnpack10PairHi_bounds

def mlkemUnpack11Pair0 (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  let c0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& BitVec.ofNat 32 2047
  let c1 := ((b1.zeroExtend 32 >>> 3) ||| (b2.zeroExtend 32 <<< 5)) &&& BitVec.ofNat 32 2047
  c0 ||| (c1 <<< 16)

def mlkemUnpack11Pair1 (b2 b3 b4 b5 : BitVec 8) : BitVec 32 :=
  let c2 := ((b2.zeroExtend 32 >>> 6) ||| (b3.zeroExtend 32 <<< 2) ||| (b4.zeroExtend 32 <<< 10)) &&& BitVec.ofNat 32 2047
  let c3 := ((b4.zeroExtend 32 >>> 1) ||| (b5.zeroExtend 32 <<< 7)) &&& BitVec.ofNat 32 2047
  c2 ||| (c3 <<< 16)

def mlkemUnpack11Pair2 (b5 b6 b7 b8 : BitVec 8) : BitVec 32 :=
  let c4 := ((b5.zeroExtend 32 >>> 4) ||| (b6.zeroExtend 32 <<< 4)) &&& BitVec.ofNat 32 2047
  let c5 := ((b6.zeroExtend 32 >>> 7) ||| (b7.zeroExtend 32 <<< 1) ||| (b8.zeroExtend 32 <<< 9)) &&& BitVec.ofNat 32 2047
  c4 ||| (c5 <<< 16)

def mlkemUnpack11Pair3 (b8 b9 b10 : BitVec 8) : BitVec 32 :=
  let c6 := ((b8.zeroExtend 32 >>> 2) ||| (b9.zeroExtend 32 <<< 6)) &&& BitVec.ofNat 32 2047
  let c7 := ((b9.zeroExtend 32 >>> 5) ||| (b10.zeroExtend 32 <<< 3)) &&& BitVec.ofNat 32 2047
  c6 ||| (c7 <<< 16)

theorem mlkemUnpack11Pair0_bounds (b0 b1 b2 : BitVec 8) :
    let p := mlkemUnpack11Pair0 b0 b1 b2
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 2048) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 2048) = true := by
  simp only [mlkemUnpack11Pair0]
  bv_decide

#print axioms mlkemUnpack11Pair0_bounds

theorem mlkemUnpack11Pair1_bounds (b2 b3 b4 b5 : BitVec 8) :
    let p := mlkemUnpack11Pair1 b2 b3 b4 b5
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 2048) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 2048) = true := by
  simp only [mlkemUnpack11Pair1]
  bv_decide

#print axioms mlkemUnpack11Pair1_bounds

theorem mlkemUnpack11Pair2_bounds (b5 b6 b7 b8 : BitVec 8) :
    let p := mlkemUnpack11Pair2 b5 b6 b7 b8
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 2048) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 2048) = true := by
  simp only [mlkemUnpack11Pair2]
  bv_decide

#print axioms mlkemUnpack11Pair2_bounds

theorem mlkemUnpack11Pair3_bounds (b8 b9 b10 : BitVec 8) :
    let p := mlkemUnpack11Pair3 b8 b9 b10
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 2048) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 2048) = true := by
  simp only [mlkemUnpack11Pair3]
  bv_decide

#print axioms mlkemUnpack11Pair3_bounds

def mlkemUnpack5Pair0 (b0 b1 : BitVec 8) : BitVec 16 :=
  let c0 := (b0 &&& BitVec.ofNat 8 31).zeroExtend 16
  let c1 := ((b0.zeroExtend 16 >>> 5) ||| (b1.zeroExtend 16 <<< 3)) &&& BitVec.ofNat 16 31
  c0 ||| (c1 <<< 8)

def mlkemUnpack5Pair1 (b1 b2 : BitVec 8) : BitVec 16 :=
  let c2 := ((b1 >>> 2) &&& BitVec.ofNat 8 31).zeroExtend 16
  let c3 := ((b1.zeroExtend 16 >>> 7) ||| (b2.zeroExtend 16 <<< 1)) &&& BitVec.ofNat 16 31
  c2 ||| (c3 <<< 8)

def mlkemUnpack5Pair2 (b2 b3 : BitVec 8) : BitVec 16 :=
  let c4 := ((b2.zeroExtend 16 >>> 4) ||| (b3.zeroExtend 16 <<< 4)) &&& BitVec.ofNat 16 31
  let c5 := ((b3 >>> 1) &&& BitVec.ofNat 8 31).zeroExtend 16
  c4 ||| (c5 <<< 8)

def mlkemUnpack5Pair3 (b3 b4 : BitVec 8) : BitVec 16 :=
  let c6 := ((b3.zeroExtend 16 >>> 6) ||| (b4.zeroExtend 16 <<< 2)) &&& BitVec.ofNat 16 31
  let c7 := (b4 >>> 3).zeroExtend 16
  c6 ||| (c7 <<< 8)

theorem mlkemUnpack5Pair0_bounds (b0 b1 : BitVec 8) :
    let p := mlkemUnpack5Pair0 b0 b1
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 32) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 32) = true := by
  simp only [mlkemUnpack5Pair0]
  bv_decide

#print axioms mlkemUnpack5Pair0_bounds

theorem mlkemUnpack5Pair1_bounds (b1 b2 : BitVec 8) :
    let p := mlkemUnpack5Pair1 b1 b2
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 32) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 32) = true := by
  simp only [mlkemUnpack5Pair1]
  bv_decide

#print axioms mlkemUnpack5Pair1_bounds

theorem mlkemUnpack5Pair2_bounds (b2 b3 : BitVec 8) :
    let p := mlkemUnpack5Pair2 b2 b3
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 32) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 32) = true := by
  simp only [mlkemUnpack5Pair2]
  bv_decide

#print axioms mlkemUnpack5Pair2_bounds

theorem mlkemUnpack5Pair3_bounds (b3 b4 : BitVec 8) :
    let p := mlkemUnpack5Pair3 b3 b4
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 32) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 32) = true := by
  simp only [mlkemUnpack5Pair3]
  bv_decide

#print axioms mlkemUnpack5Pair3_bounds

-- =============================================================================
-- 3. sign/mldsa sampling & packing scalar leaves (18 leaves)
-- =============================================================================

def mldsaLowBitU64 (x : BitVec 64) : BitVec 64 :=
  x &&& BitVec.ofNat 64 1

theorem mldsaLowBitU64_bounds (x : BitVec 64) :
    BitVec.ule (mldsaLowBitU64 x) (BitVec.ofNat 64 1) = true := by
  simp only [mldsaLowBitU64]
  bv_decide

#print axioms mldsaLowBitU64_bounds

def mldsaUnpackNibblesPacked (b : BitVec 8) : BitVec 16 :=
  (b &&& BitVec.ofNat 8 0x0F).zeroExtend 16 ||| ((b >>> 4).zeroExtend 16 <<< 8)

theorem mldsaUnpackNibblesPacked_bounds (b : BitVec 8) :
    let p := mldsaUnpackNibblesPacked b
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 16) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 16) = true := by
  simp only [mldsaUnpackNibblesPacked]
  bv_decide

#print axioms mldsaUnpackNibblesPacked_bounds

def mldsaUnpackT1PairLo (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  let c0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& BitVec.ofNat 32 0x3FF
  let c1 := ((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& BitVec.ofNat 32 0x3FF
  c0 ||| (c1 <<< 16)

def mldsaUnpackT1PairHi (b2 b3 b4 : BitVec 8) : BitVec 32 :=
  let c2 := ((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4)) &&& BitVec.ofNat 32 0x3FF
  let c3 := ((b3.zeroExtend 32 >>> 6) ||| (b4.zeroExtend 32 <<< 2)) &&& BitVec.ofNat 32 0x3FF
  c2 ||| (c3 <<< 16)

theorem mldsaUnpackT1PairLo_bounds (b0 b1 b2 : BitVec 8) :
    let p := mldsaUnpackT1PairLo b0 b1 b2
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 1024) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 1024) = true := by
  simp only [mldsaUnpackT1PairLo]
  bv_decide

#print axioms mldsaUnpackT1PairLo_bounds

theorem mldsaUnpackT1PairHi_bounds (b2 b3 b4 : BitVec 8) :
    let p := mldsaUnpackT1PairHi b2 b3 b4
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 1024) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 1024) = true := by
  simp only [mldsaUnpackT1PairHi]
  bv_decide

#print axioms mldsaUnpackT1PairHi_bounds

def mldsaUnpack13Pair0 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  let t0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& BitVec.ofNat 32 0x1FFF
  let t1 := ((b1.zeroExtend 32 >>> 5) ||| (b2.zeroExtend 32 <<< 3) ||| (b3.zeroExtend 32 <<< 11)) &&& BitVec.ofNat 32 0x1FFF
  t0 ||| (t1 <<< 16)

def mldsaUnpack13Pair1 (b3 b4 b5 b6 : BitVec 8) : BitVec 32 :=
  let t2 := ((b3.zeroExtend 32 >>> 2) ||| (b4.zeroExtend 32 <<< 6)) &&& BitVec.ofNat 32 0x1FFF
  let t3 := ((b4.zeroExtend 32 >>> 7) ||| (b5.zeroExtend 32 <<< 1) ||| (b6.zeroExtend 32 <<< 9)) &&& BitVec.ofNat 32 0x1FFF
  t2 ||| (t3 <<< 16)

def mldsaUnpack13Pair2 (b6 b7 b8 b9 : BitVec 8) : BitVec 32 :=
  let t4 := ((b6.zeroExtend 32 >>> 4) ||| (b7.zeroExtend 32 <<< 4) ||| (b8.zeroExtend 32 <<< 12)) &&& BitVec.ofNat 32 0x1FFF
  let t5 := ((b8.zeroExtend 32 >>> 1) ||| (b9.zeroExtend 32 <<< 7)) &&& BitVec.ofNat 32 0x1FFF
  t4 ||| (t5 <<< 16)

def mldsaUnpack13Pair3 (b9 b10 b11 b12 : BitVec 8) : BitVec 32 :=
  let t6 := ((b9.zeroExtend 32 >>> 6) ||| (b10.zeroExtend 32 <<< 2) ||| (b11.zeroExtend 32 <<< 10)) &&& BitVec.ofNat 32 0x1FFF
  let t7 := ((b11.zeroExtend 32 >>> 3) ||| (b12.zeroExtend 32 <<< 5)) &&& BitVec.ofNat 32 0x1FFF
  t6 ||| (t7 <<< 16)

theorem mldsaUnpack13Pair0_bounds (b0 b1 b2 b3 : BitVec 8) :
    let p := mldsaUnpack13Pair0 b0 b1 b2 b3
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 8192) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 8192) = true := by
  simp only [mldsaUnpack13Pair0]
  bv_decide

#print axioms mldsaUnpack13Pair0_bounds

theorem mldsaUnpack13Pair1_bounds (b3 b4 b5 b6 : BitVec 8) :
    let p := mldsaUnpack13Pair1 b3 b4 b5 b6
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 8192) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 8192) = true := by
  simp only [mldsaUnpack13Pair1]
  bv_decide

#print axioms mldsaUnpack13Pair1_bounds

theorem mldsaUnpack13Pair2_bounds (b6 b7 b8 b9 : BitVec 8) :
    let p := mldsaUnpack13Pair2 b6 b7 b8 b9
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 8192) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 8192) = true := by
  simp only [mldsaUnpack13Pair2]
  bv_decide

#print axioms mldsaUnpack13Pair2_bounds

theorem mldsaUnpack13Pair3_bounds (b9 b10 b11 b12 : BitVec 8) :
    let p := mldsaUnpack13Pair3 b9 b10 b11 b12
    BitVec.ult (p &&& BitVec.ofNat 32 0xFFFF) (BitVec.ofNat 32 8192) = true ∧
    BitVec.ult (p >>> 16) (BitVec.ofNat 32 8192) = true := by
  simp only [mldsaUnpack13Pair3]
  bv_decide

#print axioms mldsaUnpack13Pair3_bounds

def mldsaUnpackEta2Pair0 (b0 : BitVec 8) : BitVec 16 :=
  let t0 := (b0 &&& BitVec.ofNat 8 7).zeroExtend 16
  let t1 := ((b0 >>> 3) &&& BitVec.ofNat 8 7).zeroExtend 16
  t0 ||| (t1 <<< 8)

def mldsaUnpackEta2Pair1 (b0 b1 : BitVec 8) : BitVec 16 :=
  let t2 := ((b0.zeroExtend 16 >>> 6) ||| (b1.zeroExtend 16 <<< 2)) &&& BitVec.ofNat 16 7
  let t3 := ((b1 >>> 1) &&& BitVec.ofNat 8 7).zeroExtend 16
  t2 ||| (t3 <<< 8)

def mldsaUnpackEta2Pair2 (b1 b2 : BitVec 8) : BitVec 16 :=
  let t4 := ((b1 >>> 4) &&& BitVec.ofNat 8 7).zeroExtend 16
  let t5 := ((b1.zeroExtend 16 >>> 7) ||| (b2.zeroExtend 16 <<< 1)) &&& BitVec.ofNat 16 7
  t4 ||| (t5 <<< 8)

def mldsaUnpackEta2Pair3 (b2 : BitVec 8) : BitVec 16 :=
  let t6 := ((b2 >>> 2) &&& BitVec.ofNat 8 7).zeroExtend 16
  let t7 := ((b2 >>> 5) &&& BitVec.ofNat 8 7).zeroExtend 16
  t6 ||| (t7 <<< 8)

theorem mldsaUnpackEta2Pair0_bounds (b0 : BitVec 8) :
    let p := mldsaUnpackEta2Pair0 b0
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 8) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 8) = true := by
  simp only [mldsaUnpackEta2Pair0]
  bv_decide

#print axioms mldsaUnpackEta2Pair0_bounds

theorem mldsaUnpackEta2Pair1_bounds (b0 b1 : BitVec 8) :
    let p := mldsaUnpackEta2Pair1 b0 b1
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 8) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 8) = true := by
  simp only [mldsaUnpackEta2Pair1]
  bv_decide

#print axioms mldsaUnpackEta2Pair1_bounds

theorem mldsaUnpackEta2Pair2_bounds (b1 b2 : BitVec 8) :
    let p := mldsaUnpackEta2Pair2 b1 b2
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 8) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 8) = true := by
  simp only [mldsaUnpackEta2Pair2]
  bv_decide

#print axioms mldsaUnpackEta2Pair2_bounds

theorem mldsaUnpackEta2Pair3_bounds (b2 : BitVec 8) :
    let p := mldsaUnpackEta2Pair3 b2
    BitVec.ult (p &&& BitVec.ofNat 16 0xFF) (BitVec.ofNat 16 8) = true ∧
    BitVec.ult (p >>> 8) (BitVec.ofNat 16 8) = true := by
  simp only [mldsaUnpackEta2Pair3]
  bv_decide

#print axioms mldsaUnpackEta2Pair3_bounds

def mldsaUnpackZ18Lane0 (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16)) &&& BitVec.ofNat 32 0x3FFFF

def mldsaUnpackZ18Lane1 (b2 b3 b4 : BitVec 8) : BitVec 32 :=
  ((b2.zeroExtend 32 >>> 2) ||| (b3.zeroExtend 32 <<< 6) ||| (b4.zeroExtend 32 <<< 14)) &&& BitVec.ofNat 32 0x3FFFF

def mldsaUnpackZ18Lane2 (b4 b5 b6 : BitVec 8) : BitVec 32 :=
  ((b4.zeroExtend 32 >>> 4) ||| (b5.zeroExtend 32 <<< 4) ||| (b6.zeroExtend 32 <<< 12)) &&& BitVec.ofNat 32 0x3FFFF

def mldsaUnpackZ18Lane3 (b6 b7 b8 : BitVec 8) : BitVec 32 :=
  ((b6.zeroExtend 32 >>> 6) ||| (b7.zeroExtend 32 <<< 2) ||| (b8.zeroExtend 32 <<< 10)) &&& BitVec.ofNat 32 0x3FFFF

theorem mldsaUnpackZ18Lane0_bounds (b0 b1 b2 : BitVec 8) :
    BitVec.ult (mldsaUnpackZ18Lane0 b0 b1 b2) (BitVec.ofNat 32 262144) = true := by
  simp only [mldsaUnpackZ18Lane0]
  bv_decide

#print axioms mldsaUnpackZ18Lane0_bounds

theorem mldsaUnpackZ18Lane1_bounds (b2 b3 b4 : BitVec 8) :
    BitVec.ult (mldsaUnpackZ18Lane1 b2 b3 b4) (BitVec.ofNat 32 262144) = true := by
  simp only [mldsaUnpackZ18Lane1]
  bv_decide

#print axioms mldsaUnpackZ18Lane1_bounds

theorem mldsaUnpackZ18Lane2_bounds (b4 b5 b6 : BitVec 8) :
    BitVec.ult (mldsaUnpackZ18Lane2 b4 b5 b6) (BitVec.ofNat 32 262144) = true := by
  simp only [mldsaUnpackZ18Lane2]
  bv_decide

#print axioms mldsaUnpackZ18Lane2_bounds

theorem mldsaUnpackZ18Lane3_bounds (b6 b7 b8 : BitVec 8) :
    BitVec.ult (mldsaUnpackZ18Lane3 b6 b7 b8) (BitVec.ofNat 32 262144) = true := by
  simp only [mldsaUnpackZ18Lane3]
  bv_decide

#print axioms mldsaUnpackZ18Lane3_bounds

def mldsaUnpackZ20Lane0 (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16)) &&& BitVec.ofNat 32 0xFFFFF

def mldsaUnpackZ20Lane1 (b2 b3 b4 : BitVec 8) : BitVec 32 :=
  ((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4) ||| (b4.zeroExtend 32 <<< 12)) &&& BitVec.ofNat 32 0xFFFFF

theorem mldsaUnpackZ20Lane0_bounds (b0 b1 b2 : BitVec 8) :
    BitVec.ult (mldsaUnpackZ20Lane0 b0 b1 b2) (BitVec.ofNat 32 1048576) = true := by
  simp only [mldsaUnpackZ20Lane0]
  bv_decide

#print axioms mldsaUnpackZ20Lane0_bounds

theorem mldsaUnpackZ20Lane1_bounds (b2 b3 b4 : BitVec 8) :
    BitVec.ult (mldsaUnpackZ20Lane1 b2 b3 b4) (BitVec.ofNat 32 1048576) = true := by
  simp only [mldsaUnpackZ20Lane1]
  bv_decide

#print axioms mldsaUnpackZ20Lane1_bounds

-- =============================================================================
-- 4. Boundary sample checks and Layer 0 -> Layer 1/2 exporters
-- =============================================================================

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def checkBitopsRootBoundarySamples : Bool :=
  let s0 := subtleIsZeroU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 1
  let s1 := subtleIsZeroU8 (BitVec.ofNat 8 0x80) == BitVec.ofNat 8 0
  let s2 := subtleIsNonZeroU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 0
  let s3 := subtleIsNonZeroU8 (BitVec.ofNat 8 0x80) == BitVec.ofNat 8 1
  let s4 := subtleIsNonZeroU32 (BitVec.ofNat 32 0) == BitVec.ofNat 8 0
  let s5 := subtleIsNonZeroU32 (BitVec.ofNat 32 0x80000000) == BitVec.ofNat 8 1
  let s6 := subtleIsNonZeroU64 (BitVec.ofNat 64 0) == BitVec.ofNat 8 0
  let s7 := subtleIsNonZeroU64 (BitVec.ofNat 64 0x8000000000000000) == BitVec.ofNat 8 1
  let s8 := subtleSelectMaskU8 (BitVec.ofNat 8 0) == BitVec.ofNat 8 0
  let s9 := subtleSelectMaskU8 (BitVec.ofNat 8 5) == BitVec.ofNat 8 0xFF
  let s10 := subtleSelectMaskU16 (BitVec.ofNat 16 0) == BitVec.ofNat 16 0
  let s11 := subtleSelectMaskU16 (BitVec.ofNat 16 3) == BitVec.ofNat 16 0xFFFF
  let s12 := subtleSelectMaskU32 (BitVec.ofNat 32 0) == BitVec.ofNat 32 0
  let s13 := subtleSelectMaskU32 (BitVec.ofNat 32 7) == BitVec.ofNat 32 0xFFFFFFFF
  let s14 := subtleSelectU8 (BitVec.ofNat 8 1) (BitVec.ofNat 8 0xA5) (BitVec.ofNat 8 0x5A) == BitVec.ofNat 8 0xA5
  let s15 := subtleSelectU8 (BitVec.ofNat 8 0) (BitVec.ofNat 8 0xA5) (BitVec.ofNat 8 0x5A) == BitVec.ofNat 8 0x5A
  let s16 := subtleSelectU16 (BitVec.ofNat 16 1) (BitVec.ofNat 16 0x1234) (BitVec.ofNat 16 0xABCD) == BitVec.ofNat 16 0x1234
  let s17 := subtleSelectU16 (BitVec.ofNat 16 0) (BitVec.ofNat 16 0x1234) (BitVec.ofNat 16 0xABCD) == BitVec.ofNat 16 0xABCD
  let s18 := subtleSelectI16 (BitVec.ofNat 16 1) (BitVec.ofInt 16 (-1234)) (BitVec.ofInt 16 5678) == BitVec.ofInt 16 (-1234)
  let s19 := subtleSelectI32 (BitVec.ofNat 32 0) (BitVec.ofInt 32 (-99)) (BitVec.ofInt 32 77) == BitVec.ofInt 32 77
  let s20 := subtleEqMaskU8 (BitVec.ofNat 8 0x42) (BitVec.ofNat 8 0x42) == BitVec.ofNat 8 0xFF
  let s21 := subtleEqMaskU8 (BitVec.ofNat 8 0x42) (BitVec.ofNat 8 0x43) == BitVec.ofNat 8 0
  let s22 := subtleEqMaskU16 (BitVec.ofNat 16 0xBEEF) (BitVec.ofNat 16 0xBEEF) == BitVec.ofNat 16 0xFFFF
  let s23 := subtleEqMaskU16 (BitVec.ofNat 16 0xBEEF) (BitVec.ofNat 16 0xCAFE) == BitVec.ofNat 16 0
  let s24 := subtleToI16 (BitVec.ofNat 16 0x7FFF) == BitVec.ofInt 16 32767
  let s25 := subtleToI16 (BitVec.ofNat 16 0x8000) == BitVec.ofInt 16 (-32768)
  let s26 := subtleToI16 (BitVec.ofNat 16 0xFFFF) == BitVec.ofInt 16 (-1)
  let s27 := subtleToI8 (BitVec.ofNat 8 0x7F) == BitVec.ofInt 8 127
  let s28 := subtleToI8 (BitVec.ofNat 8 0x80) == BitVec.ofInt 8 (-128)
  let s29 := subtleToI8 (BitVec.ofNat 8 0xFF) == BitVec.ofInt 8 (-1)
  let k0 := mlkemExtractBit (BitVec.ofNat 8 0xA5) (BitVec.ofNat 8 7) == BitVec.ofNat 8 1
  let k1 := mlkemExtractBit (BitVec.ofNat 8 0xA5) (BitVec.ofNat 8 6) == BitVec.ofNat 8 0
  let k2 := mlkemUnpack4PairPacked (BitVec.ofNat 8 0xD7) == BitVec.ofNat 16 0x0D07
  let k3 := mlkemUnpack10PairLo (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 32 0x03FF03FF
  let k4 := mlkemUnpack11Pair0 (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 32 0x07FF07FF
  let k5 := mlkemUnpack5Pair0 (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 16 0x1F1F
  let d0 := mldsaLowBitU64 (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFE) == BitVec.ofNat 64 0
  let d1 := mldsaLowBitU64 (BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF) == BitVec.ofNat 64 1
  let d2 := mldsaUnpackNibblesPacked (BitVec.ofNat 8 0x84) == BitVec.ofNat 16 0x0804
  let d3 := mldsaUnpackT1PairLo (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 32 0x03FF03FF
  let d4 := mldsaUnpack13Pair0 (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 32 0x1FFF1FFF
  let d5 := mldsaUnpackEta2Pair0 (BitVec.ofNat 8 0xFF) == BitVec.ofNat 16 0x0707
  let d6 := mldsaUnpackZ18Lane0 (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 32 0x0003FFFF
  let d7 := mldsaUnpackZ20Lane0 (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) (BitVec.ofNat 8 0xFF) == BitVec.ofNat 32 0x000FFFFF
  s0 && s1 && s2 && s3 && s4 && s5 && s6 && s7 && s8 && s9 &&
    s10 && s11 && s12 && s13 && s14 && s15 && s16 && s17 && s18 && s19 &&
    s20 && s21 && s22 && s23 && s24 && s25 && s26 && s27 && s28 && s29 &&
    k0 && k1 && k2 && k3 && k4 && k5 &&
    d0 && d1 && d2 && d3 && d4 && d5 && d6 && d7

def rootBitopsSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/ExportBitopsRoot.lean (Layer 0 -> Layer 2 bridge)\n" ++
  "(define-fun spec_subtle_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00) #x01 #x00))\n\n" ++
  "(define-fun spec_subtle_is_nonzero_u8 ((v (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00) #x00 #x01))\n\n" ++
  "(define-fun spec_subtle_is_nonzero_u32 ((v (_ BitVec 32))) (_ BitVec 8)\n" ++
  "  (ite (= v #x00000000) #x00 #x01))\n\n" ++
  "(define-fun spec_subtle_is_nonzero_u64 ((v (_ BitVec 64))) (_ BitVec 8)\n" ++
  "  (ite (= v #x0000000000000000) #x00 #x01))\n\n" ++
  "(define-fun spec_subtle_select_mask_u8 ((cond (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= cond #x00) #x00 #xff))\n\n" ++
  "(define-fun spec_subtle_select_mask_u16 ((cond (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) #x0000 #xffff))\n\n" ++
  "(define-fun spec_subtle_select_mask_u32 ((cond (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (ite (= cond #x00000000) #x00000000 #xffffffff))\n\n" ++
  "(define-fun spec_subtle_select_u8 ((cond (_ BitVec 8)) (a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= cond #x00) b a))\n\n" ++
  "(define-fun spec_subtle_select_u16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) b a))\n\n" ++
  "(define-fun spec_subtle_select_i16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= cond #x0000) b a))\n\n" ++
  "(define-fun spec_subtle_select_i32 ((cond (_ BitVec 32)) (a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (ite (= cond #x00000000) b a))\n\n" ++
  "(define-fun spec_subtle_eq_mask_u8 ((a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (ite (= a b) #xff #x00))\n\n" ++
  "(define-fun spec_subtle_eq_mask_u16 ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (ite (= a b) #xffff #x0000))\n\n" ++
  "(define-fun spec_subtle_to_i16 ((u (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  u)\n\n" ++
  "(define-fun spec_subtle_to_i8 ((u (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  u)\n\n" ++
  "(define-fun spec_mlkem_extract_bit ((b (_ BitVec 8)) (j (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (bvand (bvlshr b j) #x01))\n\n" ++
  "(define-fun spec_mlkem_unpack4_pair_packed ((b (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (bvor ((_ zero_extend 8) (bvand b #x0f))\n" ++
  "        (bvshl ((_ zero_extend 8) (bvlshr b #x04)) #x0008)))\n\n" ++
  "(define-fun spec_mlkem_unpack10_pair_lo ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x000003ff))\n" ++
  "        (c1 (bvand (bvor (bvlshr ((_ zero_extend 24) b1) #x00000002) (bvshl ((_ zero_extend 24) b2) #x00000006)) #x000003ff)))\n" ++
  "    (bvor c0 (bvshl c1 #x00000010))))\n\n" ++
  "(define-fun spec_mlkem_unpack10_pair_hi ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c2 (bvand (bvor (bvlshr ((_ zero_extend 24) b2) #x00000004) (bvshl ((_ zero_extend 24) b3) #x00000004)) #x000003ff))\n" ++
  "        (c3 (bvand (bvor (bvlshr ((_ zero_extend 24) b3) #x00000006) (bvshl ((_ zero_extend 24) b4) #x00000002)) #x000003ff)))\n" ++
  "    (bvor c2 (bvshl c3 #x00000010))))\n\n" ++
  "(define-fun spec_mlkem_unpack11_pair0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x000007ff))\n" ++
  "        (c1 (bvand (bvor (bvlshr ((_ zero_extend 24) b1) #x00000003) (bvshl ((_ zero_extend 24) b2) #x00000005)) #x000007ff)))\n" ++
  "    (bvor c0 (bvshl c1 #x00000010))))\n\n" ++
  "(define-fun spec_mlkem_unpack11_pair1 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8)) (b5 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c2 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b2) #x00000006) (bvshl ((_ zero_extend 24) b3) #x00000002)) (bvshl ((_ zero_extend 24) b4) #x0000000a)) #x000007ff))\n" ++
  "        (c3 (bvand (bvor (bvlshr ((_ zero_extend 24) b4) #x00000001) (bvshl ((_ zero_extend 24) b5) #x00000007)) #x000007ff)))\n" ++
  "    (bvor c2 (bvshl c3 #x00000010))))\n\n" ++
  "(define-fun spec_mlkem_unpack11_pair2 ((b5 (_ BitVec 8)) (b6 (_ BitVec 8)) (b7 (_ BitVec 8)) (b8 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c4 (bvand (bvor (bvlshr ((_ zero_extend 24) b5) #x00000004) (bvshl ((_ zero_extend 24) b6) #x00000004)) #x000007ff))\n" ++
  "        (c5 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b6) #x00000007) (bvshl ((_ zero_extend 24) b7) #x00000001)) (bvshl ((_ zero_extend 24) b8) #x00000009)) #x000007ff)))\n" ++
  "    (bvor c4 (bvshl c5 #x00000010))))\n\n" ++
  "(define-fun spec_mlkem_unpack11_pair3 ((b8 (_ BitVec 8)) (b9 (_ BitVec 8)) (b10 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c6 (bvand (bvor (bvlshr ((_ zero_extend 24) b8) #x00000002) (bvshl ((_ zero_extend 24) b9) #x00000006)) #x000007ff))\n" ++
  "        (c7 (bvand (bvor (bvlshr ((_ zero_extend 24) b9) #x00000005) (bvshl ((_ zero_extend 24) b10) #x00000003)) #x000007ff)))\n" ++
  "    (bvor c6 (bvshl c7 #x00000010))))\n\n" ++
  "(define-fun spec_mlkem_unpack5_pair0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((c0 ((_ zero_extend 8) (bvand b0 #x1f)))\n" ++
  "        (c1 (bvand (bvor (bvlshr ((_ zero_extend 8) b0) #x0005) (bvshl ((_ zero_extend 8) b1) #x0003)) #x001f)))\n" ++
  "    (bvor c0 (bvshl c1 #x0008))))\n\n" ++
  "(define-fun spec_mlkem_unpack5_pair1 ((b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((c2 ((_ zero_extend 8) (bvand (bvlshr b1 #x02) #x1f)))\n" ++
  "        (c3 (bvand (bvor (bvlshr ((_ zero_extend 8) b1) #x0007) (bvshl ((_ zero_extend 8) b2) #x0001)) #x001f)))\n" ++
  "    (bvor c2 (bvshl c3 #x0008))))\n\n" ++
  "(define-fun spec_mlkem_unpack5_pair2 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((c4 (bvand (bvor (bvlshr ((_ zero_extend 8) b2) #x0004) (bvshl ((_ zero_extend 8) b3) #x0004)) #x001f))\n" ++
  "        (c5 ((_ zero_extend 8) (bvand (bvlshr b3 #x01) #x1f))))\n" ++
  "    (bvor c4 (bvshl c5 #x0008))))\n\n" ++
  "(define-fun spec_mlkem_unpack5_pair3 ((b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((c6 (bvand (bvor (bvlshr ((_ zero_extend 8) b3) #x0006) (bvshl ((_ zero_extend 8) b4) #x0002)) #x001f))\n" ++
  "        (c7 ((_ zero_extend 8) (bvlshr b4 #x03))))\n" ++
  "    (bvor c6 (bvshl c7 #x0008))))\n\n" ++
  "(define-fun spec_mldsa_low_bit_u64 ((x (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (bvand x #x0000000000000001))\n\n" ++
  "(define-fun spec_mldsa_unpack_nibbles_packed ((b (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (bvor ((_ zero_extend 8) (bvand b #x0f))\n" ++
  "        (bvshl ((_ zero_extend 8) (bvlshr b #x04)) #x0008)))\n\n" ++
  "(define-fun spec_mldsa_unpack_t1_pair_lo ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x000003ff))\n" ++
  "        (c1 (bvand (bvor (bvlshr ((_ zero_extend 24) b1) #x00000002) (bvshl ((_ zero_extend 24) b2) #x00000006)) #x000003ff)))\n" ++
  "    (bvor c0 (bvshl c1 #x00000010))))\n\n" ++
  "(define-fun spec_mldsa_unpack_t1_pair_hi ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((c2 (bvand (bvor (bvlshr ((_ zero_extend 24) b2) #x00000004) (bvshl ((_ zero_extend 24) b3) #x00000004)) #x000003ff))\n" ++
  "        (c3 (bvand (bvor (bvlshr ((_ zero_extend 24) b3) #x00000006) (bvshl ((_ zero_extend 24) b4) #x00000002)) #x000003ff)))\n" ++
  "    (bvor c2 (bvshl c3 #x00000010))))\n\n" ++
  "(define-fun spec_mldsa_unpack13_pair0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8)) (b3 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((t0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x00001fff))\n" ++
  "        (t1 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b1) #x00000005) (bvshl ((_ zero_extend 24) b2) #x00000003)) (bvshl ((_ zero_extend 24) b3) #x0000000b)) #x00001fff)))\n" ++
  "    (bvor t0 (bvshl t1 #x00000010))))\n\n" ++
  "(define-fun spec_mldsa_unpack13_pair1 ((b3 (_ BitVec 8)) (b4 (_ BitVec 8)) (b5 (_ BitVec 8)) (b6 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((t2 (bvand (bvor (bvlshr ((_ zero_extend 24) b3) #x00000002) (bvshl ((_ zero_extend 24) b4) #x00000006)) #x00001fff))\n" ++
  "        (t3 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b4) #x00000007) (bvshl ((_ zero_extend 24) b5) #x00000001)) (bvshl ((_ zero_extend 24) b6) #x00000009)) #x00001fff)))\n" ++
  "    (bvor t2 (bvshl t3 #x00000010))))\n\n" ++
  "(define-fun spec_mldsa_unpack13_pair2 ((b6 (_ BitVec 8)) (b7 (_ BitVec 8)) (b8 (_ BitVec 8)) (b9 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((t4 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b6) #x00000004) (bvshl ((_ zero_extend 24) b7) #x00000004)) (bvshl ((_ zero_extend 24) b8) #x0000000c)) #x00001fff))\n" ++
  "        (t5 (bvand (bvor (bvlshr ((_ zero_extend 24) b8) #x00000001) (bvshl ((_ zero_extend 24) b9) #x00000007)) #x00001fff)))\n" ++
  "    (bvor t4 (bvshl t5 #x00000010))))\n\n" ++
  "(define-fun spec_mldsa_unpack13_pair3 ((b9 (_ BitVec 8)) (b10 (_ BitVec 8)) (b11 (_ BitVec 8)) (b12 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (let ((t6 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b9) #x00000006) (bvshl ((_ zero_extend 24) b10) #x00000002)) (bvshl ((_ zero_extend 24) b11) #x0000000a)) #x00001fff))\n" ++
  "        (t7 (bvand (bvor (bvlshr ((_ zero_extend 24) b11) #x00000003) (bvshl ((_ zero_extend 24) b12) #x00000005)) #x00001fff)))\n" ++
  "    (bvor t6 (bvshl t7 #x00000010))))\n\n" ++
  "(define-fun spec_mldsa_unpack_eta2_pair0 ((b0 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((t0 ((_ zero_extend 8) (bvand b0 #x07)))\n" ++
  "        (t1 ((_ zero_extend 8) (bvand (bvlshr b0 #x03) #x07))))\n" ++
  "    (bvor t0 (bvshl t1 #x0008))))\n\n" ++
  "(define-fun spec_mldsa_unpack_eta2_pair1 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((t2 (bvand (bvor (bvlshr ((_ zero_extend 8) b0) #x0006) (bvshl ((_ zero_extend 8) b1) #x0002)) #x0007))\n" ++
  "        (t3 ((_ zero_extend 8) (bvand (bvlshr b1 #x01) #x07))))\n" ++
  "    (bvor t2 (bvshl t3 #x0008))))\n\n" ++
  "(define-fun spec_mldsa_unpack_eta2_pair2 ((b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((t4 ((_ zero_extend 8) (bvand (bvlshr b1 #x04) #x07)))\n" ++
  "        (t5 (bvand (bvor (bvlshr ((_ zero_extend 8) b1) #x0007) (bvshl ((_ zero_extend 8) b2) #x0001)) #x0007)))\n" ++
  "    (bvor t4 (bvshl t5 #x0008))))\n\n" ++
  "(define-fun spec_mldsa_unpack_eta2_pair3 ((b2 (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (let ((t6 ((_ zero_extend 8) (bvand (bvlshr b2 #x02) #x07)))\n" ++
  "        (t7 ((_ zero_extend 8) (bvand (bvlshr b2 #x05) #x07))))\n" ++
  "    (bvor t6 (bvshl t7 #x0008))))\n\n" ++
  "(define-fun spec_mldsa_unpack_z18_lane0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (bvand (bvor (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) (bvshl ((_ zero_extend 24) b2) #x00000010)) #x0003ffff))\n\n" ++
  "(define-fun spec_mldsa_unpack_z18_lane1 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b2) #x00000002) (bvshl ((_ zero_extend 24) b3) #x00000006)) (bvshl ((_ zero_extend 24) b4) #x0000000e)) #x0003ffff))\n\n" ++
  "(define-fun spec_mldsa_unpack_z18_lane2 ((b4 (_ BitVec 8)) (b5 (_ BitVec 8)) (b6 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b4) #x00000004) (bvshl ((_ zero_extend 24) b5) #x00000004)) (bvshl ((_ zero_extend 24) b6) #x0000000c)) #x0003ffff))\n\n" ++
  "(define-fun spec_mldsa_unpack_z18_lane3 ((b6 (_ BitVec 8)) (b7 (_ BitVec 8)) (b8 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b6) #x00000006) (bvshl ((_ zero_extend 24) b7) #x00000002)) (bvshl ((_ zero_extend 24) b8) #x0000000a)) #x0003ffff))\n\n" ++
  "(define-fun spec_mldsa_unpack_z20_lane0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (bvand (bvor (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) (bvshl ((_ zero_extend 24) b2) #x00000010)) #x000fffff))\n\n" ++
  "(define-fun spec_mldsa_unpack_z20_lane1 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)\n" ++
  "  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b2) #x00000004) (bvshl ((_ zero_extend 24) b3) #x00000004)) (bvshl ((_ zero_extend 24) b4) #x0000000c)) #x000fffff))\n"

def subtleextScalarGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/ExportBitopsRoot.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv_root_bitops.yml.\n" ++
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
  "pure func EqMaskU16(a, b uint16) (res uint16)\n\n" ++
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

def mlkemBitpackGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/ExportBitopsRoot.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv_root_bitops.yml.\n" ++
  "package mlkem\n\n" ++
  "requires 0 <= j && j < 8\n" ++
  "ensures  bit == 0 || bit == 1\n" ++
  "decreases\n" ++
  "pure func extractBitU32(b, j uint8) (bit uint8)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 16\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 16\n" ++
  "decreases\n" ++
  "pure func unpack4PairPacked(b uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 1024\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 1024\n" ++
  "decreases\n" ++
  "pure func unpack10PairLo(b0, b1, b2 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 1024\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 1024\n" ++
  "decreases\n" ++
  "pure func unpack10PairHi(b2, b3, b4 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 2048\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 2048\n" ++
  "decreases\n" ++
  "pure func unpack11Pair0(b0, b1, b2 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 2048\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 2048\n" ++
  "decreases\n" ++
  "pure func unpack11Pair1(b2, b3, b4, b5 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 2048\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 2048\n" ++
  "decreases\n" ++
  "pure func unpack11Pair2(b5, b6, b7, b8 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 2048\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 2048\n" ++
  "decreases\n" ++
  "pure func unpack11Pair3(b8, b9, b10 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 32\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 32\n" ++
  "decreases\n" ++
  "pure func unpack5Pair0(b0, b1 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 32\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 32\n" ++
  "decreases\n" ++
  "pure func unpack5Pair1(b1, b2 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 32\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 32\n" ++
  "decreases\n" ++
  "pure func unpack5Pair2(b2, b3 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 32\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 32\n" ++
  "decreases\n" ++
  "pure func unpack5Pair3(b3, b4 uint8) (packed uint16)\n"

def mldsaPackGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/ExportBitopsRoot.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv_root_bitops.yml.\n" ++
  "package mldsa\n\n" ++
  "ensures bit == 0 || bit == 1\n" ++
  "decreases\n" ++
  "pure func lowBitU64(x uint64) (bit uint64)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 16\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 16\n" ++
  "decreases\n" ++
  "pure func unpackNibblesPacked(b uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 1024\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 1024\n" ++
  "decreases\n" ++
  "pure func unpackT1PairLo(b0, b1, b2 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 1024\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 1024\n" ++
  "decreases\n" ++
  "pure func unpackT1PairHi(b2, b3, b4 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 8192\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 8192\n" ++
  "decreases\n" ++
  "pure func unpack13Pair0(b0, b1, b2, b3 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 8192\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 8192\n" ++
  "decreases\n" ++
  "pure func unpack13Pair1(b3, b4, b5, b6 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 8192\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 8192\n" ++
  "decreases\n" ++
  "pure func unpack13Pair2(b6, b7, b8, b9 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 65536 && packed % 65536 < 8192\n" ++
  "ensures 0 <= packed / 65536 && packed / 65536 < 8192\n" ++
  "decreases\n" ++
  "pure func unpack13Pair3(b9, b10, b11, b12 uint8) (packed uint32)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 8\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 8\n" ++
  "decreases\n" ++
  "pure func unpackEta2Pair0(b0 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 8\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 8\n" ++
  "decreases\n" ++
  "pure func unpackEta2Pair1(b0, b1 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 8\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 8\n" ++
  "decreases\n" ++
  "pure func unpackEta2Pair2(b1, b2 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= packed % 256 && packed % 256 < 8\n" ++
  "ensures 0 <= packed / 256 && packed / 256 < 8\n" ++
  "decreases\n" ++
  "pure func unpackEta2Pair3(b2 uint8) (packed uint16)\n\n" ++
  "ensures 0 <= val && val < 262144\n" ++
  "decreases\n" ++
  "pure func unpackZ18Lane0(b0, b1, b2 uint8) (val uint32)\n\n" ++
  "ensures 0 <= val && val < 262144\n" ++
  "decreases\n" ++
  "pure func unpackZ18Lane1(b2, b3, b4 uint8) (val uint32)\n\n" ++
  "ensures 0 <= val && val < 262144\n" ++
  "decreases\n" ++
  "pure func unpackZ18Lane2(b4, b5, b6 uint8) (val uint32)\n\n" ++
  "ensures 0 <= val && val < 262144\n" ++
  "decreases\n" ++
  "pure func unpackZ18Lane3(b6, b7, b8 uint8) (val uint32)\n\n" ++
  "ensures 0 <= val && val < 1048576\n" ++
  "decreases\n" ++
  "pure func unpackZ20Lane0(b0, b1, b2 uint8) (val uint32)\n\n" ++
  "ensures 0 <= val && val < 1048576\n" ++
  "decreases\n" ++
  "pure func unpackZ20Lane1(b2, b3, b4 uint8) (val uint32)\n"

def checkBitopsRootExportConsistency : Bool :=
  let smtDefs : List String := [
    "spec_subtle_is_zero_u8", "spec_subtle_is_nonzero_u8",
    "spec_subtle_is_nonzero_u32", "spec_subtle_is_nonzero_u64",
    "spec_subtle_select_mask_u8", "spec_subtle_select_mask_u16",
    "spec_subtle_select_mask_u32", "spec_subtle_select_u8",
    "spec_subtle_select_u16", "spec_subtle_select_i16",
    "spec_subtle_select_i32", "spec_subtle_eq_mask_u8",
    "spec_subtle_eq_mask_u16", "spec_subtle_to_i16",
    "spec_subtle_to_i8",
    "spec_mlkem_extract_bit", "spec_mlkem_unpack4_pair_packed",
    "spec_mlkem_unpack10_pair_lo", "spec_mlkem_unpack10_pair_hi",
    "spec_mlkem_unpack11_pair0", "spec_mlkem_unpack11_pair1",
    "spec_mlkem_unpack11_pair2", "spec_mlkem_unpack11_pair3",
    "spec_mlkem_unpack5_pair0", "spec_mlkem_unpack5_pair1",
    "spec_mlkem_unpack5_pair2", "spec_mlkem_unpack5_pair3",
    "spec_mldsa_low_bit_u64", "spec_mldsa_unpack_nibbles_packed",
    "spec_mldsa_unpack_t1_pair_lo", "spec_mldsa_unpack_t1_pair_hi",
    "spec_mldsa_unpack13_pair0", "spec_mldsa_unpack13_pair1",
    "spec_mldsa_unpack13_pair2", "spec_mldsa_unpack13_pair3",
    "spec_mldsa_unpack_eta2_pair0", "spec_mldsa_unpack_eta2_pair1",
    "spec_mldsa_unpack_eta2_pair2", "spec_mldsa_unpack_eta2_pair3",
    "spec_mldsa_unpack_z18_lane0", "spec_mldsa_unpack_z18_lane1",
    "spec_mldsa_unpack_z18_lane2", "spec_mldsa_unpack_z18_lane3",
    "spec_mldsa_unpack_z20_lane0", "spec_mldsa_unpack_z20_lane1"
  ]
  let subtleStubs : List String := [
    "IsZeroU8", "IsNonZeroU8", "IsNonZeroU32", "IsNonZeroU64",
    "SelectMaskU8", "SelectMaskU16", "SelectMaskU32",
    "SelectU8", "SelectU16", "SelectI16", "SelectI32",
    "EqMaskU8", "EqMaskU16", "ToI16", "ToI8"
  ]
  let mlkemStubs : List String := [
    "extractBitU32", "unpack4PairPacked", "unpack10PairLo", "unpack10PairHi",
    "unpack11Pair0", "unpack11Pair1", "unpack11Pair2", "unpack11Pair3",
    "unpack5Pair0", "unpack5Pair1", "unpack5Pair2", "unpack5Pair3"
  ]
  let mldsaStubs : List String := [
    "lowBitU64", "unpackNibblesPacked", "unpackT1PairLo", "unpackT1PairHi",
    "unpack13Pair0", "unpack13Pair1", "unpack13Pair2", "unpack13Pair3",
    "unpackEta2Pair0", "unpackEta2Pair1", "unpackEta2Pair2", "unpackEta2Pair3",
    "unpackZ18Lane0", "unpackZ18Lane1", "unpackZ18Lane2", "unpackZ18Lane3",
    "unpackZ20Lane0", "unpackZ20Lane1"
  ]
  smtDefs.all (containsSubstr rootBitopsSMTLib) &&
  subtleStubs.all (containsSubstr subtleextScalarGobraStubs) &&
  mlkemStubs.all (containsSubstr mlkemBitpackGobraStubs) &&
  mldsaStubs.all (containsSubstr mldsaPackGobraStubs)

end Spec.ExportBitopsRoot
