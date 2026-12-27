import Std.Tactic.BVDecide

namespace Spec.X448

-- =============================================================================
-- 1. Constant-time conditional swap on a 64-bit Goldilocks field limb
-- =============================================================================

def x448CSwapStep (a b swap : BitVec 64) : BitVec 64 :=
  let mask := BitVec.ofNat 64 0 - (swap &&& BitVec.ofNat 64 1)
  a ^^^ ((a ^^^ b) &&& mask)

theorem x448CSwapStep_zero (a b : BitVec 64) :
    x448CSwapStep a b (BitVec.ofNat 64 0) = a := by
  simp only [x448CSwapStep]
  bv_decide

#print axioms x448CSwapStep_zero

theorem x448CSwapStep_one (a b : BitVec 64) :
    x448CSwapStep a b (BitVec.ofNat 64 1) = b := by
  simp only [x448CSwapStep]
  bv_decide

#print axioms x448CSwapStep_one

theorem x448CSwapStep_involution (a b swap : BitVec 64)
    (hs : BitVec.ule swap (BitVec.ofNat 64 1) = true) :
    x448CSwapStep (x448CSwapStep a b swap) (x448CSwapStep b a swap) swap = a := by
  simp only [x448CSwapStep]
  bv_decide

#print axioms x448CSwapStep_involution

-- =============================================================================
-- 2. RFC 7748 scalar clamping (byte 0 clears bits 0..1; byte 55 sets bit 7)
-- =============================================================================

def x448ClampLow (b0 : BitVec 8) : BitVec 8 :=
  b0 &&& BitVec.ofNat 8 0xFC

def x448ClampHigh (b55 : BitVec 8) : BitVec 8 :=
  b55 ||| BitVec.ofNat 8 0x80

theorem x448ClampLow_spec (b0 : BitVec 8) :
    (x448ClampLow b0 &&& BitVec.ofNat 8 0x03) = BitVec.ofNat 8 0 ∧
      x448ClampLow (x448ClampLow b0) = x448ClampLow b0 := by
  simp only [x448ClampLow]
  bv_decide

#print axioms x448ClampLow_spec

theorem x448ClampHigh_spec (b55 : BitVec 8) :
    (x448ClampHigh b55 &&& BitVec.ofNat 8 0x80) = BitVec.ofNat 8 0x80 ∧
      x448ClampHigh (x448ClampHigh b55) = x448ClampHigh b55 := by
  simp only [x448ClampHigh]
  bv_decide

#print axioms x448ClampHigh_spec

-- =============================================================================
-- 3. Constant-time all-zero shared secret rejection bitmask (RFC 7748 Sec. 6.2)
-- =============================================================================

def x448ByteNonZeroMask (acc : BitVec 8) : BitVec 8 :=
  (acc ||| (BitVec.ofNat 8 0 - acc)) >>> 7

private theorem bv8_or_zero_iff (x y : BitVec 8) :
    (x ||| y) = BitVec.ofNat 8 0 ↔ x = BitVec.ofNat 8 0 ∧ y = BitVec.ofNat 8 0 := by
  bv_decide

theorem x448ByteNonZeroMask_zero_iff (acc : BitVec 8) :
    x448ByteNonZeroMask acc = BitVec.ofNat 8 0 ↔ acc = BitVec.ofNat 8 0 := by
  simp only [x448ByteNonZeroMask]
  bv_decide

#print axioms x448ByteNonZeroMask_zero_iff

def x448OrFoldPrefix (b : Nat → BitVec 8) : Nat → BitVec 8
  | 0 => BitVec.ofNat 8 0
  | k + 1 => x448OrFoldPrefix b k ||| b k

private theorem x448OrFoldPrefix_zero_iff (b : Nat → BitVec 8) :
    ∀ (n : Nat), x448OrFoldPrefix b n = BitVec.ofNat 8 0 ↔
      ∀ (i : Nat), i < n → b i = BitVec.ofNat 8 0
  | 0 => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | k + 1 => by
    rw [x448OrFoldPrefix, bv8_or_zero_iff, x448OrFoldPrefix_zero_iff b k]
    constructor
    · intro ⟨hk, hlast⟩ i hi
      by_cases h : i < k
      · exact hk i h
      · have heq : i = k := by omega
        rw [heq]
        exact hlast
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

def x448AllZeroMask (b : Nat → BitVec 8) : BitVec 8 :=
  x448ByteNonZeroMask (x448OrFoldPrefix b 56)

theorem x448AllZeroMask_zero_iff (b : Nat → BitVec 8) :
    x448AllZeroMask b = BitVec.ofNat 8 0 ↔ ∀ (i : Nat), i < 56 → b i = BitVec.ofNat 8 0 := by
  unfold x448AllZeroMask
  rw [x448ByteNonZeroMask_zero_iff, x448OrFoldPrefix_zero_iff]

#print axioms x448AllZeroMask_zero_iff

-- =============================================================================
-- 4. Radix-2^56 limb addition and subtraction overflow freedom (< 2^56 inputs)
-- =============================================================================

def x448TwoP : BitVec 64 := BitVec.ofNat 64 0x01fffffffffffffe

def x448FeAddLimb (a b : BitVec 64) : BitVec 64 := a + b

def x448FeSubLimb (a b : BitVec 64) : BitVec 64 := (a + x448TwoP) - b

theorem x448FeAddLimb_no_overflow (a b : BitVec 64)
    (ha : BitVec.ult a (BitVec.ofNat 64 0x0100000000000000) = true)
    (hb : BitVec.ult b (BitVec.ofNat 64 0x0100000000000000) = true) :
    (x448FeAddLimb a b).zeroExtend 128 = a.zeroExtend 128 + b.zeroExtend 128 ∧
      BitVec.ult (x448FeAddLimb a b) (BitVec.ofNat 64 0x0200000000000000) = true := by
  simp only [x448FeAddLimb]
  bv_decide

#print axioms x448FeAddLimb_no_overflow

theorem x448FeSubLimb_no_overflow (a b : BitVec 64)
    (ha : BitVec.ult a (BitVec.ofNat 64 0x0100000000000000) = true)
    (hb : BitVec.ult b (BitVec.ofNat 64 0x0100000000000000) = true) :
    (x448FeSubLimb a b).zeroExtend 128 + b.zeroExtend 128 =
      a.zeroExtend 128 + x448TwoP.zeroExtend 128 ∧
      BitVec.ult (x448FeSubLimb a b) (BitVec.ofNat 64 0x0300000000000000) = true := by
  simp only [x448FeSubLimb, x448TwoP]
  bv_decide

#print axioms x448FeSubLimb_no_overflow

-- =============================================================================
-- 5. Goldilocks field p = 2^448 - 2^224 - 1 radix-2^56 arithmetic
-- =============================================================================

def x448Base56 : Int := (2 : Int) ^ 56
def x448Phi : Int := x448Base56 * x448Base56 * x448Base56 * x448Base56
def x448P : Int := x448Phi * x448Phi - x448Phi - 1
def x448A24 : Int := 39081
def x448A : Int := 156326

def evalFe8 (a : Fin 8 → Int) : Int :=
  a 0
  + a 1 * x448Base56
  + a 2 * x448Base56 ^ 2
  + a 3 * x448Base56 ^ 3
  + x448Phi * (a 4 + a 5 * x448Base56 + a 6 * x448Base56 ^ 2 + a 7 * x448Base56 ^ 3)

private def eval15Fe (c : Fin 15 → Int) : Int :=
  c 0
  + c 1 * x448Base56
  + c 2 * x448Base56 ^ 2
  + c 3 * x448Base56 ^ 3
  + x448Phi * (c 4 + c 5 * x448Base56 + c 6 * x448Base56 ^ 2 + c 7 * x448Base56 ^ 3)
  + (x448Phi * x448Phi) * (c 8 + c 9 * x448Base56 + c 10 * x448Base56 ^ 2 + c 11 * x448Base56 ^ 3)
  + (x448Phi * (x448Phi * x448Phi)) * (c 12 + c 13 * x448Base56 + c 14 * x448Base56 ^ 2)

-- Exact 15-limb schoolbook product matching X448FeMulPureGo (internal/kernels/x448_ops.go).
def feSchoolbook15 (a b : Fin 8 → Int) : Fin 15 → Int
  | ⟨0, _⟩ => a 0 * b 0
  | ⟨1, _⟩ => a 0 * b 1 + a 1 * b 0
  | ⟨2, _⟩ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  | ⟨3, _⟩ => a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  | ⟨4, _⟩ => a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0
  | ⟨5, _⟩ => a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 + a 5 * b 0
  | ⟨6, _⟩ => a 0 * b 6 + a 1 * b 5 + a 2 * b 4 + a 3 * b 3 + a 4 * b 2 + a 5 * b 1 + a 6 * b 0
  | ⟨7, _⟩ => a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4 + a 4 * b 3 + a 5 * b 2 + a 6 * b 1 + a 7 * b 0
  | ⟨8, _⟩ => a 1 * b 7 + a 2 * b 6 + a 3 * b 5 + a 4 * b 4 + a 5 * b 3 + a 6 * b 2 + a 7 * b 1
  | ⟨9, _⟩ => a 2 * b 7 + a 3 * b 6 + a 4 * b 5 + a 5 * b 4 + a 6 * b 3 + a 7 * b 2
  | ⟨10, _⟩ => a 3 * b 7 + a 4 * b 6 + a 5 * b 5 + a 6 * b 4 + a 7 * b 3
  | ⟨11, _⟩ => a 4 * b 7 + a 5 * b 6 + a 6 * b 5 + a 7 * b 4
  | ⟨12, _⟩ => a 5 * b 7 + a 6 * b 6 + a 7 * b 5
  | ⟨13, _⟩ => a 6 * b 7 + a 7 * b 6
  | ⟨14, _⟩ => a 7 * b 7

-- Exact Goldilocks reduction folding (2^448 == 2^224 + 1, 2^672 == 2*2^224 + 1 mod p)
-- matching X448FeMulPureGo (internal/kernels/x448_ops.go).
def feFold15 (c : Fin 15 → Int) : Fin 8 → Int
  | ⟨0, _⟩ => c 0 + c 8 + c 12
  | ⟨1, _⟩ => c 1 + c 9 + c 13
  | ⟨2, _⟩ => c 2 + c 10 + c 14
  | ⟨3, _⟩ => c 3 + c 11
  | ⟨4, _⟩ => c 4 + c 8 + 2 * c 12
  | ⟨5, _⟩ => c 5 + c 9 + 2 * c 13
  | ⟨6, _⟩ => c 6 + c 10 + 2 * c 14
  | ⟨7, _⟩ => c 7 + c 11

def feMulSpec (a b : Fin 8 → Int) : Fin 8 → Int :=
  feFold15 (feSchoolbook15 a b)

def feSqrSpec (a : Fin 8 → Int) : Fin 8 → Int :=
  feMulSpec a a

-- Exact single radix-2^56 carry propagation pass with Goldilocks top-carry wrap
-- matching X448CarryWeak and X448FeMulPureGo (internal/kernels/x448_ops.go).
def feCarryPassSpec (a : Fin 8 → Int) : Fin 8 → Int :=
  let v0 := a 0
  let r0 := v0 % x448Base56
  let c0 := v0 / x448Base56
  let v1 := a 1 + c0
  let r1 := v1 % x448Base56
  let c1 := v1 / x448Base56
  let v2 := a 2 + c1
  let r2 := v2 % x448Base56
  let c2 := v2 / x448Base56
  let v3 := a 3 + c2
  let r3 := v3 % x448Base56
  let c3 := v3 / x448Base56
  let v4 := a 4 + c3
  let r4 := v4 % x448Base56
  let c4 := v4 / x448Base56
  let v5 := a 5 + c4
  let r5 := v5 % x448Base56
  let c5 := v5 / x448Base56
  let v6 := a 6 + c5
  let r6 := v6 % x448Base56
  let c6 := v6 / x448Base56
  let v7 := a 7 + c6
  let r7 := v7 % x448Base56
  let c7 := v7 / x448Base56
  fun
    | ⟨0, _⟩ => r0 + c7
    | ⟨1, _⟩ => r1
    | ⟨2, _⟩ => r2
    | ⟨3, _⟩ => r3
    | ⟨4, _⟩ => r4 + c7
    | ⟨5, _⟩ => r5
    | ⟨6, _⟩ => r6
    | ⟨7, _⟩ => r7

def feAddSpec (a b : Fin 8 → Int) : Fin 8 → Int :=
  fun i => a i + b i

-- Exact 2*p-biased limbwise subtraction matching feSub in x448/field.go.
def feSubSpec (a b : Fin 8 → Int) : Fin 8 → Int :=
  let twoP := 2 * (x448Base56 - 1)
  let twoP4 := 2 * (x448Base56 - 2)
  fun
    | ⟨0, _⟩ => a 0 + twoP - b 0
    | ⟨1, _⟩ => a 1 + twoP - b 1
    | ⟨2, _⟩ => a 2 + twoP - b 2
    | ⟨3, _⟩ => a 3 + twoP - b 3
    | ⟨4, _⟩ => a 4 + twoP4 - b 4
    | ⟨5, _⟩ => a 5 + twoP - b 5
    | ⟨6, _⟩ => a 6 + twoP - b 6
    | ⟨7, _⟩ => a 7 + twoP - b 7

-- Exact scalar multiplication by a24 = 39081 matching feMulA24 in x448/field.go.
def feMulA24Spec (a : Fin 8 → Int) : Fin 8 → Int :=
  feCarryPassSpec (fun i => a i * x448A24)

private theorem int_pow_add (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero, Int.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem x448Goldilocks_identities :
    x448Phi = (2 : Int) ^ 224 ∧
      x448Phi * x448Phi = x448P + (x448Phi + 1) ∧
      x448Phi * (x448Phi * x448Phi) = x448P * (x448Phi + 1) + (2 * x448Phi + 1) ∧
      x448A = 4 * x448A24 + 2 := by
  have hphi : x448Phi = (2 : Int) ^ 224 := by
    simp only [x448Phi, x448Base56]
    rw [← int_pow_add, ← int_pow_add, ← int_pow_add]
  have hphi2 : x448Phi * x448Phi = x448P + (x448Phi + 1) := by
    simp only [x448P]
    omega
  refine ⟨hphi, hphi2, ?_, by decide⟩
  rw [hphi2]
  have hmul : x448Phi * (x448P + (x448Phi + 1)) =
      x448Phi * x448P + x448Phi * x448Phi + x448Phi := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.add_assoc]
  rw [hmul, hphi2]
  have hrhs : x448P * (x448Phi + 1) = x448Phi * x448P + x448P := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm x448P x448Phi]
  rw [hrhs]
  omega

#print axioms x448Goldilocks_identities

theorem x448EvalFe8_radix56 (a : Fin 8 → Int) :
    evalFe8 a =
      a 0 + a 1 * x448Base56 + a 2 * x448Base56 ^ 2 + a 3 * x448Base56 ^ 3
      + a 4 * x448Base56 ^ 4 + a 5 * x448Base56 ^ 5 + a 6 * x448Base56 ^ 6 + a 7 * x448Base56 ^ 7 := by
  have hp4 : x448Phi = x448Base56 ^ 4 := by
    simp only [x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hp5 : x448Phi * x448Base56 = x448Base56 ^ 5 := by
    rw [hp4, ← Int.pow_succ]
  have hp6 : x448Phi * x448Base56 ^ 2 = x448Base56 ^ 6 := by
    rw [hp4, ← int_pow_add]
  have hp7 : x448Phi * x448Base56 ^ 3 = x448Base56 ^ 7 := by
    rw [hp4, ← int_pow_add]
  simp only [evalFe8, Int.mul_add]
  have t4 : x448Phi * a 4 = a 4 * x448Base56 ^ 4 := by rw [Int.mul_comm, hp4]
  have t5 : x448Phi * (a 5 * x448Base56) = a 5 * x448Base56 ^ 5 := by
    rw [← hp5]; ac_rfl
  have t6 : x448Phi * (a 6 * x448Base56 ^ 2) = a 6 * x448Base56 ^ 6 := by
    rw [← hp6]; ac_rfl
  have t7 : x448Phi * (a 7 * x448Base56 ^ 3) = a 7 * x448Base56 ^ 7 := by
    rw [← hp7]; ac_rfl
  rw [t4, t5, t6, t7]
  omega

#print axioms x448EvalFe8_radix56

private theorem x448_mul4x4_poly (B : Int) (u0 u1 u2 u3 v0 v1 v2 v3 : Int) :
    (u0 + u1 * B + u2 * (B * B) + u3 * (B * (B * B))) *
      (v0 + v1 * B + v2 * (B * B) + v3 * (B * (B * B))) =
    (u0 * v0)
    + (u0 * v1 + u1 * v0) * B
    + (u0 * v2 + u1 * v1 + u2 * v0) * (B * B)
    + (u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0) * (B * (B * B))
    + (B * B * B * B) * (
        (u1 * v3 + u2 * v2 + u3 * v1)
        + (u2 * v3 + u3 * v2) * B
        + (u3 * v3) * (B * B)) := by
  let P := B * B * B * B
  have t01 : u0 * (v1 * B) = (u0 * v1) * B := by ac_rfl
  have t02 : u0 * (v2 * (B * B)) = (u0 * v2) * (B * B) := by ac_rfl
  have t03 : u0 * (v3 * (B * (B * B))) = (u0 * v3) * (B * (B * B)) := by ac_rfl
  have t10 : (u1 * B) * v0 = (u1 * v0) * B := by ac_rfl
  have t11 : (u1 * B) * (v1 * B) = (u1 * v1) * (B * B) := by ac_rfl
  have t12 : (u1 * B) * (v2 * (B * B)) = (u1 * v2) * (B * (B * B)) := by ac_rfl
  have t13 : (u1 * B) * (v3 * (B * (B * B))) = P * (u1 * v3) := by dsimp only [P]; ac_rfl
  have t20 : (u2 * (B * B)) * v0 = (u2 * v0) * (B * B) := by ac_rfl
  have t21 : (u2 * (B * B)) * (v1 * B) = (u2 * v1) * (B * (B * B)) := by ac_rfl
  have t22 : (u2 * (B * B)) * (v2 * (B * B)) = P * (u2 * v2) := by dsimp only [P]; ac_rfl
  have t23 : (u2 * (B * B)) * (v3 * (B * (B * B))) = P * ((u2 * v3) * B) := by dsimp only [P]; ac_rfl
  have t30 : (u3 * (B * (B * B))) * v0 = (u3 * v0) * (B * (B * B)) := by ac_rfl
  have t31 : (u3 * (B * (B * B))) * (v1 * B) = P * (u3 * v1) := by dsimp only [P]; ac_rfl
  have t32 : (u3 * (B * (B * B))) * (v2 * (B * B)) = P * ((u3 * v2) * B) := by dsimp only [P]; ac_rfl
  have t33 : (u3 * (B * (B * B))) * (v3 * (B * (B * B))) = P * ((u3 * v3) * (B * B)) := by dsimp only [P]; ac_rfl
  change _ = u0 * v0 + (u0 * v1 + u1 * v0) * B + (u0 * v2 + u1 * v1 + u2 * v0) * (B * B) +
      (u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0) * (B * (B * B)) +
      P * ((u1 * v3 + u2 * v2 + u3 * v1) + (u2 * v3 + u3 * v2) * B + (u3 * v3) * (B * B))
  simp only [Int.add_mul, Int.mul_add]
  rw [t01, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33]
  omega

private theorem x448_mul8x8_poly (B P : Int) (hP : B * B * B * B = P) (a b : Fin 8 → Int) :
    let c := feSchoolbook15 a b
    let B2 := B * B
    let B3 := B * (B * B)
    (c 0 + c 1 * B + c 2 * B2 + c 3 * B3) +
      P * (c 4 + c 5 * B + c 6 * B2 + c 7 * B3) +
      (P * P) * (c 8 + c 9 * B + c 10 * B2 + c 11 * B3) +
      (P * (P * P)) * (c 12 + c 13 * B + c 14 * B2) =
    (a 0 + a 1 * B + a 2 * B2 + a 3 * B3 + P * (a 4 + a 5 * B + a 6 * B2 + a 7 * B3)) *
    (b 0 + b 1 * B + b 2 * B2 + b 3 * B3 + P * (b 4 + b 5 * B + b 6 * B2 + b 7 * B3)) := by
  let B2 := B * B
  let B3 := B * (B * B)
  let A0 := a 0 + a 1 * B + a 2 * B2 + a 3 * B3
  let A1 := a 4 + a 5 * B + a 6 * B2 + a 7 * B3
  let B0 := b 0 + b 1 * B + b 2 * B2 + b 3 * B3
  let B1 := b 4 + b 5 * B + b 6 * B2 + b 7 * B3
  let L00 := a 0 * b 0 + (a 0 * b 1 + a 1 * b 0) * B +
    (a 0 * b 2 + a 1 * b 1 + a 2 * b 0) * B2 + (a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0) * B3
  let H00 := a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + (a 2 * b 3 + a 3 * b 2) * B + a 3 * b 3 * B2
  let L01 := a 0 * b 4 + (a 0 * b 5 + a 1 * b 4) * B +
    (a 0 * b 6 + a 1 * b 5 + a 2 * b 4) * B2 + (a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4) * B3
  let H01 := a 1 * b 7 + a 2 * b 6 + a 3 * b 5 + (a 2 * b 7 + a 3 * b 6) * B + a 3 * b 7 * B2
  let L10 := a 4 * b 0 + (a 4 * b 1 + a 5 * b 0) * B +
    (a 4 * b 2 + a 5 * b 1 + a 6 * b 0) * B2 + (a 4 * b 3 + a 5 * b 2 + a 6 * b 1 + a 7 * b 0) * B3
  let H10 := a 5 * b 3 + a 6 * b 2 + a 7 * b 1 + (a 6 * b 3 + a 7 * b 2) * B + a 7 * b 3 * B2
  let L11 := a 4 * b 4 + (a 4 * b 5 + a 5 * b 4) * B +
    (a 4 * b 6 + a 5 * b 5 + a 6 * b 4) * B2 + (a 4 * b 7 + a 5 * b 6 + a 6 * b 5 + a 7 * b 4) * B3
  let H11 := a 5 * b 7 + a 6 * b 6 + a 7 * b 5 + (a 6 * b 7 + a 7 * b 6) * B + a 7 * b 7 * B2
  have h00 : A0 * B0 = L00 + P * H00 := by
    have h := x448_mul4x4_poly B (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3)
    rw [hP] at h; exact h
  have h01 : A0 * B1 = L01 + P * H01 := by
    have h := x448_mul4x4_poly B (a 0) (a 1) (a 2) (a 3) (b 4) (b 5) (b 6) (b 7)
    rw [hP] at h; exact h
  have h10 : A1 * B0 = L10 + P * H10 := by
    have h := x448_mul4x4_poly B (a 4) (a 5) (a 6) (a 7) (b 0) (b 1) (b 2) (b 3)
    rw [hP] at h; exact h
  have h11 : A1 * B1 = L11 + P * H11 := by
    have h := x448_mul4x4_poly B (a 4) (a 5) (a 6) (a 7) (b 4) (b 5) (b 6) (b 7)
    rw [hP] at h; exact h
  have hSplit : (A0 + P * A1) * (B0 + P * B1) =
      L00 + P * (H00 + L01 + L10) + (P * P) * (H01 + H10 + L11) + (P * (P * P)) * H11 := by
    rw [Int.add_mul A0 (P * A1) (B0 + P * B1), Int.mul_add A0 B0 (P * B1),
      Int.mul_add (P * A1) B0 (P * B1)]
    have m1 : A0 * (P * B1) = P * (A0 * B1) := by ac_rfl
    have m2 : (P * A1) * B0 = P * (A1 * B0) := by ac_rfl
    have m3 : (P * A1) * (P * B1) = (P * P) * (A1 * B1) := by ac_rfl
    rw [m1, m2, m3, h00, h01, h10, h11]
    have d1 : P * (L01 + P * H01) = P * L01 + (P * P) * H01 := by
      rw [Int.mul_add P, ← Int.mul_assoc P P]
    have d2 : P * (L10 + P * H10) = P * L10 + (P * P) * H10 := by
      rw [Int.mul_add P, ← Int.mul_assoc P P]
    have d3 : (P * P) * (L11 + P * H11) = (P * P) * L11 + (P * (P * P)) * H11 := by
      rw [Int.mul_add (P * P)]; congr 1; ac_rfl
    rw [d1, d2, d3, Int.mul_add P (H00 + L01) L10, Int.mul_add P H00 L01,
      Int.mul_add (P * P) (H01 + H10) L11, Int.mul_add (P * P) H01 H10]
    omega
  have hL0 : feSchoolbook15 a b 0 + feSchoolbook15 a b 1 * B +
      feSchoolbook15 a b 2 * B2 + feSchoolbook15 a b 3 * B3 = L00 := rfl
  have hL1 : feSchoolbook15 a b 4 + feSchoolbook15 a b 5 * B +
      feSchoolbook15 a b 6 * B2 + feSchoolbook15 a b 7 * B3 = H00 + L01 + L10 := by
    dsimp only [feSchoolbook15, H00, L01, L10]
    have c4 : a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0 =
        (a 1 * b 3 + a 2 * b 2 + a 3 * b 1) + a 0 * b 4 + a 4 * b 0 := by omega
    have c5 : a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 + a 5 * b 0 =
        (a 2 * b 3 + a 3 * b 2) + (a 0 * b 5 + a 1 * b 4) + (a 4 * b 1 + a 5 * b 0) := by omega
    have c6 : a 0 * b 6 + a 1 * b 5 + a 2 * b 4 + a 3 * b 3 + a 4 * b 2 + a 5 * b 1 + a 6 * b 0 =
        a 3 * b 3 + (a 0 * b 6 + a 1 * b 5 + a 2 * b 4) + (a 4 * b 2 + a 5 * b 1 + a 6 * b 0) := by omega
    have c7 : a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4 + a 4 * b 3 + a 5 * b 2 + a 6 * b 1 + a 7 * b 0 =
        (a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4) + (a 4 * b 3 + a 5 * b 2 + a 6 * b 1 + a 7 * b 0) := by omega
    rw [c4, c5, c6, c7]
    simp only [Int.add_mul]
    omega
  have hL2 : feSchoolbook15 a b 8 + feSchoolbook15 a b 9 * B +
      feSchoolbook15 a b 10 * B2 + feSchoolbook15 a b 11 * B3 = H01 + H10 + L11 := by
    dsimp only [feSchoolbook15, H01, H10, L11]
    have c8 : a 1 * b 7 + a 2 * b 6 + a 3 * b 5 + a 4 * b 4 + a 5 * b 3 + a 6 * b 2 + a 7 * b 1 =
        (a 1 * b 7 + a 2 * b 6 + a 3 * b 5) + (a 5 * b 3 + a 6 * b 2 + a 7 * b 1) + a 4 * b 4 := by omega
    have c9 : a 2 * b 7 + a 3 * b 6 + a 4 * b 5 + a 5 * b 4 + a 6 * b 3 + a 7 * b 2 =
        (a 2 * b 7 + a 3 * b 6) + (a 6 * b 3 + a 7 * b 2) + (a 4 * b 5 + a 5 * b 4) := by omega
    have c10 : a 3 * b 7 + a 4 * b 6 + a 5 * b 5 + a 6 * b 4 + a 7 * b 3 =
        a 3 * b 7 + a 7 * b 3 + (a 4 * b 6 + a 5 * b 5 + a 6 * b 4) := by omega
    rw [c8, c9, c10]
    simp only [Int.add_mul]
    omega
  have hL3 : feSchoolbook15 a b 12 + feSchoolbook15 a b 13 * B +
      feSchoolbook15 a b 14 * B2 = H11 := rfl
  change (feSchoolbook15 a b 0 + feSchoolbook15 a b 1 * B +
      feSchoolbook15 a b 2 * B2 + feSchoolbook15 a b 3 * B3) +
      P * (feSchoolbook15 a b 4 + feSchoolbook15 a b 5 * B +
        feSchoolbook15 a b 6 * B2 + feSchoolbook15 a b 7 * B3) +
      (P * P) * (feSchoolbook15 a b 8 + feSchoolbook15 a b 9 * B +
        feSchoolbook15 a b 10 * B2 + feSchoolbook15 a b 11 * B3) +
      (P * (P * P)) * (feSchoolbook15 a b 12 + feSchoolbook15 a b 13 * B +
        feSchoolbook15 a b 14 * B2) = (A0 + P * A1) * (B0 + P * B1)
  rw [hSplit, hL0, hL1, hL2, hL3]

private theorem x448Schoolbook_eval_eq (a b : Fin 8 → Int) :
    eval15Fe (feSchoolbook15 a b) = evalFe8 a * evalFe8 b := by
  have hB2 : x448Base56 ^ 2 = x448Base56 * x448Base56 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hB3 : x448Base56 ^ 3 = x448Base56 * (x448Base56 * x448Base56) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
  dsimp only [eval15Fe, evalFe8]
  rw [hB2, hB3]
  exact x448_mul8x8_poly x448Base56 x448Phi rfl a b

private theorem x448Fold15_mod_p (c : Fin 15 → Int) :
    eval15Fe c % x448P = evalFe8 (feFold15 c) % x448P := by
  let H2 := c 8 + c 9 * x448Base56 + c 10 * x448Base56 ^ 2 + c 11 * x448Base56 ^ 3
  let H3 := c 12 + c 13 * x448Base56 + c 14 * x448Base56 ^ 2
  have h2 := x448Goldilocks_identities.2.1
  have h3 := x448Goldilocks_identities.2.2.1
  have hDiff : eval15Fe c - evalFe8 (feFold15 c) = x448P * (H2 + (x448Phi + 1) * H3) := by
    dsimp only [eval15Fe, evalFe8, feFold15, H2, H3]
    rw [h3, h2]
    have h2r : ∀ (x : Int), x448Phi * (2 * x) = 2 * (x448Phi * x) := by
      intro x
      rw [← Int.mul_assoc, Int.mul_comm x448Phi 2, Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc]
    simp only [h2r]
    omega
  have hEq : eval15Fe c = evalFe8 (feFold15 c) + x448P * (H2 + (x448Phi + 1) * H3) := by omega
  rw [hEq, Int.add_mul_emod_self_left]

theorem x448FeMulSpec_mod_p (a b : Fin 8 → Int) :
    evalFe8 (feMulSpec a b) % x448P = (evalFe8 a * evalFe8 b) % x448P := by
  unfold feMulSpec
  rw [← x448Fold15_mod_p, x448Schoolbook_eval_eq]

#print axioms x448FeMulSpec_mod_p

theorem x448FeSqrSpec_mod_p (a : Fin 8 → Int) :
    evalFe8 (feSqrSpec a) % x448P = (evalFe8 a * evalFe8 a) % x448P :=
  x448FeMulSpec_mod_p a a

#print axioms x448FeSqrSpec_mod_p

theorem x448CarryPassSpec_mod_p (a : Fin 8 → Int) :
    evalFe8 (feCarryPassSpec a) % x448P = evalFe8 a % x448P := by
  let B := x448Base56
  let P := x448Phi
  have hB2 : x448Base56 ^ 2 = B * B := by decide
  have hB3 : x448Base56 ^ 3 = B * (B * B) := by decide
  have hPB : B * (B * (B * B)) = P := by
    dsimp only [P, B, x448Phi]
    rw [Int.mul_assoc, Int.mul_assoc]
  have hdiv : ∀ x : Int, x % B + (x / B) * B = x := by
    intro x
    have h := Int.ediv_add_emod x B
    rw [Int.mul_comm B (x / B)] at h
    omega
  let v0 := a 0
  let r0 := v0 % B; let c0 := v0 / B
  let v1 := a 1 + c0
  let r1 := v1 % B; let c1 := v1 / B
  let v2 := a 2 + c1
  let r2 := v2 % B; let c2 := v2 / B
  let v3 := a 3 + c2
  let r3 := v3 % B; let c3 := v3 / B
  let v4 := a 4 + c3
  let r4 := v4 % B; let c4 := v4 / B
  let v5 := a 5 + c4
  let r5 := v5 % B; let c5 := v5 / B
  let v6 := a 6 + c5
  let r6 := v6 % B; let c6 := v6 / B
  let v7 := a 7 + c6
  let r7 := v7 % B; let c7 := v7 / B
  have e0 : r0 + c0 * B = a 0 := hdiv v0
  have e1 : r1 + c1 * B = a 1 + c0 := hdiv v1
  have e2 : r2 + c2 * B = a 2 + c1 := hdiv v2
  have e3 : r3 + c3 * B = a 3 + c2 := hdiv v3
  have e4 : r4 + c4 * B = a 4 + c3 := hdiv v4
  have e5 : r5 + c5 * B = a 5 + c4 := hdiv v5
  have e6 : r6 + c6 * B = a 6 + c5 := hdiv v6
  have e7 : r7 + c7 * B = a 7 + c6 := hdiv v7
  have hlo : r0 + r1 * B + r2 * (B * B) + r3 * (B * (B * B)) + c3 * P =
      a 0 + a 1 * B + a 2 * (B * B) + a 3 * (B * (B * B)) := by
    have s1 := congrArg (· * B) e1
    have s2 := congrArg (· * (B * B)) e2
    have s3 := congrArg (· * (B * (B * B))) e3
    simp only [Int.add_mul] at s1 s2 s3
    rw [Int.mul_assoc c1 B B] at s1
    rw [Int.mul_assoc c2 B (B * B)] at s2
    rw [Int.mul_assoc c3 B (B * (B * B)), hPB] at s3
    omega
  have hhi : r4 + r5 * B + r6 * (B * B) + r7 * (B * (B * B)) + c7 * P =
      a 4 + c3 + a 5 * B + a 6 * (B * B) + a 7 * (B * (B * B)) := by
    have s5 := congrArg (· * B) e5
    have s6 := congrArg (· * (B * B)) e6
    have s7 := congrArg (· * (B * (B * B))) e7
    simp only [Int.add_mul] at s5 s6 s7
    rw [Int.mul_assoc c5 B B] at s5
    rw [Int.mul_assoc c6 B (B * B)] at s6
    rw [Int.mul_assoc c7 B (B * (B * B)), hPB] at s7
    omega
  have hcomb : evalFe8 a = evalFe8 (feCarryPassSpec a) + x448P * c7 := by
    have hhiP : P * (r4 + r5 * B + r6 * (B * B) + r7 * (B * (B * B)) + c7 * P) =
        P * (a 4 + c3 + a 5 * B + a 6 * (B * B) + a 7 * (B * (B * B))) := congrArg (P * ·) hhi
    simp only [evalFe8, feCarryPassSpec, hB2, hB3]
    change a 0 + a 1 * B + a 2 * (B * B) + a 3 * (B * (B * B)) +
        P * (a 4 + a 5 * B + a 6 * (B * B) + a 7 * (B * (B * B))) =
      r0 + c7 + r1 * B + r2 * (B * B) + r3 * (B * (B * B)) +
        P * (r4 + c7 + r5 * B + r6 * (B * B) + r7 * (B * (B * B))) + x448P * c7
    rw [← hlo]
    have hphi2 := x448Goldilocks_identities.2.1
    have hPc7 : P * (c7 * P) = (x448P + (P + 1)) * c7 := by
      rw [Int.mul_comm c7 P, ← Int.mul_assoc, hphi2]
    have hhiP' : P * (r4 + r5 * B + r6 * (B * B) + r7 * (B * (B * B))) + P * (c7 * P) =
        P * (a 4 + a 5 * B + a 6 * (B * B) + a 7 * (B * (B * B))) + c3 * P := by
      rw [← Int.mul_add, hhiP]
      have hre : a 4 + c3 + a 5 * B + a 6 * (B * B) + a 7 * (B * (B * B)) =
          (a 4 + a 5 * B + a 6 * (B * B) + a 7 * (B * (B * B))) + c3 := by omega
      rw [hre, Int.mul_add, Int.mul_comm P c3]
    rw [hPc7, Int.add_mul, Int.add_mul, Int.one_mul] at hhiP'
    have hwrap : P * (r4 + c7 + r5 * B + r6 * (B * B) + r7 * (B * (B * B))) =
        P * (r4 + r5 * B + r6 * (B * B) + r7 * (B * (B * B))) + P * c7 := by
      have hre : r4 + c7 + r5 * B + r6 * (B * B) + r7 * (B * (B * B)) =
          (r4 + r5 * B + r6 * (B * B) + r7 * (B * (B * B))) + c7 := by omega
      rw [hre, Int.mul_add]
    rw [hwrap]
    omega
  rw [hcomb, Int.add_mul_emod_self_left]

#print axioms x448CarryPassSpec_mod_p

theorem x448CarryPassSpec_limb_bounds (a : Fin 8 → Int) :
    let r := feCarryPassSpec a
    (0 ≤ r 1 ∧ r 1 < x448Base56) ∧
      (0 ≤ r 2 ∧ r 2 < x448Base56) ∧
      (0 ≤ r 3 ∧ r 3 < x448Base56) ∧
      (0 ≤ r 5 ∧ r 5 < x448Base56) ∧
      (0 ≤ r 6 ∧ r 6 < x448Base56) ∧
      (0 ≤ r 7 ∧ r 7 < x448Base56) := by
  have hBpos : (0 : Int) < x448Base56 := by decide
  have hBne : x448Base56 ≠ 0 := by decide
  have hmod : ∀ x : Int, 0 ≤ x % x448Base56 ∧ x % x448Base56 < x448Base56 :=
    fun x => ⟨Int.emod_nonneg x hBne, Int.emod_lt_of_pos x hBpos⟩
  simp only [feCarryPassSpec]
  exact ⟨hmod _, hmod _, hmod _, hmod _, hmod _, hmod _⟩

#print axioms x448CarryPassSpec_limb_bounds

theorem x448FeMulCarried_mod_p (a b : Fin 8 → Int) :
    evalFe8 (feCarryPassSpec (feMulSpec a b)) % x448P = (evalFe8 a * evalFe8 b) % x448P := by
  rw [x448CarryPassSpec_mod_p, x448FeMulSpec_mod_p]

#print axioms x448FeMulCarried_mod_p

theorem x448FeAddSpec_mod_p (a b : Fin 8 → Int) :
    evalFe8 (feAddSpec a b) % x448P = (evalFe8 a + evalFe8 b) % x448P := by
  have heq : evalFe8 (feAddSpec a b) = evalFe8 a + evalFe8 b := by
    simp only [evalFe8, feAddSpec, Int.add_mul, Int.mul_add]
    omega
  rw [heq]

#print axioms x448FeAddSpec_mod_p

theorem x448FeSubSpec_mod_p (a b : Fin 8 → Int) :
    evalFe8 (feSubSpec a b) % x448P = (evalFe8 a - evalFe8 b) % x448P := by
  have hbias : evalFe8 (feSubSpec a b) = evalFe8 a - evalFe8 b + x448P * 2 := by
    have hgeom : (x448Base56 - 1) + (x448Base56 - 1) * x448Base56 +
        (x448Base56 - 1) * x448Base56 ^ 2 + (x448Base56 - 1) * x448Base56 ^ 3 = x448Phi - 1 := by
      have hp2 : x448Base56 ^ 2 = x448Base56 * x448Base56 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hp3 : x448Base56 ^ 3 = x448Base56 * x448Base56 * x448Base56 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hphi : x448Phi = x448Base56 * x448Base56 * x448Base56 * x448Base56 := rfl
      rw [hp2, hp3, hphi]
      simp only [Int.sub_mul, Int.one_mul]
      have ha1 : x448Base56 * (x448Base56 * x448Base56) = x448Base56 * x448Base56 * x448Base56 := by ac_rfl
      have ha2 : x448Base56 * (x448Base56 * x448Base56 * x448Base56) =
          x448Base56 * x448Base56 * x448Base56 * x448Base56 := by ac_rfl
      rw [ha1, ha2]
      omega
    have hsum : (2 * (x448Base56 - 1))
        + (2 * (x448Base56 - 1)) * x448Base56
        + (2 * (x448Base56 - 1)) * x448Base56 ^ 2
        + (2 * (x448Base56 - 1)) * x448Base56 ^ 3
        + x448Phi * (
            (2 * (x448Base56 - 2))
            + (2 * (x448Base56 - 1)) * x448Base56
            + (2 * (x448Base56 - 1)) * x448Base56 ^ 2
            + (2 * (x448Base56 - 1)) * x448Base56 ^ 3) = x448P * 2 := by
      have h1 : (2 * (x448Base56 - 1))
          + (2 * (x448Base56 - 1)) * x448Base56
          + (2 * (x448Base56 - 1)) * x448Base56 ^ 2
          + (2 * (x448Base56 - 1)) * x448Base56 ^ 3 = 2 * (x448Phi - 1) := by
        rw [← hgeom, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      have h2 : (2 * (x448Base56 - 2))
          + (2 * (x448Base56 - 1)) * x448Base56
          + (2 * (x448Base56 - 1)) * x448Base56 ^ 2
          + (2 * (x448Base56 - 1)) * x448Base56 ^ 3 = 2 * (x448Phi - 2) := by
        omega
      rw [h1, h2]
      simp only [x448P, Int.mul_sub, Int.sub_mul]
      have h2a : x448Phi * (2 * x448Phi) = x448Phi * x448Phi * 2 := by ac_rfl
      have h2b : x448Phi * (2 * 2) = 2 * (x448Phi * 2) := by ac_rfl
      have h2c : 2 * x448Phi = x448Phi * 2 := by ac_rfl
      rw [h2a, h2b, h2c]
      omega
    rw [← hsum]
    simp only [evalFe8, feSubSpec]
    let t := 2 * (x448Base56 - 1)
    let t4 := 2 * (x448Base56 - 2)
    change a 0 + t - b 0 + (a 1 + t - b 1) * x448Base56 +
        (a 2 + t - b 2) * x448Base56 ^ 2 + (a 3 + t - b 3) * x448Base56 ^ 3 +
        x448Phi * (a 4 + t4 - b 4 + (a 5 + t - b 5) * x448Base56 +
          (a 6 + t - b 6) * x448Base56 ^ 2 + (a 7 + t - b 7) * x448Base56 ^ 3) =
      a 0 + a 1 * x448Base56 + a 2 * x448Base56 ^ 2 + a 3 * x448Base56 ^ 3 +
        x448Phi * (a 4 + a 5 * x448Base56 + a 6 * x448Base56 ^ 2 + a 7 * x448Base56 ^ 3) -
      (b 0 + b 1 * x448Base56 + b 2 * x448Base56 ^ 2 + b 3 * x448Base56 ^ 3 +
        x448Phi * (b 4 + b 5 * x448Base56 + b 6 * x448Base56 ^ 2 + b 7 * x448Base56 ^ 3)) +
      (t + t * x448Base56 + t * x448Base56 ^ 2 + t * x448Base56 ^ 3 +
        x448Phi * (t4 + t * x448Base56 + t * x448Base56 ^ 2 + t * x448Base56 ^ 3))
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    omega
  rw [hbias, Int.add_mul_emod_self_left]

#print axioms x448FeSubSpec_mod_p

theorem x448FeMulA24Spec_mod_p (a : Fin 8 → Int) :
    evalFe8 (feMulA24Spec a) % x448P = (x448A24 * evalFe8 a) % x448P := by
  unfold feMulA24Spec
  rw [x448CarryPassSpec_mod_p]
  have heq : evalFe8 (fun i => a i * x448A24) = x448A24 * evalFe8 a := by
    simp only [evalFe8, Int.mul_add]
    have hL : ∀ x c : Int, x * x448A24 * c = x448A24 * (x * c) := fun _ _ => by ac_rfl
    have hP : ∀ x c : Int, x448Phi * (x * x448A24 * c) = x448A24 * (x448Phi * (x * c)) := fun _ _ => by ac_rfl
    rw [Int.mul_comm (a 0) x448A24, hL, hL, hL, Int.mul_comm (a 4) x448A24,
      Int.mul_left_comm x448Phi x448A24 (a 4), hP, hP, hP]
  rw [heq]

#print axioms x448FeMulA24Spec_mod_p

-- =============================================================================
-- 6. Curve448 Montgomery ladder differential addition and doubling theorems
-- =============================================================================

-- Exact Curve448 Montgomery curve equation y^2 == x^3 + A*x^2 + x (mod p), A = 156326.
def onCurve448Mont (x y : Int) : Prop :=
  (y * y) % x448P = (x * x * x + x448A * x * x + x) % x448P

-- Exact post-feCSwap projective arithmetic body of x448LadderStep in x448/x448.go
-- (returns (x2', z2', x3', z3')).
def x448LadderStepSpec (x1 x2 z2 x3 z3 : Int) : Int × Int × Int × Int :=
  let a := x2 + z2
  let aa := a * a
  let b := x2 - z2
  let bb := b * b
  let e := aa - bb
  let c := x3 + z3
  let d := x3 - z3
  let da := d * a
  let cb := c * b
  let sum := da + cb
  let x3' := sum * sum
  let diff := da - cb
  let z3' := x1 * (diff * diff)
  let x2' := aa * bb
  let t := aa + x448A24 * e
  let z2' := e * t
  (x2', z2', x3', z3')

private theorem int_sq_sub_sq (u v : Int) : (u + v) * (u - v) = u * u - v * v := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
  omega

private theorem int_add_sq_sub_sub_sq (u v : Int) :
    (u + v) * (u + v) - (u - v) * (u - v) = 4 * u * v := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
    Int.mul_comm v u, Int.mul_assoc 4 u v]
  have h4 : (4 : Int) * (u * v) = u * v + u * v + u * v + u * v := by omega
  omega

private theorem int_da_add_cb (x2 z2 x3 z3 : Int) :
    (x3 - z3) * (x2 + z2) + (x3 + z3) * (x2 - z2) = 2 * (x2 * x3 - z2 * z3) := by
  rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub,
    Int.mul_comm x3 x2, Int.mul_comm z3 z2, Int.mul_comm x3 z2, Int.mul_comm z3 x2]
  omega

private theorem int_da_sub_cb (x2 z2 x3 z3 : Int) :
    (x3 - z3) * (x2 + z2) - (x3 + z3) * (x2 - z2) = 2 * (x3 * z2 - x2 * z3) := by
  rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub,
    Int.mul_comm x3 x2, Int.mul_comm z3 z2, Int.mul_comm z3 x2]
  omega

theorem x448Ladder_double_exact (x1 x2 z2 x3 z3 : Int) :
    let st := x448LadderStepSpec x1 x2 z2 x3 z3
    st.1 = (x2 * x2 - z2 * z2) * (x2 * x2 - z2 * z2) ∧
      st.2.1 = 4 * x2 * z2 * (x2 * x2 + x448A * x2 * z2 + z2 * z2) := by
  simp only [x448LadderStepSpec]
  constructor
  · have h1 : (x2 + z2) * (x2 + z2) * ((x2 - z2) * (x2 - z2)) =
        ((x2 + z2) * (x2 - z2)) * ((x2 + z2) * (x2 - z2)) := by ac_rfl
    rw [h1, int_sq_sub_sq]
  · rw [int_add_sq_sub_sub_sq]
    congr 1
    have haa : (x2 + z2) * (x2 + z2) = x2 * x2 + 2 * (x2 * z2) + z2 * z2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm z2 x2]
      omega
    have hA : x448A = 4 * x448A24 + 2 := x448Goldilocks_identities.2.2.2
    have h1 : x448A24 * (4 * x2 * z2) = (4 * x448A24) * (x2 * z2) := by ac_rfl
    have h2 : x448A * x2 * z2 = (4 * x448A24) * (x2 * z2) + 2 * (x2 * z2) := by
      rw [hA, Int.add_mul, Int.add_mul]
      have h3 : 4 * x448A24 * x2 * z2 = (4 * x448A24) * (x2 * z2) := by ac_rfl
      have h4 : 2 * x2 * z2 = 2 * (x2 * z2) := by ac_rfl
      rw [h3, h4]
    rw [haa, h1, h2]
    omega

#print axioms x448Ladder_double_exact

theorem x448Ladder_double_affine_mod_p (x1 x2 z2 x3 z3 x : Int)
    (hx : x2 % x448P = (x * z2) % x448P) :
    let st := x448LadderStepSpec x1 x2 z2 x3 z3
    (st.1 * (4 * x * (x * x + x448A * x + 1))) % x448P =
      (st.2.1 * ((x * x - 1) * (x * x - 1))) % x448P := by
  have hd := x448Ladder_double_exact x1 x2 z2 x3 z3
  dsimp only at hd ⊢
  rw [hd.1, hd.2]
  have hx2 : (x2 * x2) % x448P = (x * x * (z2 * z2)) % x448P := by
    rw [Int.mul_emod, hx, ← Int.mul_emod]
    congr 1; ac_rfl
  have h1 : (x2 * x2 - z2 * z2) % x448P = ((x * x - 1) * (z2 * z2)) % x448P := by
    rw [Int.sub_emod, hx2, ← Int.sub_emod]
    congr 1; rw [Int.sub_mul, Int.one_mul]
  have hnum : ((x2 * x2 - z2 * z2) * (x2 * x2 - z2 * z2)) % x448P =
      ((x * x - 1) * (x * x - 1) * ((z2 * z2) * (z2 * z2))) % x448P := by
    rw [Int.mul_emod, h1, ← Int.mul_emod]
    congr 1; ac_rfl
  have hxz : (x2 * z2) % x448P = (x * (z2 * z2)) % x448P := by
    rw [Int.mul_emod x2, hx, ← Int.mul_emod, Int.mul_assoc]
  have hquad : (x2 * x2 + x448A * x2 * z2 + z2 * z2) % x448P =
      ((x * x + x448A * x + 1) * (z2 * z2)) % x448P := by
    have hmid : (x2 * x2 + x448A * x2 * z2) % x448P = (x * x * (z2 * z2) + x448A * (x * (z2 * z2))) % x448P := by
      rw [Int.add_emod, hx2, Int.mul_assoc x448A x2 z2, Int.mul_emod x448A (x2 * z2),
        hxz, ← Int.mul_emod, ← Int.add_emod]
    rw [Int.add_emod (x2 * x2 + _), hmid, ← Int.add_emod]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_assoc x448A x (z2 * z2)]
  have hden : (4 * x2 * z2 * (x2 * x2 + x448A * x2 * z2 + z2 * z2)) % x448P =
      (4 * x * (x * x + x448A * x + 1) * ((z2 * z2) * (z2 * z2))) % x448P := by
    rw [Int.mul_assoc 4 x2 z2, Int.mul_emod (4 * (x2 * z2)), Int.mul_emod 4 (x2 * z2),
      hxz, ← Int.mul_emod 4, hquad, ← Int.mul_emod]
    congr 1; ac_rfl
  rw [Int.mul_emod _ (4 * x * _), hnum, ← Int.mul_emod]
  rw [Int.mul_emod _ ((x * x - 1) * _), hden, ← Int.mul_emod]
  congr 1; ac_rfl

#print axioms x448Ladder_double_affine_mod_p

theorem x448Ladder_double_matches_tangent_mod_p (x1 x2 z2 x3 z3 x y : Int)
    (hcurve : onCurve448Mont x y)
    (hx : x2 % x448P = (x * z2) % x448P) :
    let st := x448LadderStepSpec x1 x2 z2 x3 z3
    (st.1 * (4 * y * y)) % x448P =
      (st.2.1 * ((3 * x * x + 2 * x448A * x + 1) * (3 * x * x + 2 * x448A * x + 1) -
        (x448A + 2 * x) * (4 * y * y))) % x448P := by
  have hy2 : (4 * y * y) % x448P = (4 * x * (x * x + x448A * x + 1)) % x448P := by
    rw [Int.mul_assoc 4 y y, Int.mul_emod 4, hcurve, ← Int.mul_emod]
    congr 1
    rw [Int.mul_assoc 4 x, Int.mul_add x, Int.mul_add x, Int.mul_one]
    have h1 : x * (x * x) = x * x * x := by ac_rfl
    have h2 : x * (x448A * x) = x448A * x * x := by ac_rfl
    rw [h1, h2]
  have htan : ((3 * x * x + 2 * x448A * x + 1) * (3 * x * x + 2 * x448A * x + 1) -
      (x448A + 2 * x) * (4 * x * (x * x + x448A * x + 1))) = (x * x - 1) * (x * x - 1) := by
    let u := x * x
    let v := x448A * x
    have h1 : 3 * x * x + 2 * x448A * x + 1 = 3 * u + 2 * v + 1 := by
      dsimp only [u, v]; rw [Int.mul_assoc 3, Int.mul_assoc 2]
    have h2 : (x448A + 2 * x) * (4 * x * (x * x + x448A * x + 1)) =
        (4 * v + 8 * u) * (u + v + 1) := by
      dsimp only [u, v]
      rw [← Int.mul_assoc (x448A + 2 * x) (4 * x)]
      congr 1
      rw [Int.add_mul]
      have ha : x448A * (4 * x) = 4 * (x448A * x) := by ac_rfl
      have hb : 2 * x * (4 * x) = 8 * (x * x) := by
        have h : 2 * x * (4 * x) = (2 * 4) * (x * x) := by ac_rfl
        rw [h]; rfl
      rw [ha, hb]
    rw [h1, h2]
    have hsq : (3 * u + 2 * v + 1) * (3 * u + 2 * v + 1) =
        9 * (u * u) + 12 * (u * v) + 4 * (v * v) + 6 * u + 4 * v + 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      have c1 : (3 * u) * (3 * u) = 9 * (u * u) := by
        have : (3 * u) * (3 * u) = (3 * 3) * (u * u) := by ac_rfl
        rw [this]; rfl
      have c2 : (3 * u) * (2 * v) = 6 * (u * v) := by
        have : (3 * u) * (2 * v) = (3 * 2) * (u * v) := by ac_rfl
        rw [this]; rfl
      have c3 : (2 * v) * (3 * u) = 6 * (u * v) := by
        have : (2 * v) * (3 * u) = (2 * 3) * (u * v) := by ac_rfl
        rw [this]; rfl
      have c4 : (2 * v) * (2 * v) = 4 * (v * v) := by
        have : (2 * v) * (2 * v) = (2 * 2) * (v * v) := by ac_rfl
        rw [this]; rfl
      rw [c1, c2, c3, c4]; omega
    have hprod : (4 * v + 8 * u) * (u + v + 1) =
        8 * (u * u) + 12 * (u * v) + 4 * (v * v) + 8 * u + 4 * v := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]
      have d1 : (4 * v) * u = 4 * (u * v) := by ac_rfl
      have d2 : (4 * v) * v = 4 * (v * v) := by ac_rfl
      have d3 : (8 * u) * u = 8 * (u * u) := by ac_rfl
      have d4 : (8 * u) * v = 8 * (u * v) := by ac_rfl
      rw [d1, d2, d3, d4]; omega
    have hrhs : (u - 1) * (u - 1) = u * u - 2 * u + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
    change (3 * u + 2 * v + 1) * (3 * u + 2 * v + 1) - (4 * v + 8 * u) * (u + v + 1) = (u - 1) * (u - 1)
    rw [hsq, hprod, hrhs]; omega
  have haff := x448Ladder_double_affine_mod_p x1 x2 z2 x3 z3 x hx
  dsimp only at haff ⊢
  rw [Int.mul_emod _ (4 * y * y), hy2, ← Int.mul_emod, haff]
  rw [Int.mul_emod _ (_ - _), Int.sub_emod, Int.mul_emod (x448A + 2 * x) (4 * y * y),
    hy2, ← Int.mul_emod (x448A + 2 * x), ← Int.sub_emod, htan, ← Int.mul_emod]

#print axioms x448Ladder_double_matches_tangent_mod_p

theorem x448Ladder_diffAdd_exact (x1 x2 z2 x3 z3 : Int) :
    let st := x448LadderStepSpec x1 x2 z2 x3 z3
    st.2.2.1 = 4 * (x2 * x3 - z2 * z3) * (x2 * x3 - z2 * z3) ∧
      st.2.2.2 = 4 * x1 * (x2 * z3 - x3 * z2) * (x2 * z3 - x3 * z2) := by
  simp only [x448LadderStepSpec]
  rw [int_da_add_cb, int_da_sub_cb]
  constructor
  · have h : (2 * (x2 * x3 - z2 * z3)) * (2 * (x2 * x3 - z2 * z3)) =
        (2 * 2) * (x2 * x3 - z2 * z3) * (x2 * x3 - z2 * z3) := by ac_rfl
    rw [h]; rfl
  · have hneg : (x3 * z2 - x2 * z3) * (x3 * z2 - x2 * z3) =
        (x2 * z3 - x3 * z2) * (x2 * z3 - x3 * z2) := by
      have h : x3 * z2 - x2 * z3 = -(x2 * z3 - x3 * z2) := by omega
      rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have h1 : x1 * (2 * (x3 * z2 - x2 * z3) * (2 * (x3 * z2 - x2 * z3))) =
        (2 * 2) * x1 * ((x3 * z2 - x2 * z3) * (x3 * z2 - x2 * z3)) := by ac_rfl
    have h4 : (2 : Int) * 2 = 4 := rfl
    rw [h1, hneg, h4]; ac_rfl

#print axioms x448Ladder_diffAdd_exact

theorem x448Ladder_diffAdd_symm (x1 x2 z2 x3 z3 : Int) :
    let st1 := x448LadderStepSpec x1 x2 z2 x3 z3
    let st2 := x448LadderStepSpec x1 x3 z3 x2 z2
    st1.2.2.1 = st2.2.2.1 ∧ st1.2.2.2 = st2.2.2.2 := by
  have h1 := x448Ladder_diffAdd_exact x1 x2 z2 x3 z3
  have h2 := x448Ladder_diffAdd_exact x1 x3 z3 x2 z2
  dsimp only at h1 h2 ⊢
  rw [h1.1, h1.2, h2.1, h2.2]
  constructor
  · rw [Int.mul_comm x2 x3, Int.mul_comm z2 z3]
  · have hneg : (x2 * z3 - x3 * z2) * (x2 * z3 - x3 * z2) =
        (x3 * z2 - x2 * z3) * (x3 * z2 - x2 * z3) := by
      have h : x2 * z3 - x3 * z2 = -(x3 * z2 - x2 * z3) := by omega
      rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.mul_assoc (4 * x1), Int.mul_assoc (4 * x1), hneg]

#print axioms x448Ladder_diffAdd_symm

private theorem x448_mont_diffAdd_poly (A xP xQ : Int) :
    let yP2 := xP * xP * xP + A * xP * xP + xP
    let yQ2 := xQ * xQ * xQ + A * xQ * xQ + xQ
    let S := yQ2 + yP2 - (A + xP + xQ) * ((xQ - xP) * (xQ - xP))
    S * S - 4 * yP2 * yQ2 = ((xQ - xP) * (xQ - xP)) * ((xP * xQ - 1) * (xP * xQ - 1)) := by
  let u := xP + xQ
  let v := xP * xQ
  have hdiff2 : (xQ - xP) * (xQ - xP) = u * u - 4 * v := by
    dsimp only [u, v]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.mul_comm xQ xP]
    omega
  have hsqSum : xP * xP + xQ * xQ = u * u - 2 * v := by
    dsimp only [u, v]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm xQ xP]
    omega
  have hcubeSum : xP * xP * xP + xQ * xQ * xQ = u * (u * u - 3 * v) := by
    dsimp only [u, v]
    have h1 : (xP + xQ) * ((xP + xQ) * (xP + xQ) - 3 * (xP * xQ)) =
        (xP + xQ) * (xP * xP - xP * xQ + xQ * xQ) := by
      congr 1
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm xQ xP]
      omega
    rw [h1, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have t1 : xP * (xP * xP) = xP * xP * xP := by ac_rfl
    have t2 : xQ * (xQ * xQ) = xQ * xQ * xQ := by ac_rfl
    have t3 : xP * (xP * xQ) = xQ * (xP * xP) := by ac_rfl
    have t4 : xP * (xQ * xQ) = xQ * (xP * xQ) := by ac_rfl
    rw [t1, t2, t3, t4]
    omega
  have hS : (xQ * xQ * xQ + A * xQ * xQ + xQ) + (xP * xP * xP + A * xP * xP + xP) -
      (A + xP + xQ) * ((xQ - xP) * (xQ - xP)) = u * (v + 1) + 2 * A * v := by
    have hAterm : A * xQ * xQ + A * xP * xP = A * (u * u - 2 * v) := by
      rw [← hsqSum, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      omega
    have h1 : (xQ * xQ * xQ + A * xQ * xQ + xQ) + (xP * xP * xP + A * xP * xP + xP) =
        (xP * xP * xP + xQ * xQ * xQ) + (A * xQ * xQ + A * xP * xP) + u := by
      dsimp only [u]; omega
    rw [h1, hcubeSum, hAterm, hdiff2]
    have hAu : A + xP + xQ = A + u := by dsimp only [u]; omega
    rw [hAu]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one]
    have h2 : A * (2 * v) = 2 * A * v := by ac_rfl
    have h3 : A * (4 * v) = 4 * (A * v) := by ac_rfl
    have h3' : 2 * A * v = 2 * (A * v) := by ac_rfl
    have h4 : u * (3 * v) = 3 * (u * v) := by ac_rfl
    have h5 : u * (4 * v) = 4 * (u * v) := by ac_rfl
    rw [h2, h3, h3', h4, h5]
    omega
  have hyProd : (xP * xP * xP + A * xP * xP + xP) * (xQ * xQ * xQ + A * xQ * xQ + xQ) =
      v * ((v - 1) * (v - 1) + A * u * (v + 1) + u * u + A * A * v) := by
    have hp : xP * xP * xP + A * xP * xP + xP = xP * (xP * xP + A * xP + 1) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have a1 : xP * (xP * xP) = xP * xP * xP := by ac_rfl
      have a2 : xP * (A * xP) = A * xP * xP := by ac_rfl
      rw [a1, a2]
    have hq : xQ * xQ * xQ + A * xQ * xQ + xQ = xQ * (xQ * xQ + A * xQ + 1) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have a1 : xQ * (xQ * xQ) = xQ * xQ * xQ := by ac_rfl
      have a2 : xQ * (A * xQ) = A * xQ * xQ := by ac_rfl
      rw [a1, a2]
    rw [hp, hq]
    have hre : xP * (xP * xP + A * xP + 1) * (xQ * (xQ * xQ + A * xQ + 1)) =
        v * ((xP * xP + A * xP + 1) * (xQ * xQ + A * xQ + 1)) := by dsimp only [v]; ac_rfl
    rw [hre]
    congr 1
    have hxpq2 : (xP * xP) * (xQ * xQ) = v * v := by dsimp only [v]; ac_rfl
    have hA1 : (xP * xP) * (A * xQ) + (A * xP) * (xQ * xQ) = A * u * v := by
      dsimp only [u, v]
      rw [Int.mul_add, Int.add_mul]
      have b1 : xP * xP * (A * xQ) = A * xP * (xP * xQ) := by ac_rfl
      have b2 : A * xP * (xQ * xQ) = A * xQ * (xP * xQ) := by ac_rfl
      rw [b1, b2]
    have hA2 : (A * xP) * (A * xQ) = A * A * v := by dsimp only [v]; ac_rfl
    have hA3 : A * xP + A * xQ = A * u := by dsimp only [u]; rw [Int.mul_add]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.sub_mul, Int.mul_sub]
    have hrhs : v * v - v - (v - 1) + (A * u * v + A * u) + u * u + A * A * v =
        v * v + A * u * v + (u * u - 2 * v) + A * A * v + A * u + 1 := by omega
    rw [hrhs, ← hxpq2, ← hA1, ← hsqSum, ← hA2, ← hA3]
    omega
  dsimp only
  rw [hS, Int.mul_assoc 4, hyProd, hdiff2]
  let p := u * (v + 1)
  let q := A * v
  have h2q : 2 * A * v = 2 * q := by dsimp only [q]; ac_rfl
  have h1 : (p + 2 * q) * (p + 2 * q) = p * p + 4 * p * q + 4 * q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : p * (2 * q) = 2 * (p * q) := by ac_rfl
    have c2 : (2 * q) * p = 2 * (p * q) := by ac_rfl
    have c3 : (2 * q) * (2 * q) = 4 * (q * q) := by
      have : (2 * q) * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
      rw [this]; rfl
    have c4 : 4 * p * q = 4 * (p * q) := by ac_rfl
    have c5 : 4 * q * q = 4 * (q * q) := by ac_rfl
    rw [c1, c2, c3, c4, c5]; omega
  have hp2 : p * p = u * u * ((v + 1) * (v + 1)) := by dsimp only [p]; ac_rfl
  have h4pq : 4 * p * q = 4 * (v * (A * u * (v + 1))) := by dsimp only [p, q]; ac_rfl
  have h4q2 : 4 * q * q = 4 * (v * (A * A * v)) := by dsimp only [q]; ac_rfl
  have hvp : (v + 1) * (v + 1) - 4 * v = (v - 1) * (v - 1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_one, Int.one_mul]
    omega
  rw [h2q]
  change (p + 2 * q) * (p + 2 * q) -
    4 * (v * ((v - 1) * (v - 1) + A * u * (v + 1) + u * u + A * A * v)) =
    (u * u - 4 * v) * ((v - 1) * (v - 1))
  rw [h1, hp2, h4pq, h4q2]
  rw [Int.mul_add v, Int.mul_add v, Int.mul_add v, Int.mul_add 4, Int.mul_add 4, Int.mul_add 4]
  have h4vu : 4 * (v * (u * u)) = u * u * (4 * v) := by ac_rfl
  have h4vv : 4 * (v * ((v - 1) * (v - 1))) = (4 * v) * ((v - 1) * (v - 1)) := by ac_rfl
  rw [h4vu, h4vv, Int.sub_mul (u * u) (4 * v), ← hvp, Int.mul_sub (u * u)]
  omega

theorem x448Ladder_diffAdd_curve_mod_p (x1 x2 z2 x3 z3 xP yP xQ yQ : Int)
    (hP : onCurve448Mont xP yP)
    (hQ : onCurve448Mont xQ yQ)
    (hx2 : x2 % x448P = (xP * z2) % x448P)
    (hx3 : x3 % x448P = (xQ * z3) % x448P)
    (hdiff : (x1 * ((xQ - xP) * (xQ - xP))) % x448P =
      ((yQ + yP) * (yQ + yP) - (x448A + xP + xQ) * ((xQ - xP) * (xQ - xP))) % x448P) :
    let st := x448LadderStepSpec x1 x2 z2 x3 z3
    (st.2.2.1 * ((xQ - xP) * (xQ - xP))) % x448P =
      (st.2.2.2 * ((yQ - yP) * (yQ - yP) - (x448A + xP + xQ) * ((xQ - xP) * (xQ - xP)))) % x448P := by
  have hd := x448Ladder_diffAdd_exact x1 x2 z2 x3 z3
  dsimp only at hd ⊢
  rw [hd.1, hd.2]
  let Np := (yQ - yP) * (yQ - yP) - (x448A + xP + xQ) * ((xQ - xP) * (xQ - xP))
  let Nm := (yQ + yP) * (yQ + yP) - (x448A + xP + xQ) * ((xQ - xP) * (xQ - xP))
  let D2 := (xQ - xP) * (xQ - xP)
  change (4 * (x2 * x3 - z2 * z3) * (x2 * x3 - z2 * z3) * D2) % x448P =
    (4 * x1 * (x2 * z3 - x3 * z2) * (x2 * z3 - x3 * z2) * Np) % x448P
  have hNpNm : (Np * Nm) % x448P = (D2 * ((xP * xQ - 1) * (xP * xQ - 1))) % x448P := by
    let S := yQ * yQ + yP * yP - (x448A + xP + xQ) * D2
    have hprod : Np * Nm = S * S - 4 * (yP * yP) * (yQ * yQ) := by
      have hNp : Np = S - 2 * (yP * yQ) := by
        dsimp only [Np, S, D2]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm yQ yP]
        omega
      have hNm : Nm = S + 2 * (yP * yQ) := by
        dsimp only [Nm, S, D2]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm yQ yP]
        omega
      rw [hNp, hNm, Int.mul_comm (S - 2 * (yP * yQ)), int_sq_sub_sq]
      congr 1
      have h4 : (2 * (yP * yQ)) * (2 * (yP * yQ)) = (2 * 2) * (yP * yP) * (yQ * yQ) := by ac_rfl
      rw [h4]; rfl
    let yP2 := xP * xP * xP + x448A * xP * xP + xP
    let yQ2 := xQ * xQ * xQ + x448A * xQ * xQ + xQ
    let S' := yQ2 + yP2 - (x448A + xP + xQ) * D2
    have hSmod : S % x448P = S' % x448P := by
      dsimp only [S, S', yP2, yQ2]
      rw [Int.sub_emod, Int.sub_emod (yQ2 + yP2), Int.add_emod (yQ * yQ), Int.add_emod yQ2, hP, hQ]
    have hpy : (4 * (yP * yP) * (yQ * yQ)) % x448P = (4 * yP2 * yQ2) % x448P := by
      rw [Int.mul_emod (4 * (yP * yP)), Int.mul_emod 4 (yP * yP), hP, hQ,
        ← Int.mul_emod 4 yP2, ← Int.mul_emod]
    rw [hprod, Int.sub_emod, Int.mul_emod S S, hSmod, ← Int.mul_emod, hpy, ← Int.sub_emod]
    rw [x448_mont_diffAdd_poly x448A xP xQ]
  have hnum : (x2 * x3 - z2 * z3) % x448P = ((xP * xQ - 1) * (z2 * z3)) % x448P := by
    rw [Int.sub_emod, Int.mul_emod x2 x3, hx2, hx3, ← Int.mul_emod, ← Int.sub_emod]
    congr 1
    rw [Int.sub_mul, Int.one_mul]; congr 1; ac_rfl
  have hden : (x2 * z3 - x3 * z2) % x448P = ((xP - xQ) * (z2 * z3)) % x448P := by
    rw [Int.sub_emod, Int.mul_emod x2 z3, hx2, ← Int.mul_emod,
      Int.mul_emod x3 z2, hx3, ← Int.mul_emod, ← Int.sub_emod]
    congr 1
    rw [Int.sub_mul]
    have h1 : xP * z2 * z3 = xP * (z2 * z3) := by ac_rfl
    have h2 : xQ * z3 * z2 = xQ * (z2 * z3) := by ac_rfl
    rw [h1, h2]
  have hnum2 : ((x2 * x3 - z2 * z3) * (x2 * x3 - z2 * z3)) % x448P =
      ((xP * xQ - 1) * (xP * xQ - 1) * ((z2 * z3) * (z2 * z3))) % x448P := by
    rw [Int.mul_emod, hnum, ← Int.mul_emod]
    congr 1; ac_rfl
  have hden2 : ((x2 * z3 - x3 * z2) * (x2 * z3 - x3 * z2)) % x448P =
      (D2 * ((z2 * z3) * (z2 * z3))) % x448P := by
    rw [Int.mul_emod, hden, ← Int.mul_emod]
    congr 1
    have hneg : (xP - xQ) * (xP - xQ) = D2 := by
      dsimp only [D2]
      have h : xP - xQ = -(xQ - xP) := by omega
      rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hre : (xP - xQ) * (z2 * z3) * ((xP - xQ) * (z2 * z3)) =
        ((xP - xQ) * (xP - xQ)) * ((z2 * z3) * (z2 * z3)) := by ac_rfl
    rw [hre, hneg]
  have hLHS : (4 * (x2 * x3 - z2 * z3) * (x2 * x3 - z2 * z3) * D2) % x448P =
      (4 * ((z2 * z3) * (z2 * z3)) * (D2 * ((xP * xQ - 1) * (xP * xQ - 1)))) % x448P := by
    rw [Int.mul_assoc 4 (x2 * x3 - z2 * z3), Int.mul_emod (4 * _), Int.mul_emod 4 _,
      hnum2, ← Int.mul_emod 4, ← Int.mul_emod]
    congr 1; ac_rfl
  have hRHS : (4 * x1 * (x2 * z3 - x3 * z2) * (x2 * z3 - x3 * z2) * Np) % x448P =
      (4 * ((z2 * z3) * (z2 * z3)) * (Np * Nm)) % x448P := by
    rw [Int.mul_assoc (4 * x1) (x2 * z3 - x3 * z2), Int.mul_emod (4 * x1 * _),
      Int.mul_emod (4 * x1), hden2, ← Int.mul_emod (4 * x1), ← Int.mul_emod]
    have hre1 : 4 * x1 * (D2 * ((z2 * z3) * (z2 * z3))) * Np =
        4 * ((z2 * z3) * (z2 * z3)) * (Np * (x1 * D2)) := by ac_rfl
    rw [hre1, Int.mul_emod (4 * ((z2 * z3) * (z2 * z3))), Int.mul_emod Np (x1 * D2),
      hdiff, ← Int.mul_emod Np, ← Int.mul_emod]
  rw [hLHS, hRHS, Int.mul_emod (4 * ((z2 * z3) * (z2 * z3))) (D2 * _),
    Int.mul_emod (4 * ((z2 * z3) * (z2 * z3))) (Np * Nm), hNpNm]

#print axioms x448Ladder_diffAdd_curve_mod_p

theorem x448Ladder_homogeneity (x1 x2 z2 x3 z3 s t : Int) :
    let st := x448LadderStepSpec x1 x2 z2 x3 z3
    let st' := x448LadderStepSpec x1 (s * x2) (s * z2) (t * x3) (t * z3)
    st'.1 = (s * s) * (s * s) * st.1 ∧
      st'.2.1 = (s * s) * (s * s) * st.2.1 ∧
      st'.2.2.1 = (s * t) * (s * t) * st.2.2.1 ∧
      st'.2.2.2 = (s * t) * (s * t) * st.2.2.2 := by
  have hd := x448Ladder_double_exact x1 x2 z2 x3 z3
  have hd' := x448Ladder_double_exact x1 (s * x2) (s * z2) (t * x3) (t * z3)
  have ha := x448Ladder_diffAdd_exact x1 x2 z2 x3 z3
  have ha' := x448Ladder_diffAdd_exact x1 (s * x2) (s * z2) (t * x3) (t * z3)
  dsimp only at hd hd' ha ha' ⊢
  rw [hd.1, hd.2, hd'.1, hd'.2, ha.1, ha.2, ha'.1, ha'.2]
  have hss : ∀ u v : Int, (s * u) * (s * v) = (s * s) * (u * v) := fun _ _ => by ac_rfl
  have hst : ∀ u v : Int, (s * u) * (t * v) = (s * t) * (u * v) := fun _ _ => by ac_rfl
  have hts : ∀ u v : Int, (t * u) * (s * v) = (s * t) * (u * v) := fun _ _ => by ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hss x2 x2, hss z2 z2, ← Int.mul_sub]; ac_rfl
  · rw [hss x2 x2, hss z2 z2, Int.mul_assoc x448A (s * x2) (s * z2), hss x2 z2]
    have h1 : x448A * ((s * s) * (x2 * z2)) = (s * s) * (x448A * x2 * z2) := by ac_rfl
    rw [h1, ← Int.mul_add (s * s), ← Int.mul_add (s * s)]
    ac_rfl
  · rw [hst x2 x3, hst z2 z3, ← Int.mul_sub]; ac_rfl
  · rw [hst x2 z3, hts x3 z2, ← Int.mul_sub]; ac_rfl

#print axioms x448Ladder_homogeneity

theorem x448Ladder_identity_step (x1 : Int) :
    let st := x448LadderStepSpec x1 1 0 x1 1
    st.1 = 1 ∧ st.2.1 = 0 ∧ st.2.2.1 = 4 * x1 * x1 ∧ st.2.2.2 = 4 * x1 ∧
      st.2.2.1 = x1 * st.2.2.2 := by
  have hd := x448Ladder_double_exact x1 1 0 x1 1
  have ha := x448Ladder_diffAdd_exact x1 1 0 x1 1
  dsimp only at hd ha ⊢
  rw [hd.1, hd.2, ha.1, ha.2]
  refine ⟨by decide, by simp, ?_, ?_, ?_⟩
  · simp [Int.mul_assoc]
  · simp [Int.mul_assoc]
  · simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

#print axioms x448Ladder_identity_step

end Spec.X448
