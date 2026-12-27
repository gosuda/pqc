import Std.Tactic.BVDecide

namespace Spec.Ed448

-- =============================================================================
-- 1. Constant-time conditional move on a 64-bit Goldilocks field limb
-- =============================================================================

def ed448FeCMovLimb (dst src cond : BitVec 64) : BitVec 64 :=
  let mask := BitVec.ofNat 64 0 - (cond &&& BitVec.ofNat 64 1)
  (src &&& mask) ||| (dst &&& BitVec.not mask)

theorem ed448FeCMovLimb_zero (dst src : BitVec 64) :
    ed448FeCMovLimb dst src (BitVec.ofNat 64 0) = dst := by
  simp only [ed448FeCMovLimb]
  bv_decide

#print axioms ed448FeCMovLimb_zero

theorem ed448FeCMovLimb_one (dst src : BitVec 64) :
    ed448FeCMovLimb dst src (BitVec.ofNat 64 1) = src := by
  simp only [ed448FeCMovLimb]
  bv_decide

#print axioms ed448FeCMovLimb_one

theorem ed448FeCMovLimb_same (a cond : BitVec 64)
    (hc : BitVec.ule cond (BitVec.ofNat 64 1) = true) :
    ed448FeCMovLimb a a cond = a := by
  simp only [ed448FeCMovLimb]
  bv_decide

#print axioms ed448FeCMovLimb_same

-- =============================================================================
-- 2. Constant-time 4-bit window table selection equality mask
-- =============================================================================

def ed448WindowSelectMask (nibble idx : BitVec 8) : BitVec 64 :=
  let diff := nibble.zeroExtend 64 ^^^ idx.zeroExtend 64
  let nz := (diff ||| (BitVec.ofNat 64 0 - diff)) >>> 63
  let eq := BitVec.ofNat 64 1 ^^^ nz
  BitVec.ofNat 64 0 - eq

theorem ed448WindowSelectMask_spec (nibble idx : BitVec 8) :
    ed448WindowSelectMask nibble idx =
      if nibble == idx then BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF else BitVec.ofNat 64 0 := by
  simp only [ed448WindowSelectMask]
  bv_decide

#print axioms ed448WindowSelectMask_spec

theorem ed448WindowSelectMask_self (nibble : BitVec 8) :
    ed448WindowSelectMask nibble nibble = BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF := by
  simp only [ed448WindowSelectMask]
  bv_decide

#print axioms ed448WindowSelectMask_self

-- =============================================================================
-- 3. Non-malleability canonical scalar check (s < L with top byte 56 == 0)
-- =============================================================================

def ed448OrderL : Nat :=
  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff7cca23e9c44edb49aed63690216cc2728dc58f552378c292ab5844f3

def ed448ScalarHighCanonical (topByte borrow : BitVec 8) : BitVec 8 :=
  let topZero := BitVec.ofNat 8 1 ^^^ ((topByte ||| (BitVec.ofNat 8 0 - topByte)) >>> 7)
  topZero &&& (borrow &&& BitVec.ofNat 8 1)

theorem ed448ScalarHighCanonical_spec (topByte borrow : BitVec 8)
    (hb : BitVec.ule borrow (BitVec.ofNat 8 1) = true) :
    ed448ScalarHighCanonical topByte borrow =
      if topByte == BitVec.ofNat 8 0 && borrow == BitVec.ofNat 8 1 then
        BitVec.ofNat 8 1
      else
        BitVec.ofNat 8 0 := by
  simp only [ed448ScalarHighCanonical]
  bv_decide

#print axioms ed448ScalarHighCanonical_spec

theorem ed448ScalarCanonical_lt_orderL (low448 topByte : Nat) (hLow : low448 < 2 ^ 448) :
    (topByte = 0 ∧ low448 < ed448OrderL) ↔ low448 + topByte * 2 ^ 448 < ed448OrderL := by
  have hL : ed448OrderL < 2 ^ 448 := by decide
  constructor
  · intro ⟨ht, hlt⟩
    rw [ht]
    omega
  · intro h
    have ht : topByte = 0 := by omega
    refine ⟨ht, ?_⟩
    rw [ht] at h
    omega

#print axioms ed448ScalarCanonical_lt_orderL

-- =============================================================================
-- 4. Untwisted Edwards448 projective group law and curve closure over Z / p Z
-- =============================================================================

def ed448Base56 : Int := (2 : Int) ^ 56
def ed448Phi : Int := ed448Base56 * ed448Base56 * ed448Base56 * ed448Base56
def ed448P : Int := ed448Phi * ed448Phi - ed448Phi - 1
def ed448D : Int := -39081
def ed448DModP : Int := ed448P - 39081

-- Projective untwisted Edwards448 curve: Z^2 * (X^2 + Y^2) == Z^4 + d * X^2 * Y^2 (mod p).
def onEd448Proj (P : Int × Int × Int) : Prop :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  (Z * Z * (X * X + Y * Y)) % ed448P =
    (Z * Z * Z * Z + ed448D * X * X * Y * Y) % ed448P

-- Non-degenerate projective representation (Z != 0 mod p).
def ed448ProjValid (P : Int × Int × Int) : Prop :=
  P.2.2 % ed448P ≠ 0

-- Projective equality matching pointEqual in internal/ed448/ed448.go.
def ed448ProjEq (P Q : Int × Int × Int) : Prop :=
  (P.1 * Q.2.2) % ed448P = (Q.1 * P.2.2) % ed448P ∧
    (P.2.1 * Q.2.2) % ed448P = (Q.2.1 * P.2.2) % ed448P

-- Valid projective equality ruling out degenerate Z == 0 (mod p) collapse.
def ed448ProjEqValid (P Q : Int × Int × Int) : Prop :=
  ed448ProjValid P ∧ ed448ProjValid Q ∧ ed448ProjEq P Q

def ed448ProjId : Int × Int × Int := (0, 1, 1)

-- RFC 8032 Section 5.2 Edwards448 basepoint B matching testBasePointX / testBasePointY.
def ed448BaseX : Int :=
  0x4f1970c66bed0ded221d15a622bf36da9e146570470f1767ea6de324a3d3a46412ae1af72ab66511433b80e18b00938e2626a82bc70cc05e

def ed448BaseY : Int :=
  0x693f46716eb6bc248876203756c9c7624bea73736ca3984087789c1e05a0c2d73ad3ff1ce67c39c4fdbd132c4ed7c8ad9808795bf230fa14

def ed448Basepoint : Int × Int × Int := (ed448BaseX, ed448BaseY, 1)

def ed448ProjNeg (P : Int × Int × Int) : Int × Int × Int := (-P.1, P.2.1, P.2.2)

-- Exact RFC 8032 Section 5.2.4 complete doubling formulas matching pointDouble (internal/ed448/ed448.go).
def ed448ProjDouble (P : Int × Int × Int) : Int × Int × Int :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  let b := (X + Y) * (X + Y)
  let c := X * X
  let d := Y * Y
  let e := c + d
  let h := Z * Z
  let j := e - (h + h)
  ((b - e) * j, e * (c - d), e * j)

-- Exact RFC 8032 Section 5.2.4 complete addition formulas matching pointAdd (internal/ed448/ed448.go).
def ed448ProjAdd (P Q : Int × Int × Int) : Int × Int × Int :=
  let X1 := P.1; let Y1 := P.2.1; let Z1 := P.2.2
  let X2 := Q.1; let Y2 := Q.2.1; let Z2 := Q.2.2
  let a := Z1 * Z2
  let b := a * a
  let c := X1 * X2
  let d := Y1 * Y2
  let e := 39081 * (c * d)
  let f := b + e
  let g := b - e
  let h := (X1 + Y1) * (X2 + Y2)
  let t1 := h - c - d
  let t2 := d - c
  ((a * f) * t1, (a * g) * t2, f * g)

-- Exact 4-torsion test matching pointIsSmallOrder in internal/ed448/ed448.go.
def ed448ProjIsSmallOrder (P : Int × Int × Int) : Prop :=
  let P4 := ed448ProjDouble (ed448ProjDouble P)
  P4.1 % ed448P = 0 ∧ P4.2.1 % ed448P = P4.2.2 % ed448P

theorem ed448D_mod_p : ed448D % ed448P = ed448DModP % ed448P := by
  have h : ed448DModP = ed448D + ed448P * 1 := by
    simp only [ed448DModP, ed448D]; omega
  rw [h, Int.add_mul_emod_self_left]

#print axioms ed448D_mod_p

theorem ed448ProjId_on_curve : onEd448Proj ed448ProjId ∧ ed448ProjValid ed448ProjId := by
  simp only [onEd448Proj, ed448ProjValid, ed448ProjId]
  decide

#print axioms ed448ProjId_on_curve

theorem ed448ProjDouble_exact (X Y Z : Int) :
    let R := ed448ProjDouble (X, Y, Z)
    R.1 = 2 * X * Y * (X * X + Y * Y - 2 * (Z * Z)) ∧
      R.2.1 = (X * X + Y * Y) * (X * X - Y * Y) ∧
      R.2.2 = (X * X + Y * Y) * (X * X + Y * Y - 2 * (Z * Z)) := by
  simp only [ed448ProjDouble]
  have hb : (X + Y) * (X + Y) - (X * X + Y * Y) = 2 * X * Y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y X, Int.mul_assoc 2 X Y]
    omega
  have hh : Z * Z + Z * Z = 2 * (Z * Z) := by omega
  rw [hb, hh]
  exact ⟨rfl, trivial, rfl⟩

#print axioms ed448ProjDouble_exact

theorem ed448ProjAdd_exact (X1 Y1 Z1 X2 Y2 Z2 : Int) :
    let R := ed448ProjAdd (X1, Y1, Z1) (X2, Y2, Z2)
    let A := Z1 * Z2
    let B := A * A
    let E := ed448D * (X1 * X2 * (Y1 * Y2))
    R.1 = A * (B - E) * (X1 * Y2 + Y1 * X2) ∧
      R.2.1 = A * (B + E) * (Y1 * Y2 - X1 * X2) ∧
      R.2.2 = (B - E) * (B + E) := by
  simp only [ed448ProjAdd]
  have hE : 39081 * (X1 * X2 * (Y1 * Y2)) = -(ed448D * (X1 * X2 * (Y1 * Y2))) := by
    simp only [ed448D, Int.neg_mul]; omega
  have hF : Z1 * Z2 * (Z1 * Z2) + 39081 * (X1 * X2 * (Y1 * Y2)) =
      Z1 * Z2 * (Z1 * Z2) - ed448D * (X1 * X2 * (Y1 * Y2)) := by rw [hE]; omega
  have hG : Z1 * Z2 * (Z1 * Z2) - 39081 * (X1 * X2 * (Y1 * Y2)) =
      Z1 * Z2 * (Z1 * Z2) + ed448D * (X1 * X2 * (Y1 * Y2)) := by rw [hE]; omega
  have ht1 : (X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2 = X1 * Y2 + Y1 * X2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [hF, hG, ht1]
  exact ⟨rfl, rfl, rfl⟩

#print axioms ed448ProjAdd_exact

theorem ed448ProjNeg_on_curve (P : Int × Int × Int) (hP : onEd448Proj P) :
    onEd448Proj (ed448ProjNeg P) := by
  rcases P with ⟨X, Y, Z⟩
  simp only [onEd448Proj, ed448ProjNeg] at hP ⊢
  have hnx : (-X) * (-X) = X * X := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hdx : ed448D * (-X) * (-X) = ed448D * X * X := by
    rw [Int.mul_assoc ed448D (-X), hnx, ← Int.mul_assoc]
  rw [hnx, hdx]
  exact hP

#print axioms ed448ProjNeg_on_curve

private theorem ed448_double_closure_poly (X Y Z d : Int) :
    let S := X * X + Y * Y
    let D := X * X - Y * Y
    let H := Z * Z
    let J := S - (H + H)
    let X' := ((X + Y) * (X + Y) - S) * J
    let Y' := S * D
    let Z' := S * J
    Z' * Z' * (X' * X' + Y' * Y') - (Z' * Z' * Z' * Z' + d * X' * X' * Y' * Y') =
      4 * S * S * J * J * D * D * (H * S - (H * H + d * X * X * Y * Y)) := by
  let S := X * X + Y * Y
  let D := X * X - Y * Y
  let H := Z * Z
  let J := S - (H + H)
  let P := X * Y
  have h2P : (X + Y) * (X + Y) - S = 2 * P := by
    dsimp only [S, P]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y X]
    omega
  have hP2 : P * P = X * X * Y * Y := by dsimp only [P]; ac_rfl
  have hSD : S * S - D * D = 4 * (P * P) := by
    dsimp only [S, D]
    rw [hP2]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : X * X * (Y * Y) = X * X * Y * Y := by ac_rfl
    have h2 : Y * Y * (X * X) = X * X * Y * Y := by ac_rfl
    rw [h1, h2]
    omega
  have hJ2 : J * J = S * S - 4 * (H * S) + 4 * (H * H) := by
    have h : (S - (H + H)) * (S - (H + H)) = S * S - 4 * (H * S) + 4 * (H * H) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      have hSH : S * H = H * S := Int.mul_comm S H
      rw [hSH]
      omega
    exact h
  have hX' : ((X + Y) * (X + Y) - S) * J = 2 * P * J := by rw [h2P]
  dsimp only
  change (S * J) * (S * J) * ((((X + Y) * (X + Y) - S) * J) * (((X + Y) * (X + Y) - S) * J) + (S * D) * (S * D)) -
      ((S * J) * (S * J) * (S * J) * (S * J) +
        d * (((X + Y) * (X + Y) - S) * J) * (((X + Y) * (X + Y) - S) * J) * (S * D) * (S * D)) =
    4 * S * S * J * J * D * D * (H * S - (H * H + d * X * X * Y * Y))
  rw [hX']
  have hZ2 : (S * J) * (S * J) = (S * S) * (J * J) := by ac_rfl
  have hZ4 : (S * J) * (S * J) * (S * J) * (S * J) = (S * S) * (J * J) * ((S * S) * (J * J)) := by ac_rfl
  have hX'2 : (2 * P * J) * (2 * P * J) = 4 * (P * P) * (J * J) := by
    have h : (2 * P * J) * (2 * P * J) = (2 * 2) * (P * P) * (J * J) := by ac_rfl
    rw [h]; rfl
  have hY'2 : (S * D) * (S * D) = (S * S) * (D * D) := by ac_rfl
  have hdXY' : d * (2 * P * J) * (2 * P * J) * (S * D) * (S * D) =
      (S * S) * (J * J) * (4 * (d * X * X * Y * Y) * (D * D)) := by
    have h1 : d * (2 * P * J) * (2 * P * J) * (S * D) * (S * D) =
        (S * S) * (J * J) * ((2 * 2) * (d * (P * P)) * (D * D)) := by ac_rfl
    have h4 : (2 : Int) * 2 = 4 := rfl
    have hdp : d * (P * P) = d * X * X * Y * Y := by rw [hP2]; ac_rfl
    rw [h1, h4, hdp]
  have hRHS : 4 * S * S * J * J * D * D * (H * S - (H * H + d * X * X * Y * Y)) =
      (S * S) * (J * J) * (4 * (H * S - (H * H + d * X * X * Y * Y)) * (D * D)) := by ac_rfl
  rw [hZ4, hZ2, hX'2, hY'2, hdXY', hRHS,
    ← Int.mul_add ((S * S) * (J * J)), ← Int.mul_sub ((S * S) * (J * J))]
  congr 1
  rw [← hSD]
  have h1 : (S * S - D * D) * (J * J) + S * S * (D * D) - (S * S * (J * J) + 4 * (d * X * X * Y * Y) * (D * D)) =
      (S * S - J * J) * (D * D) - 4 * (d * X * X * Y * Y) * (D * D) := by
    rw [Int.sub_mul (S * S) (D * D) (J * J), Int.sub_mul (S * S) (J * J) (D * D)]
    have hc : D * D * (J * J) = J * J * (D * D) := by ac_rfl
    rw [hc]; omega
  rw [h1, hJ2]
  have h2 : S * S - (S * S - 4 * (H * S) + 4 * (H * H)) = 4 * (H * S) - 4 * (H * H) := by omega
  rw [h2]
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
  omega

theorem ed448ProjDouble_on_curve (P : Int × Int × Int) (hP : onEd448Proj P) :
    onEd448Proj (ed448ProjDouble P) := by
  rcases P with ⟨X, Y, Z⟩
  simp only [onEd448Proj, ed448ProjDouble] at hP ⊢
  have hdiff : ((Z * Z * (X * X + Y * Y)) - (Z * Z * Z * Z + ed448D * X * X * Y * Y)) % ed448P = 0 := by
    rw [Int.sub_emod, hP]
    simp
  have hpoly := ed448_double_closure_poly X Y Z ed448D
  dsimp only at hpoly
  have hZ4 : Z * Z * (Z * Z) = Z * Z * Z * Z := (Int.mul_assoc (Z * Z) Z Z).symm
  rw [hZ4] at hpoly
  have hzero : (((X * X + Y * Y) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
      ((X * X + Y * Y) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
      ((((X + Y) * (X + Y) - (X * X + Y * Y)) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
       (((X + Y) * (X + Y) - (X * X + Y * Y)) * ((X * X + Y * Y) - (Z * Z + Z * Z))) +
       ((X * X + Y * Y) * (X * X - Y * Y)) * ((X * X + Y * Y) * (X * X - Y * Y))) -
      (((X * X + Y * Y) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
       ((X * X + Y * Y) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
       ((X * X + Y * Y) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
       ((X * X + Y * Y) * ((X * X + Y * Y) - (Z * Z + Z * Z))) +
       ed448D *
       (((X + Y) * (X + Y) - (X * X + Y * Y)) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
       (((X + Y) * (X + Y) - (X * X + Y * Y)) * ((X * X + Y * Y) - (Z * Z + Z * Z))) *
       ((X * X + Y * Y) * (X * X - Y * Y)) *
       ((X * X + Y * Y) * (X * X - Y * Y)))) % ed448P = 0 := by
    rw [hpoly, Int.mul_emod, hdiff, Int.mul_zero, Int.zero_emod]
  have heq : ∀ u v : Int, (u - v) % ed448P = 0 → u % ed448P = v % ed448P := by
    intro u v huv
    have hdiv := Int.ediv_add_emod (u - v) ed448P
    rw [huv, Int.add_zero] at hdiv
    have hu : u = v + ed448P * ((u - v) / ed448P) := by omega
    rw [hu, Int.add_mul_emod_self_left]
  exact heq _ _ hzero

#print axioms ed448ProjDouble_on_curve

private theorem ed448_add_master_zero (a b c e : Int) :
    (a * c + b * e) * (a + b) * (c + e) - (a * c - b * e) * (a * c - b * e) -
      a * b * ((c + e) * (c + e)) - c * e * ((a + b) * (a + b)) = 0 := by
  have h1 : (a + b) * (c + e) = (a * c + b * e) + (a * e + b * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a * c + b * e) * (a + b) * (c + e) =
      (a * c + b * e) * (a * c + b * e) + (a * c + b * e) * (a * e + b * c) := by
    rw [Int.mul_assoc, h1, Int.mul_add]
  have h3 : (a * c + b * e) * (a * c + b * e) - (a * c - b * e) * (a * c - b * e) =
      4 * (a * c) * (b * e) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_comm (b * e) (a * c), Int.mul_assoc 4 (a * c) (b * e)]
    omega
  have h4 : a * b * ((c + e) * (c + e)) + c * e * ((a + b) * (a + b)) =
      a * b * (c * c + e * e) + c * e * (a * a + b * b) + 4 * (a * c) * (b * e) := by
    have hce : (c + e) * (c + e) = c * c + e * e + 2 * (c * e) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm e c]; omega
    have hab : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have hcross : a * b * (2 * (c * e)) + c * e * (2 * (a * b)) = 4 * (a * c) * (b * e) := by
      have hre : a * b * (c * e) = (a * c) * (b * e) := by
        rw [Int.mul_assoc a b (c * e), Int.mul_left_comm b c e, ← Int.mul_assoc a c]
      rw [Int.mul_left_comm (a * b) 2 (c * e), Int.mul_left_comm (c * e) 2 (a * b),
        Int.mul_comm (c * e) (a * b), hre, Int.mul_assoc 4 (a * c) (b * e)]
      omega
    rw [hce, hab, Int.mul_add (a * b), Int.mul_add (c * e)]
    omega
  have h5 : (a * c + b * e) * (a * e + b * c) =
      a * b * (c * c + e * e) + c * e * (a * a + b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add (a * b), Int.mul_add (c * e)]
    have t1 : (a * c) * (a * e) = c * e * (a * a) := by
      rw [Int.mul_assoc a c (a * e), Int.mul_left_comm c a e, ← Int.mul_assoc a a, Int.mul_comm (a * a)]
    have t2 : (a * c) * (b * c) = a * b * (c * c) := by
      rw [Int.mul_assoc a c (b * c), Int.mul_left_comm c b c, ← Int.mul_assoc a b]
    have t3 : (b * e) * (a * e) = a * b * (e * e) := by
      rw [Int.mul_assoc b e (a * e), Int.mul_left_comm e a e, ← Int.mul_assoc b a, Int.mul_comm b a]
    have t4 : (b * e) * (b * c) = c * e * (b * b) := by
      rw [Int.mul_assoc b e (b * c), Int.mul_left_comm e b c, ← Int.mul_assoc b b,
        Int.mul_comm (b * b), Int.mul_comm e c]
    rw [t1, t2, t3, t4]
    omega
  omega

private theorem ed448_add_closure_factor (X1 Y1 Z1 X2 Y2 Z2 d : Int) :
    let u1 := X1 * X1; let v1 := Y1 * Y1; let w1 := Z1 * Z1
    let u2 := X2 * X2; let v2 := Y2 * Y2; let w2 := Z2 * Z2
    let A := Z1 * Z2
    let B := A * A
    let C := X1 * X2
    let D := Y1 * Y2
    let E := d * (C * D)
    let F := B - E
    let G := B + E
    let T1 := (X1 + Y1) * (X2 + Y2) - C - D
    let T2 := D - C
    let X3 := (A * F) * T1
    let Y3 := (A * G) * T2
    let Z3 := F * G
    let S1 := w1 * (u1 + v1)
    let S2 := w2 * (u2 + v2)
    Z3 * Z3 * (X3 * X3 + Y3 * Y3) - (Z3 * Z3 * Z3 * Z3 + d * X3 * X3 * Y3 * Y3) =
      (F * F) * (G * G) * (
        (B * B + E * E) * S1 * S2 - (B * B - E * E) * (B * B - E * E)
        - (w1 * w1) * (d * u1 * v1) * (S2 * S2)
        - (w2 * w2) * (d * u2 * v2) * (S1 * S1)) := by
  let u1 := X1 * X1; let v1 := Y1 * Y1; let w1 := Z1 * Z1
  let u2 := X2 * X2; let v2 := Y2 * Y2; let w2 := Z2 * Z2
  let A := Z1 * Z2
  let B := A * A
  let C := X1 * X2
  let D := Y1 * Y2
  let CD := C * D
  let E := d * CD
  let F := B - E
  let G := B + E
  let T1 := (X1 + Y1) * (X2 + Y2) - C - D
  let T2 := D - C
  have hB : B = w1 * w2 := by
    dsimp only [B, A, w1, w2]
    rw [Int.mul_assoc Z1 Z2 (Z1 * Z2), Int.mul_left_comm Z2 Z1 Z2, ← Int.mul_assoc Z1 Z1]
  have hCD2 : CD * CD = (u1 * v1) * (u2 * v2) := by
    dsimp only [CD, C, D, u1, v1, u2, v2]
    have hC2 : (X1 * X2) * (X1 * X2) = (X1 * X1) * (X2 * X2) := by
      rw [Int.mul_assoc, Int.mul_left_comm X2 X1 X2, ← Int.mul_assoc]
    have hD2 : (Y1 * Y2) * (Y1 * Y2) = (Y1 * Y1) * (Y2 * Y2) := by
      rw [Int.mul_assoc, Int.mul_left_comm Y2 Y1 Y2, ← Int.mul_assoc]
    rw [Int.mul_assoc (X1 * X2) (Y1 * Y2), Int.mul_left_comm (Y1 * Y2) (X1 * X2) (Y1 * Y2),
      ← Int.mul_assoc (X1 * X2) (X1 * X2), hC2, hD2]
    rw [Int.mul_assoc (X1 * X1) (X2 * X2), Int.mul_left_comm (X2 * X2) (Y1 * Y1) (Y2 * Y2),
      ← Int.mul_assoc (X1 * X1) (Y1 * Y1)]
  have hT1 : T1 = X1 * Y2 + Y1 * X2 := by
    dsimp only [T1, C, D]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have hT1sq : T1 * T1 = u1 * v2 + v1 * u2 + 2 * CD := by
    rw [hT1, Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : (X1 * Y2) * (X1 * Y2) = u1 * v2 := by
      dsimp only [u1, v2]; rw [Int.mul_assoc, Int.mul_left_comm Y2 X1 Y2, ← Int.mul_assoc]
    have h2 : (Y1 * X2) * (Y1 * X2) = v1 * u2 := by
      dsimp only [v1, u2]; rw [Int.mul_assoc, Int.mul_left_comm X2 Y1 X2, ← Int.mul_assoc]
    have h3 : (X1 * Y2) * (Y1 * X2) = CD := by dsimp only [CD, C, D]; ac_rfl
    have h4 : (Y1 * X2) * (X1 * Y2) = CD := by dsimp only [CD, C, D]; ac_rfl
    rw [h1, h2, h3, h4]
    omega
  have hT2sq : T2 * T2 = v1 * v2 + u1 * u2 - 2 * CD := by
    dsimp only [T2, C, D]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : (Y1 * Y2) * (Y1 * Y2) = v1 * v2 := by
      dsimp only [v1, v2]; rw [Int.mul_assoc, Int.mul_left_comm Y2 Y1 Y2, ← Int.mul_assoc]
    have h2 : (X1 * X2) * (X1 * X2) = u1 * u2 := by
      dsimp only [u1, u2]; rw [Int.mul_assoc, Int.mul_left_comm X2 X1 X2, ← Int.mul_assoc]
    have h3 : (Y1 * Y2) * (X1 * X2) = CD := by
      dsimp only [CD, C, D]; rw [Int.mul_comm]
    have h4 : (X1 * X2) * (Y1 * Y2) = CD := rfl
    rw [h1, h2, h3, h4]
    omega
  have hSumT : T1 * T1 + T2 * T2 = (u1 + v1) * (u2 + v2) := by
    rw [hT1sq, hT2sq, Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have hDiffT : T2 * T2 - T1 * T1 = (v1 - u1) * (v2 - u2) - 4 * CD := by
    rw [hT1sq, hT2sq, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hProdT : T1 * T1 * (T2 * T2) =
      u1 * v1 * ((u2 + v2) * (u2 + v2)) + u2 * v2 * ((u1 + v1) * (u1 + v1))
      - 8 * (CD * CD) + 2 * CD * ((v1 - u1) * (v2 - u2)) := by
    let p := u1 * v2 + v1 * u2
    let q := v1 * v2 + u1 * u2
    have hpq : p * q = u1 * v1 * (u2 * u2 + v2 * v2) + u2 * v2 * (u1 * u1 + v1 * v1) := by
      dsimp only [p, q]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add (u1 * v1), Int.mul_add (u2 * v2)]
      have t1 : (u1 * v2) * (v1 * v2) = u1 * v1 * (v2 * v2) := by
        rw [Int.mul_assoc, Int.mul_left_comm v2 v1 v2, ← Int.mul_assoc]
      have t2 : (u1 * v2) * (u1 * u2) = u2 * v2 * (u1 * u1) := by
        rw [Int.mul_assoc u1 v2 (u1 * u2), Int.mul_left_comm v2 u1 u2, ← Int.mul_assoc u1 u1,
          Int.mul_comm (u1 * u1), Int.mul_comm v2 u2]
      have t3 : (v1 * u2) * (v1 * v2) = u2 * v2 * (v1 * v1) := by
        rw [Int.mul_assoc v1 u2 (v1 * v2), Int.mul_left_comm u2 v1 v2, ← Int.mul_assoc v1 v1,
          Int.mul_comm (v1 * v1)]
      have t4 : (v1 * u2) * (u1 * u2) = u1 * v1 * (u2 * u2) := by
        rw [Int.mul_assoc v1 u2 (u1 * u2), Int.mul_left_comm u2 u1 u2, ← Int.mul_assoc v1 u1,
          Int.mul_comm v1 u1]
      rw [t1, t2, t3, t4]
      omega
    have hqmp : q - p = (v1 - u1) * (v2 - u2) := by
      dsimp only [p, q]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have hsq1 : (u1 + v1) * (u1 + v1) = u1 * u1 + v1 * v1 + 2 * (u1 * v1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v1 u1]; omega
    have hsq2 : (u2 + v2) * (u2 + v2) = u2 * u2 + v2 * v2 + 2 * (u2 * v2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v2 u2]; omega
    rw [hT1sq, hT2sq]
    change (p + 2 * CD) * (q - 2 * CD) = _
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, hpq, hsq1, hsq2,
      Int.mul_add (u1 * v1) (u2 * u2 + v2 * v2), Int.mul_add (u1 * v1) (u2 * u2),
      Int.mul_add (u2 * v2) (u1 * u1 + v1 * v1), Int.mul_add (u2 * v2) (u1 * u1)]
    have hc1 : 2 * CD * q - p * (2 * CD) = 2 * CD * (q - p) := by
      rw [Int.mul_comm p (2 * CD), ← Int.mul_sub]
    have hc2 : (2 * CD) * (2 * CD) = 4 * (CD * CD) := by
      rw [Int.mul_assoc 2 CD (2 * CD), Int.mul_left_comm CD 2 CD, ← Int.mul_assoc 2 2]; rfl
    have hc3 : u1 * v1 * (2 * (u2 * v2)) + u2 * v2 * (2 * (u1 * v1)) = 4 * (CD * CD) := by
      rw [Int.mul_left_comm (u1 * v1) 2 (u2 * v2), Int.mul_left_comm (u2 * v2) 2 (u1 * v1),
        Int.mul_comm (u2 * v2) (u1 * v1), ← hCD2]
      omega
    rw [hc2, ← hqmp, ← hc1]
    omega
  -- Now factor (F*F)*(G*G) from LHS:
  have hZ2 : (F * G) * (F * G) = (F * F) * (G * G) := by ac_rfl
  have hZ4 : (F * G) * (F * G) * (F * G) * (F * G) =
      (F * F) * (G * G) * ((B * B - E * E) * (B * B - E * E)) := by
    rw [Int.mul_assoc ((F * G) * (F * G)), hZ2]
    congr 1
    have hFG : F * G = B * B - E * E := by
      dsimp only [F, G]
      rw [Int.mul_comm (B - E), Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm E B]; omega
    rw [← hZ2, hFG]
  have hX3sq : ((A * F) * T1) * ((A * F) * T1) = B * (F * F) * (T1 * T1) := by dsimp only [B]; ac_rfl
  have hY3sq : ((A * G) * T2) * ((A * G) * T2) = B * (G * G) * (T2 * T2) := by dsimp only [B]; ac_rfl
  have hdXY : d * ((A * F) * T1) * ((A * F) * T1) * ((A * G) * T2) * ((A * G) * T2) =
      (F * F) * (G * G) * (d * (B * B) * (T1 * T1 * (T2 * T2))) := by
    dsimp only [B]; ac_rfl
  dsimp only
  change (F * G) * (F * G) * (((A * F) * T1) * ((A * F) * T1) + ((A * G) * T2) * ((A * G) * T2)) -
      ((F * G) * (F * G) * (F * G) * (F * G) +
        d * ((A * F) * T1) * ((A * F) * T1) * ((A * G) * T2) * ((A * G) * T2)) = _
  rw [hZ4, hZ2, hX3sq, hY3sq, hdXY, ← Int.mul_add ((F * F) * (G * G)),
    ← Int.mul_sub ((F * F) * (G * G))]
  congr 1
  have hFGcomb : B * (F * F) * (T1 * T1) + B * (G * G) * (T2 * T2) =
      (B * B + E * E) * (w1 * (u1 + v1)) * (w2 * (u2 + v2)) +
      2 * (B * B) * E * ((v1 - u1) * (v2 - u2)) - 8 * (B * B) * (d * (CD * CD)) := by
    have hF2 : F * F = (B * B + E * E) - 2 * B * E := by
      dsimp only [F]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm E B, Int.mul_assoc 2 B E]; omega
    have hG2 : G * G = (B * B + E * E) + 2 * B * E := by
      dsimp only [G]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm E B, Int.mul_assoc 2 B E]; omega
    have hsum : B * (B * B + E * E) * (T1 * T1) + B * (B * B + E * E) * (T2 * T2) =
        (B * B + E * E) * (w1 * (u1 + v1)) * (w2 * (u2 + v2)) := by
      rw [← Int.mul_add (B * (B * B + E * E)), hSumT, hB]; ac_rfl
    have hdiff : B * (2 * B * E) * (T2 * T2) - B * (2 * B * E) * (T1 * T1) =
        2 * (B * B) * E * ((v1 - u1) * (v2 - u2)) - 8 * (B * B) * (d * (CD * CD)) := by
      rw [← Int.mul_sub (B * (2 * B * E)), hDiffT, Int.mul_sub]
      have hcoef : B * (2 * B * E) = 2 * (B * B) * E := by ac_rfl
      rw [hcoef]
      congr 1
      have h8 : 2 * (B * B) * E * (4 * CD) = (2 * 4) * (B * B) * (d * (CD * CD)) := by
        dsimp only [E]; ac_rfl
      rw [h8]; rfl
    rw [hF2, hG2, Int.mul_sub B (B * B + E * E) (2 * B * E),
      Int.mul_add B (B * B + E * E) (2 * B * E), Int.sub_mul, Int.add_mul]
    omega
  have hdProdT : d * (B * B) * (T1 * T1 * (T2 * T2)) =
      (w1 * w1) * (d * u1 * v1) * ((w2 * (u2 + v2)) * (w2 * (u2 + v2))) +
      (w2 * w2) * (d * u2 * v2) * ((w1 * (u1 + v1)) * (w1 * (u1 + v1))) -
      8 * (B * B) * (d * (CD * CD)) +
      2 * (B * B) * E * ((v1 - u1) * (v2 - u2)) := by
    rw [hProdT, Int.mul_add, Int.mul_sub, Int.mul_add]
    have hB2 : B * B = (w1 * w1) * (w2 * w2) := by rw [hB]; ac_rfl
    have ht1 : d * (B * B) * (u1 * v1 * ((u2 + v2) * (u2 + v2))) =
        (w1 * w1) * (d * u1 * v1) * ((w2 * (u2 + v2)) * (w2 * (u2 + v2))) := by
      rw [hB2]; ac_rfl
    have ht2 : d * (B * B) * (u2 * v2 * ((u1 + v1) * (u1 + v1))) =
        (w2 * w2) * (d * u2 * v2) * ((w1 * (u1 + v1)) * (w1 * (u1 + v1))) := by
      rw [hB2]; ac_rfl
    have ht3 : d * (B * B) * (8 * (CD * CD)) = 8 * (B * B) * (d * (CD * CD)) := by ac_rfl
    have ht4 : d * (B * B) * (2 * CD * ((v1 - u1) * (v2 - u2))) =
        2 * (B * B) * E * ((v1 - u1) * (v2 - u2)) := by dsimp only [E]; ac_rfl
    rw [ht1, ht2, ht3, ht4]
  have hB2 : B * B = (w1 * w1) * (w2 * w2) := by rw [hB]; ac_rfl
  change B * (F * F) * (T1 * T1) + B * (G * G) * (T2 * T2) -
      ((B * B - E * E) * (B * B - E * E) + d * (B * B) * (T1 * T1 * (T2 * T2))) =
    (B * B + E * E) * (w1 * (u1 + v1)) * (w2 * (u2 + v2)) -
      (B * B - E * E) * (B * B - E * E) -
      (w1 * w1) * (d * u1 * v1) * ((w2 * (u2 + v2)) * (w2 * (u2 + v2))) -
      (w2 * w2) * (d * u2 * v2) * ((w1 * (u1 + v1)) * (w1 * (u1 + v1)))
  rw [hFGcomb, hdProdT]
  omega

theorem ed448ProjAdd_on_curve (P Q : Int × Int × Int)
    (hP : onEd448Proj P) (hQ : onEd448Proj Q) :
    onEd448Proj (ed448ProjAdd P Q) := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  simp only [onEd448Proj, ed448ProjAdd] at hP hQ ⊢
  -- Match ed448ProjAdd (uses e = 39081*(c*d), f = b + e, g = b - e) with E = ed448D*(c*d) = -e.
  have hEneg : ∀ c d : Int, ed448D * (c * d) = -(39081 * (c * d)) := by
    intro c d
    simp only [ed448D, Int.neg_mul]
  have hF : ∀ b c d : Int, b + 39081 * (c * d) = b - ed448D * (c * d) := by
    intro b c d; rw [hEneg]; omega
  have hG : ∀ b c d : Int, b - 39081 * (c * d) = b + ed448D * (c * d) := by
    intro b c d; rw [hEneg]; omega
  rw [hF, hG]
  have hfac := ed448_add_closure_factor X1 Y1 Z1 X2 Y2 Z2 ed448D
  dsimp only at hfac
  let u1 := X1 * X1; let v1 := Y1 * Y1; let w1 := Z1 * Z1
  let u2 := X2 * X2; let v2 := Y2 * Y2; let w2 := Z2 * Z2
  let S1 := w1 * (u1 + v1)
  let S2 := w2 * (u2 + v2)
  let a := w1 * w1
  let b := ed448D * u1 * v1
  let c := w2 * w2
  let e := ed448D * u2 * v2
  have hP' : S1 % ed448P = (a + b) % ed448P := by
    dsimp only [S1, a, b, u1, v1, w1]
    have hZ4 : Z1 * Z1 * (Z1 * Z1) = Z1 * Z1 * Z1 * Z1 := (Int.mul_assoc (Z1 * Z1) Z1 Z1).symm
    have hD1 : ed448D * (X1 * X1) * (Y1 * Y1) = ed448D * X1 * X1 * Y1 * Y1 := by
      rw [← Int.mul_assoc ed448D X1 X1, ← Int.mul_assoc (ed448D * X1 * X1) Y1 Y1]
    rw [hZ4, hD1]
    exact hP
  have hQ' : S2 % ed448P = (c + e) % ed448P := by
    dsimp only [S2, c, e, u2, v2, w2]
    have hZ4 : Z2 * Z2 * (Z2 * Z2) = Z2 * Z2 * Z2 * Z2 := (Int.mul_assoc (Z2 * Z2) Z2 Z2).symm
    have hD2 : ed448D * (X2 * X2) * (Y2 * Y2) = ed448D * X2 * X2 * Y2 * Y2 := by
      rw [← Int.mul_assoc ed448D X2 X2, ← Int.mul_assoc (ed448D * X2 * X2) Y2 Y2]
    rw [hZ4, hD2]
    exact hQ
  have hBB : ((Z1 * Z2) * (Z1 * Z2)) * ((Z1 * Z2) * (Z1 * Z2)) = a * c := by
    dsimp only [a, c, w1, w2]
    have hB : (Z1 * Z2) * (Z1 * Z2) = (Z1 * Z1) * (Z2 * Z2) := by
      rw [Int.mul_assoc, Int.mul_left_comm Z2 Z1 Z2, ← Int.mul_assoc]
    rw [hB, Int.mul_assoc, Int.mul_left_comm (Z2 * Z2) (Z1 * Z1) (Z2 * Z2), ← Int.mul_assoc]
  have hEE : (ed448D * ((X1 * X2) * (Y1 * Y2))) * (ed448D * ((X1 * X2) * (Y1 * Y2))) = b * e := by
    dsimp only [b, e, u1, v1, u2, v2]; ac_rfl
  have hMmod : (((((Z1 * Z2) * (Z1 * Z2)) * ((Z1 * Z2) * (Z1 * Z2)) +
        (ed448D * ((X1 * X2) * (Y1 * Y2))) * (ed448D * ((X1 * X2) * (Y1 * Y2)))) * S1 * S2 -
      (((Z1 * Z2) * (Z1 * Z2)) * ((Z1 * Z2) * (Z1 * Z2)) -
        (ed448D * ((X1 * X2) * (Y1 * Y2))) * (ed448D * ((X1 * X2) * (Y1 * Y2)))) *
      (((Z1 * Z2) * (Z1 * Z2)) * ((Z1 * Z2) * (Z1 * Z2)) -
        (ed448D * ((X1 * X2) * (Y1 * Y2))) * (ed448D * ((X1 * X2) * (Y1 * Y2)))) -
      a * b * (S2 * S2) - c * e * (S1 * S1))) % ed448P = 0 := by
    rw [hBB, hEE]
    have hS12 : (S1 * S2) % ed448P = ((a + b) * (c + e)) % ed448P := by
      rw [Int.mul_emod, hP', hQ', ← Int.mul_emod]
    have hS1sq : (S1 * S1) % ed448P = ((a + b) * (a + b)) % ed448P := by
      rw [Int.mul_emod, hP', ← Int.mul_emod]
    have hS2sq : (S2 * S2) % ed448P = ((c + e) * (c + e)) % ed448P := by
      rw [Int.mul_emod, hQ', ← Int.mul_emod]
    have h1 : ((a * c + b * e) * S1 * S2 - (a * c - b * e) * (a * c - b * e)) % ed448P =
        ((a * c + b * e) * (a + b) * (c + e) - (a * c - b * e) * (a * c - b * e)) % ed448P := by
      rw [Int.sub_emod, Int.mul_assoc (a * c + b * e) S1 S2,
        Int.mul_emod (a * c + b * e) (S1 * S2), hS12, ← Int.mul_emod (a * c + b * e),
        ← Int.mul_assoc (a * c + b * e) (a + b) (c + e), ← Int.sub_emod]
    have h2 : (((a * c + b * e) * S1 * S2 - (a * c - b * e) * (a * c - b * e)) - a * b * (S2 * S2)) % ed448P =
        (((a * c + b * e) * (a + b) * (c + e) - (a * c - b * e) * (a * c - b * e)) - a * b * ((c + e) * (c + e))) % ed448P := by
      rw [Int.sub_emod, h1, Int.mul_emod (a * b) (S2 * S2), hS2sq, ← Int.mul_emod (a * b), ← Int.sub_emod]
    rw [Int.sub_emod _ (c * e * (S1 * S1)), h2, Int.mul_emod (c * e) (S1 * S1), hS1sq,
      ← Int.mul_emod (c * e), ← Int.sub_emod]
    rw [ed448_add_master_zero a b c e]
    rfl
  have hzero : (((((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
      ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2)))) *
     (((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
      ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2)))) *
     (((Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
        ((X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2)) *
       (Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
        ((X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2))) +
      ((Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2))) *
        (Y1 * Y2 - X1 * X2)) *
       (Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2))) *
        (Y1 * Y2 - X1 * X2))))) -
     ((((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
       ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2)))) *
      (((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
       ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2)))) *
      (((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
       ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2)))) *
      (((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
       ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2)))) +
      ed448D *
      (Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
       ((X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2)) *
      (Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) - ed448D * ((X1 * X2) * (Y1 * Y2))) *
       ((X1 + Y1) * (X2 + Y2) - X1 * X2 - Y1 * Y2)) *
      (Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2))) *
       (Y1 * Y2 - X1 * X2)) *
      (Z1 * Z2 * ((Z1 * Z2) * (Z1 * Z2) + ed448D * ((X1 * X2) * (Y1 * Y2))) *
       (Y1 * Y2 - X1 * X2)))) % ed448P = 0 := by
    rw [hfac, Int.mul_emod, hMmod, Int.mul_zero, Int.zero_emod]
  have heq : ∀ u v : Int, (u - v) % ed448P = 0 → u % ed448P = v % ed448P := by
    intro u v huv
    have hdiv := Int.ediv_add_emod (u - v) ed448P
    rw [huv, Int.add_zero] at hdiv
    have hu : u = v + ed448P * ((u - v) / ed448P) := by omega
    rw [hu, Int.add_mul_emod_self_left]
  exact heq _ _ hzero

#print axioms ed448ProjAdd_on_curve

theorem ed448ProjAdd_comm (P Q : Int × Int × Int) :
    ed448ProjAdd P Q = ed448ProjAdd Q P := by
  rcases P with ⟨X1, Y1, Z1⟩
  rcases Q with ⟨X2, Y2, Z2⟩
  simp only [ed448ProjAdd]
  rw [Int.mul_comm Z1 Z2, Int.mul_comm X1 X2, Int.mul_comm Y1 Y2, Int.mul_comm (X1 + Y1) (X2 + Y2)]

#print axioms ed448ProjAdd_comm

theorem ed448ProjDouble_id :
    ed448ProjDouble ed448ProjId = (0, -1, -1) ∧
      ed448ProjEqValid (ed448ProjDouble ed448ProjId) ed448ProjId := by
  simp only [ed448ProjEqValid, ed448ProjValid, ed448ProjEq, ed448ProjDouble, ed448ProjId]
  decide

#print axioms ed448ProjDouble_id

theorem ed448ProjAdd_id_left (P : Int × Int × Int) :
    ed448ProjAdd ed448ProjId P =
      (P.2.2 * (P.2.2 * P.2.2) * P.1,
       P.2.2 * (P.2.2 * P.2.2) * P.2.1,
       (P.2.2 * P.2.2) * (P.2.2 * P.2.2)) ∧
      ed448ProjEq (ed448ProjAdd ed448ProjId P) P ∧
      (P.2.2 = 1 → ed448ProjAdd ed448ProjId P = P ∧ ed448ProjEqValid (ed448ProjAdd ed448ProjId P) P) := by
  rcases P with ⟨X, Y, Z⟩
  have hex : ed448ProjAdd ed448ProjId (X, Y, Z) =
      (Z * (Z * Z) * X, Z * (Z * Z) * Y, (Z * Z) * (Z * Z)) := by
    simp only [ed448ProjAdd, ed448ProjId, Int.one_mul, Int.zero_mul, Int.zero_add,
      Int.mul_zero, Int.add_zero, Int.sub_zero]
    have ht1 : X + Y - Y = X := by omega
    rw [ht1]
  refine ⟨hex, ?_, ?_⟩
  · rw [hex]
    simp only [ed448ProjEq]
    constructor
    · congr 1; ac_rfl
    · congr 1; ac_rfl
  · intro hZ
    subst hZ
    rw [hex]
    simp only [Int.one_mul]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · simp only [ed448ProjValid]; decide
    · simp only [ed448ProjValid]; decide
    · simp only [ed448ProjEq]; exact ⟨trivial, trivial⟩

#print axioms ed448ProjAdd_id_left

theorem ed448ProjAdd_id_right (P : Int × Int × Int) :
    ed448ProjAdd P ed448ProjId =
      (P.2.2 * (P.2.2 * P.2.2) * P.1,
       P.2.2 * (P.2.2 * P.2.2) * P.2.1,
       (P.2.2 * P.2.2) * (P.2.2 * P.2.2)) ∧
      ed448ProjEq (ed448ProjAdd P ed448ProjId) P ∧
      (P.2.2 = 1 → ed448ProjAdd P ed448ProjId = P ∧ ed448ProjEqValid (ed448ProjAdd P ed448ProjId) P) := by
  rw [ed448ProjAdd_comm]
  exact ed448ProjAdd_id_left P

#print axioms ed448ProjAdd_id_right

theorem ed448ProjAdd_neg_cancel (P : Int × Int × Int) (hP : onEd448Proj P) :
    let R := ed448ProjAdd P (ed448ProjNeg P)
    let X := P.1; let Y := P.2.1; let Z := P.2.2
    R.1 = 0 ∧
      R.2.1 % ed448P = R.2.2 % ed448P ∧
      R.2.2 = (Z * Z * (Z * Z) + ed448D * X * X * Y * Y) *
              (Z * Z * (Z * Z) - ed448D * X * X * Y * Y) ∧
      ed448ProjEq R ed448ProjId ∧
      (ed448ProjValid R → ed448ProjEqValid R ed448ProjId) := by
  rcases P with ⟨X, Y, Z⟩
  simp only [onEd448Proj, ed448ProjAdd, ed448ProjNeg] at hP ⊢
  have ht1 : (X + Y) * (-X + Y) - X * -X - Y * Y = 0 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg, Int.mul_comm Y X]
    omega
  have ht2 : Y * Y - X * -X = X * X + Y * Y := by
    rw [Int.mul_neg]; omega
  have hcd : 39081 * (X * -X * (Y * Y)) = ed448D * X * X * Y * Y := by
    simp only [ed448D, Int.mul_neg, Int.neg_mul]
    congr 1; ac_rfl
  have hX0 : Z * Z * (Z * Z * (Z * Z) + 39081 * (X * -X * (Y * Y))) *
      ((X + Y) * (-X + Y) - X * -X - Y * Y) = 0 := by
    rw [ht1, Int.mul_zero]
  have hYZ : (Z * Z * (Z * Z * (Z * Z) - 39081 * (X * -X * (Y * Y))) * (Y * Y - X * -X)) % ed448P =
      ((Z * Z * (Z * Z) + 39081 * (X * -X * (Y * Y))) *
       (Z * Z * (Z * Z) - 39081 * (X * -X * (Y * Y)))) % ed448P := by
    rw [ht2, hcd, Int.mul_right_comm (Z * Z) _ (X * X + Y * Y),
      Int.mul_emod (Z * Z * (X * X + Y * Y)), hP, ← Int.mul_emod]
    congr 1
    have hZ4 : Z * Z * Z * Z = Z * Z * (Z * Z) := by ac_rfl
    rw [hZ4]
  have hZeq : (Z * Z * (Z * Z) + 39081 * (X * -X * (Y * Y))) *
      (Z * Z * (Z * Z) - 39081 * (X * -X * (Y * Y))) =
      (Z * Z * (Z * Z) + ed448D * X * X * Y * Y) *
      (Z * Z * (Z * Z) - ed448D * X * X * Y * Y) := by
    rw [hcd]
  have hEq : ed448ProjEq
      (Z * Z * (Z * Z * (Z * Z) + 39081 * (X * -X * (Y * Y))) * ((X + Y) * (-X + Y) - X * -X - Y * Y),
       Z * Z * (Z * Z * (Z * Z) - 39081 * (X * -X * (Y * Y))) * (Y * Y - X * -X),
       (Z * Z * (Z * Z) + 39081 * (X * -X * (Y * Y))) * (Z * Z * (Z * Z) - 39081 * (X * -X * (Y * Y))))
      ed448ProjId := by
    simp only [ed448ProjEq, ed448ProjId, Int.mul_one, Int.zero_mul, Int.one_mul]
    exact ⟨by rw [hX0], hYZ⟩
  refine ⟨hX0, hYZ, hZeq, hEq, fun hV => ⟨hV, ?_, hEq⟩⟩
  simp only [ed448ProjValid, ed448ProjId]; decide

#print axioms ed448ProjAdd_neg_cancel

-- =============================================================================
-- 5. Small-order 4-torsion subgroup properties and non-torsion witness
-- =============================================================================

private theorem ed448_pm1_sq_mod : ((ed448P - 1) * (ed448P - 1)) % ed448P = 1 % ed448P := by
  have h : (ed448P - 1) * (ed448P - 1) = 1 + ed448P * (ed448P - 2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul,
      Int.mul_sub ed448P ed448P 2, Int.mul_comm ed448P 2]
    omega
  rw [h, Int.add_mul_emod_self_left]

theorem ed448Torsion_on_curve :
    (onEd448Proj (0, 1, 1) ∧ ed448ProjValid (0, 1, 1)) ∧
      (onEd448Proj (0, ed448P - 1, 1) ∧ ed448ProjValid (0, ed448P - 1, 1)) ∧
      (onEd448Proj (1, 0, 1) ∧ ed448ProjValid (1, 0, 1)) ∧
      (onEd448Proj (ed448P - 1, 0, 1) ∧ ed448ProjValid (ed448P - 1, 0, 1)) := by
  have h1 : (1 : Int) % ed448P ≠ 0 := by decide
  refine ⟨⟨by simp [onEd448Proj], h1⟩, ⟨?_, h1⟩, ⟨by simp [onEd448Proj], h1⟩, ⟨?_, h1⟩⟩
  · simp only [onEd448Proj, Int.one_mul, Int.zero_mul, Int.zero_add, Int.mul_zero, Int.add_zero]
    exact ed448_pm1_sq_mod
  · simp only [onEd448Proj, Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_zero]
    exact ed448_pm1_sq_mod

#print axioms ed448Torsion_on_curve

theorem ed448Torsion_distinct :
    ¬ ed448ProjEq (0, 1, 1) (0, ed448P - 1, 1) ∧
      ¬ ed448ProjEq (0, 1, 1) (1, 0, 1) ∧
      ¬ ed448ProjEq (0, 1, 1) (ed448P - 1, 0, 1) ∧
      ¬ ed448ProjEq (0, ed448P - 1, 1) (1, 0, 1) ∧
      ¬ ed448ProjEq (0, ed448P - 1, 1) (ed448P - 1, 0, 1) ∧
      ¬ ed448ProjEq (1, 0, 1) (ed448P - 1, 0, 1) := by
  simp only [ed448ProjEq, Int.mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, h⟩; exact (by decide : (1 : Int) % ed448P ≠ (ed448P - 1) % ed448P) h
  · intro ⟨h, _⟩; exact (by decide : (0 : Int) % ed448P ≠ (1 : Int) % ed448P) h
  · intro ⟨h, _⟩; exact (by decide : (0 : Int) % ed448P ≠ (ed448P - 1) % ed448P) h
  · intro ⟨h, _⟩; exact (by decide : (0 : Int) % ed448P ≠ (1 : Int) % ed448P) h
  · intro ⟨h, _⟩; exact (by decide : (0 : Int) % ed448P ≠ (ed448P - 1) % ed448P) h
  · intro ⟨h, _⟩; exact (by decide : (1 : Int) % ed448P ≠ (ed448P - 1) % ed448P) h

#print axioms ed448Torsion_distinct

theorem ed448Torsion_small_order :
    (ed448ProjIsSmallOrder (0, 1, 1) ∧
      ed448ProjEqValid (ed448ProjDouble (ed448ProjDouble (0, 1, 1))) ed448ProjId) ∧
    (ed448ProjIsSmallOrder (0, ed448P - 1, 1) ∧
      ed448ProjEqValid (ed448ProjDouble (ed448ProjDouble (0, ed448P - 1, 1))) ed448ProjId) ∧
    (ed448ProjIsSmallOrder (1, 0, 1) ∧
      ed448ProjEqValid (ed448ProjDouble (ed448ProjDouble (1, 0, 1))) ed448ProjId) ∧
    (ed448ProjIsSmallOrder (ed448P - 1, 0, 1) ∧
      ed448ProjEqValid (ed448ProjDouble (ed448ProjDouble (ed448P - 1, 0, 1))) ed448ProjId) := by
  have hdbl_mod : ∀ X1 Y1 Z1 X2 Y2 Z2 : Int,
      X1 % ed448P = X2 % ed448P → Y1 % ed448P = Y2 % ed448P → Z1 % ed448P = Z2 % ed448P →
      let d1 := ed448ProjDouble (X1, Y1, Z1)
      let d2 := ed448ProjDouble (X2, Y2, Z2)
      d1.1 % ed448P = d2.1 % ed448P ∧ d1.2.1 % ed448P = d2.2.1 % ed448P ∧ d1.2.2 % ed448P = d2.2.2 % ed448P := by
    intro X1 Y1 Z1 X2 Y2 Z2 hX hY hZ
    simp only [ed448ProjDouble]
    have hXY : (X1 + Y1) % ed448P = (X2 + Y2) % ed448P := by rw [Int.add_emod, Int.add_emod X2, hX, hY]
    have hb : ((X1 + Y1) * (X1 + Y1)) % ed448P = ((X2 + Y2) * (X2 + Y2)) % ed448P := by
      rw [Int.mul_emod, Int.mul_emod (X2 + Y2), hXY]
    have hc : (X1 * X1) % ed448P = (X2 * X2) % ed448P := by rw [Int.mul_emod, Int.mul_emod X2, hX]
    have hd : (Y1 * Y1) % ed448P = (Y2 * Y2) % ed448P := by rw [Int.mul_emod, Int.mul_emod Y2, hY]
    have he : (X1 * X1 + Y1 * Y1) % ed448P = (X2 * X2 + Y2 * Y2) % ed448P := by
      rw [Int.add_emod, Int.add_emod (X2 * X2), hc, hd]
    have hh : (Z1 * Z1) % ed448P = (Z2 * Z2) % ed448P := by rw [Int.mul_emod, Int.mul_emod Z2, hZ]
    have hj : (X1 * X1 + Y1 * Y1 - (Z1 * Z1 + Z1 * Z1)) % ed448P =
        (X2 * X2 + Y2 * Y2 - (Z2 * Z2 + Z2 * Z2)) % ed448P := by
      rw [Int.sub_emod, Int.sub_emod (X2 * X2 + Y2 * Y2), he, Int.add_emod (Z1 * Z1),
        Int.add_emod (Z2 * Z2), hh]
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.mul_emod, Int.mul_emod (_ - _), Int.sub_emod, Int.sub_emod ((X2 + Y2) * (X2 + Y2)), hb, he, hj]
    · rw [Int.mul_emod, Int.mul_emod (X2 * X2 + Y2 * Y2), he, Int.sub_emod, Int.sub_emod (X2 * X2), hc, hd]
    · rw [Int.mul_emod, Int.mul_emod (X2 * X2 + Y2 * Y2), he, hj]
  have hpm1 : (ed448P - 1) % ed448P = (-1 : Int) % ed448P := by
    have h : ed448P - 1 = (-1) + ed448P * 1 := by omega
    rw [h, Int.add_mul_emod_self_left]
  have hidV : ed448ProjValid ed448ProjId := by simp only [ed448ProjValid, ed448ProjId]; decide
  have hfromSmall : ∀ P : Int × Int × Int,
      ed448ProjIsSmallOrder P → ed448ProjValid (ed448ProjDouble (ed448ProjDouble P)) →
      ed448ProjEqValid (ed448ProjDouble (ed448ProjDouble P)) ed448ProjId := by
    intro P ⟨h1, h2⟩ hV
    refine ⟨hV, hidV, ?_⟩
    simp only [ed448ProjEq, ed448ProjId, Int.mul_one, Int.zero_mul, Int.one_mul]
    exact ⟨h1, h2⟩
  have h01 : ed448ProjIsSmallOrder (0, 1, 1) ∧ ed448ProjValid (ed448ProjDouble (ed448ProjDouble (0, 1, 1))) := by
    simp only [ed448ProjIsSmallOrder, ed448ProjValid, ed448ProjDouble]; decide
  have h0m1 : ed448ProjIsSmallOrder (0, -1, 1) ∧ ed448ProjValid (ed448ProjDouble (ed448ProjDouble (0, -1, 1))) := by
    simp only [ed448ProjIsSmallOrder, ed448ProjValid, ed448ProjDouble]; decide
  have h10 : ed448ProjIsSmallOrder (1, 0, 1) ∧ ed448ProjValid (ed448ProjDouble (ed448ProjDouble (1, 0, 1))) := by
    simp only [ed448ProjIsSmallOrder, ed448ProjValid, ed448ProjDouble]; decide
  have hm10 : ed448ProjIsSmallOrder (-1, 0, 1) ∧ ed448ProjValid (ed448ProjDouble (ed448ProjDouble (-1, 0, 1))) := by
    simp only [ed448ProjIsSmallOrder, ed448ProjValid, ed448ProjDouble]; decide
  have h0p : ed448ProjIsSmallOrder (0, ed448P - 1, 1) ∧
      ed448ProjValid (ed448ProjDouble (ed448ProjDouble (0, ed448P - 1, 1))) := by
    have d1 := hdbl_mod 0 (ed448P - 1) 1 0 (-1) 1 rfl hpm1 rfl
    have d2 := hdbl_mod _ _ _ _ _ _ d1.1 d1.2.1 d1.2.2
    simp only [ed448ProjIsSmallOrder, ed448ProjValid] at h0m1 ⊢
    rw [d2.1, d2.2.1, d2.2.2]
    exact h0m1
  have hp0 : ed448ProjIsSmallOrder (ed448P - 1, 0, 1) ∧
      ed448ProjValid (ed448ProjDouble (ed448ProjDouble (ed448P - 1, 0, 1))) := by
    have d1 := hdbl_mod (ed448P - 1) 0 1 (-1) 0 1 hpm1 rfl rfl
    have d2 := hdbl_mod _ _ _ _ _ _ d1.1 d1.2.1 d1.2.2
    simp only [ed448ProjIsSmallOrder, ed448ProjValid] at hm10 ⊢
    rw [d2.1, d2.2.1, d2.2.2]
    exact hm10
  exact ⟨⟨h01.1, hfromSmall _ h01.1 h01.2⟩, ⟨h0p.1, hfromSmall _ h0p.1 h0p.2⟩,
    ⟨h10.1, hfromSmall _ h10.1 h10.2⟩, ⟨hp0.1, hfromSmall _ hp0.1 hp0.2⟩⟩

#print axioms ed448Torsion_small_order

theorem ed448Torsion_order_structure :
    ed448ProjEqValid (ed448ProjDouble (0, ed448P - 1, 1)) ed448ProjId ∧
      ed448ProjEqValid (ed448ProjDouble (1, 0, 1)) (0, ed448P - 1, 1) ∧
      ed448ProjEqValid (ed448ProjDouble (ed448P - 1, 0, 1)) (0, ed448P - 1, 1) := by
  have hpm1 : (ed448P - 1) % ed448P = (-1 : Int) % ed448P := by
    have h : ed448P - 1 = (-1) + ed448P * 1 := by omega
    rw [h, Int.add_mul_emod_self_left]
  have hj : ((ed448P - 1) * (ed448P - 1) - (1 + 1)) % ed448P = (-1 : Int) % ed448P := by
    have h : (ed448P - 1) * (ed448P - 1) - (1 + 1) = (-1) + ed448P * (ed448P - 2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul,
        Int.mul_sub ed448P ed448P 2, Int.mul_comm ed448P 2]
      omega
    rw [h, Int.add_mul_emod_self_left]
  have hneg_sq : (-((ed448P - 1) * (ed448P - 1))) % ed448P = (-1 : Int) % ed448P := by
    have h : -((ed448P - 1) * (ed448P - 1)) = (-1) + ed448P * (2 - ed448P) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul,
        Int.mul_sub ed448P 2 ed448P, Int.mul_comm ed448P 2]
      omega
    rw [h, Int.add_mul_emod_self_left]
  have h1V : (1 : Int) % ed448P ≠ 0 := by decide
  have hm1V : (-1 : Int) % ed448P ≠ 0 := by decide
  have hZprodV : (((ed448P - 1) * (ed448P - 1)) * ((ed448P - 1) * (ed448P - 1) - (1 + 1))) % ed448P ≠ 0 := by
    rw [Int.mul_emod, ed448_pm1_sq_mod, hj]
    decide
  refine ⟨⟨?_, h1V, ?_⟩, ⟨?_, h1V, ?_⟩, ⟨?_, h1V, ?_⟩⟩
  · simp only [ed448ProjValid, ed448ProjDouble, Int.zero_mul, Int.zero_add, Int.one_mul]
    exact hZprodV
  · simp only [ed448ProjEq, ed448ProjDouble, ed448ProjId, Int.zero_add, Int.zero_mul,
      Int.mul_zero, Int.one_mul, Int.mul_one, Int.sub_self, Int.zero_sub]
    refine ⟨trivial, ?_⟩
    rw [Int.mul_emod ((ed448P - 1) * (ed448P - 1)), Int.mul_emod ((ed448P - 1) * (ed448P - 1)),
      ed448_pm1_sq_mod, hneg_sq, hj]
  · simp only [ed448ProjValid, ed448ProjDouble, Int.zero_mul, Int.add_zero, Int.one_mul]
    exact hm1V
  · simp only [ed448ProjEq, ed448ProjDouble, Int.add_zero, Int.zero_mul, Int.mul_zero,
      Int.one_mul, Int.mul_one, Int.sub_zero, Int.sub_self]
    refine ⟨trivial, ?_⟩
    have h : (1 : Int) - (1 + 1) = -1 := rfl
    rw [h, Int.mul_comm (ed448P - 1) (-1), Int.neg_mul, Int.one_mul]
    have h2 : -(ed448P - 1) = 1 + ed448P * (-1) := by omega
    rw [h2, Int.add_mul_emod_self_left]
  · simp only [ed448ProjValid, ed448ProjDouble, Int.zero_mul, Int.add_zero, Int.one_mul]
    exact hZprodV
  · simp only [ed448ProjEq, ed448ProjDouble, Int.add_zero, Int.zero_mul, Int.mul_zero,
      Int.one_mul, Int.mul_one, Int.sub_zero, Int.sub_self]
    refine ⟨trivial, ?_⟩
    rw [Int.mul_emod ((ed448P - 1) * (ed448P - 1)), ed448_pm1_sq_mod, ← Int.mul_emod]
    rw [Int.mul_emod (ed448P - 1), hpm1, Int.mul_emod ((ed448P - 1) * (ed448P - 1)),
      ed448_pm1_sq_mod, hj]
    decide

#print axioms ed448Torsion_order_structure

theorem ed448Basepoint_valid_non_torsion :
    onEd448Proj ed448Basepoint ∧
      ed448ProjValid ed448Basepoint ∧
      ed448ProjValid (ed448ProjDouble ed448Basepoint) ∧
      ed448ProjValid (ed448ProjDouble (ed448ProjDouble ed448Basepoint)) ∧
      ¬ ed448ProjIsSmallOrder ed448Basepoint ∧
      ed448ProjEqValid (ed448ProjAdd ed448Basepoint (ed448ProjNeg ed448Basepoint)) ed448ProjId ∧
      ed448ProjValid (ed448ProjAdd ed448Basepoint (ed448ProjDouble ed448Basepoint)) := by
  have hOn : onEd448Proj ed448Basepoint := by
    simp only [onEd448Proj, ed448Basepoint]; decide
  have hNegValid : ed448ProjValid (ed448ProjAdd ed448Basepoint (ed448ProjNeg ed448Basepoint)) := by
    simp only [ed448ProjValid, ed448ProjAdd, ed448ProjNeg, ed448Basepoint]; decide
  have hNegEq := (ed448ProjAdd_neg_cancel ed448Basepoint hOn).2.2.2.2 hNegValid
  refine ⟨hOn, ?_, ?_, ?_, ?_, hNegEq, ?_⟩
  · simp only [ed448ProjValid, ed448Basepoint]; decide
  · simp only [ed448ProjValid, ed448ProjDouble, ed448Basepoint]; decide
  · simp only [ed448ProjValid, ed448ProjDouble, ed448Basepoint]; decide
  · intro ⟨hX, _⟩
    have hne : (ed448ProjDouble (ed448ProjDouble ed448Basepoint)).1 % ed448P ≠ 0 := by
      simp only [ed448ProjDouble, ed448Basepoint]; decide
    exact hne hX
  · simp only [ed448ProjValid, ed448ProjAdd, ed448ProjDouble, ed448Basepoint]; decide

#print axioms ed448Basepoint_valid_non_torsion

-- =============================================================================
-- 6. Signed MLSB-set comb recoding invariant (matching internal/ed448/comb.go)
-- =============================================================================

def combBase112 : Nat := 2 ^ 112
def combMask112 : Nat := combBase112 - 1
def combBound446 : Nat := 2 ^ 110 * combBase112 * combBase112 * combBase112

def combBit (x i : Nat) : Nat := (x / 2 ^ i) % 2

def combSign (d i : Nat) : Int :=
  if combBit d i = 1 then 1 else -1

-- Exact non-extended MLSB-set signed comb recoding matching recodeMLSBComb (internal/ed448/comb.go).
-- Returns (d, b1, b2, b3, c3) for an odd 446-bit scalar s.
def combRecodeMLSB (s : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let d := ((s / 2) % 2 ^ 111) + 2 ^ 111
  let notD := combMask112 - d
  let s1 := (s / combBase112) % combBase112
  let s2 := (s / (combBase112 * combBase112)) % combBase112
  let s3 := (s / (combBase112 * combBase112 * combBase112)) % combBase112
  let u1 := (s1 + notD) % combBase112
  let c1 := (s1 + notD) / combBase112
  let b1 := u1 ^^^ notD
  let u2 := (s2 + notD + c1) % combBase112
  let c2 := (s2 + notD + c1) / combBase112
  let b2 := u2 ^^^ notD
  let u3 := (s3 + notD + c2) % combBase112
  let c3 := (s3 + notD + c2) / combBase112
  let b3 := u3 ^^^ notD
  (d, b1, b2, b3, c3)

-- Column-by-column comb evaluation matching the loop in scalarBaseMultCombHalf (internal/ed448/comb.go):
-- sum_{i=0}^{n-1} sigma_i * (1 + b1_i * 2^112 + b2_i * 2^224 + b3_i * 2^336) * 2^i.
def combColumnSum (n d b1 b2 b3 : Nat) : Int :=
  match n with
  | 0 => 0
  | k + 1 =>
    let digit : Int :=
      1
      + (combBit b1 k : Int) * (combBase112 : Int)
      + (combBit b2 k : Int) * ((combBase112 * combBase112 : Nat) : Int)
      + (combBit b3 k : Int) * ((combBase112 * combBase112 * combBase112 : Nat) : Int)
    combColumnSum k d b1 b2 b3 + combSign d k * digit * ((2 ^ k : Nat) : Int)

def combSignPlaneEval : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, d => combSignPlaneEval k d + combSign d k * ((2 ^ k : Nat) : Int)

def combPlaneSignedEval : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | k + 1, d, b => combPlaneSignedEval k d b + combSign d k * (combBit b k : Int) * ((2 ^ k : Nat) : Int)

private theorem combBit_complement_sum {n x y : Nat} (hsum : x + y = 2 ^ n - 1)
    (k : Nat) (hk : k < n) :
    combBit x k + combBit y k = 1 := by
  induction n generalizing x y k with
  | zero => omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow_pos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
    have hdm_x := Nat.div_add_mod x 2
    have hdm_y := Nat.div_add_mod y 2
    have hmx : x % 2 < 2 := Nat.mod_lt x (by decide)
    have hmy : y % 2 < 2 := Nat.mod_lt y (by decide)
    have hmod_sum : x % 2 + y % 2 = 1 := by omega
    have hdiv_sum : x / 2 + y / 2 = 2 ^ m - 1 := by omega
    cases k with
    | zero =>
      simp only [combBit, Nat.pow_zero, Nat.div_one]
      exact hmod_sum
    | succ j =>
      simp only [combBit]
      have hdiv : ∀ z : Nat, z / 2 ^ (j + 1) = (z / 2) / 2 ^ j := by
        intro z
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
      rw [hdiv x, hdiv y]
      exact ih hdiv_sum j (by omega)

private theorem combBit_xor (u v k : Nat) :
    combBit (u ^^^ v) k = (combBit u k + combBit v k) % 2 := by
  have ht := Nat.testBit_xor u v k
  have htb : ∀ z : Nat, z.testBit k = decide (combBit z k = 1) := by
    intro z
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, combBit]
    have hlt : (z / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : (z / 2 ^ k) % 2 = 1
    · simp [h]
    · have h0 : (z / 2 ^ k) % 2 = 0 := by omega
      simp [h0]
  rw [htb (u ^^^ v), htb u, htb v] at ht
  have hu : combBit u k < 2 := Nat.mod_lt _ (by decide)
  have hv : combBit v k < 2 := Nat.mod_lt _ (by decide)
  have huv : combBit (u ^^^ v) k < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : combBit u k = 1 <;> by_cases h2 : combBit v k = 1 <;>
    simp [h1, h2] at ht <;> omega

private theorem combBit_mod_pow2 (x n : Nat) :
    x % 2 ^ (n + 1) = x % 2 ^ n + combBit x n * 2 ^ n := by
  have h1 : x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod x (2 ^ n)).symm
  have h2 : x / 2 ^ n = 2 * ((x / 2 ^ n) / 2) + combBit x n := (Nat.div_add_mod (x / 2 ^ n) 2).symm
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have h3 : x = 2 ^ (n + 1) * ((x / 2 ^ n) / 2) + (x % 2 ^ n + combBit x n * 2 ^ n) := by
    have ha : 2 ^ n * (2 * ((x / 2 ^ n) / 2) + combBit x n) =
        2 ^ (n + 1) * ((x / 2 ^ n) / 2) + combBit x n * 2 ^ n := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow, Nat.mul_comm (2 ^ n) (combBit x n)]
    rw [← h2] at ha
    omega
  have hlt1 : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.pow_pos (by decide))
  have hlt2 : combBit x n < 2 := Nat.mod_lt _ (by decide)
  have hlt : x % 2 ^ n + combBit x n * 2 ^ n < 2 ^ (n + 1) := by
    have hle : combBit x n ≤ 1 := by omega
    have hmul : combBit x n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hle
    rw [Nat.one_mul] at hmul
    omega
  have hm := Nat.mul_add_mod (2 ^ (n + 1)) ((x / 2 ^ n) / 2) (x % 2 ^ n + combBit x n * 2 ^ n)
  rw [← h3, Nat.mod_eq_of_lt hlt] at hm
  exact hm

private theorem combSignPlaneEval_eq (n d : Nat) :
    combSignPlaneEval n d = 2 * ((d % 2 ^ n : Nat) : Int) - (((2 ^ n : Nat) : Int) - 1) := by
  induction n with
  | zero =>
    simp [combSignPlaneEval]
  | succ k ih =>
    simp only [combSignPlaneEval, ih, combBit_mod_pow2 d k]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hbit : combBit d k < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : combBit d k = 1
    · simp only [combSign, h1, ite_true, Nat.one_mul, hpow, Int.ofNat_add, Int.ofNat_mul]
      omega
    · have h0 : combBit d k = 0 := by omega
      have h01 : (if (0 : Nat) = 1 then (1 : Int) else -1) = -1 := rfl
      simp only [combSign, h0, h01, Nat.zero_mul, Nat.add_zero, hpow, Int.ofNat_mul]
      omega

private theorem combPlaneSignedEval_xor {N : Nat} (n d notD u : Nat)
    (hn : n ≤ N) (hcomp : d + notD = 2 ^ N - 1) :
    combPlaneSignedEval n d (u ^^^ notD) = ((u % 2 ^ n : Nat) : Int) - ((notD % 2 ^ n : Nat) : Int) := by
  induction n with
  | zero =>
    simp [combPlaneSignedEval]
  | succ k ih =>
    simp only [combPlaneSignedEval, ih (by omega), combBit_mod_pow2 u k, combBit_mod_pow2 notD k]
    have hsum := combBit_complement_sum hcomp k (by omega)
    have hxor := combBit_xor u notD k
    have hu : combBit u k < 2 := Nat.mod_lt _ (by decide)
    have hd : combBit d k < 2 := Nat.mod_lt _ (by decide)
    have hnd : combBit notD k < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : combBit d k = 1
    · have hnd0 : combBit notD k = 0 := by omega
      have hxor_eq : combBit (u ^^^ notD) k = combBit u k := by
        rw [hxor, hnd0, Nat.add_zero, Nat.mod_eq_of_lt hu]
      simp only [combSign, h1, ite_true, hnd0, hxor_eq, Int.one_mul, Nat.zero_mul, Nat.add_zero,
        Int.ofNat_add, Int.ofNat_mul]
      omega
    · have hd0 : combBit d k = 0 := by omega
      have hnd1 : combBit notD k = 1 := by omega
      have hxor_eq : combBit (u ^^^ notD) k = 1 - combBit u k := by
        rw [hxor, hnd1]; omega
      have h01 : (if (0 : Nat) = 1 then (1 : Int) else -1) = -1 := rfl
      simp only [combSign, hd0, h01, hnd1, hxor_eq, Nat.one_mul, Int.ofNat_add]
      by_cases hu0 : combBit u k = 0
      · simp only [hu0, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
        omega
      · have hu1 : combBit u k = 1 := by omega
        simp only [hu1, Nat.sub_self, Nat.one_mul, Int.ofNat_add]
        omega

private theorem combColumnSum_split (n d b1 b2 b3 : Nat) :
    combColumnSum n d b1 b2 b3 =
      combSignPlaneEval n d
      + combPlaneSignedEval n d b1 * (combBase112 : Int)
      + combPlaneSignedEval n d b2 * ((combBase112 * combBase112 : Nat) : Int)
      + combPlaneSignedEval n d b3 * ((combBase112 * combBase112 * combBase112 : Nat) : Int) := by
  induction n with
  | zero =>
    simp [combColumnSum, combSignPlaneEval, combPlaneSignedEval]
  | succ k ih =>
    simp only [combColumnSum, combSignPlaneEval, combPlaneSignedEval, ih]
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    have hre : ∀ s b B p : Int, s * (b * B) * p = s * b * p * B := fun _ _ _ _ => by ac_rfl
    rw [hre, hre, hre]
    omega

theorem ed448Comb_bound_eq_pow446 : combBound446 = 2 ^ 222 * 2 ^ 224 := rfl

#print axioms ed448Comb_bound_eq_pow446

private theorem comb_no_carry_gen (B110 B111 B mask s : Nat)
    (h110 : 0 < B110) (h111 : B111 = 2 * B110) (hB : B = 2 * B111) (hmask : mask = B - 1)
    (hs : s < B110 * B * B * B) :
    let d := (s / 2) % B111 + B111
    let notD := mask - d
    let s1 := (s / B) % B
    let s2 := (s / (B * B)) % B
    let s3 := (s / (B * B * B)) % B
    let c1 := (s1 + notD) / B
    let c2 := (s2 + notD + c1) / B
    (s3 + notD + c2) / B = 0 := by
  have hBpos : 0 < B := by omega
  have hBBB : B110 * B * B * B = (B * B * B) * B110 := by ac_rfl
  have hs3_lt : s / (B * B * B) < B110 :=
    Nat.div_lt_of_lt_mul (by rw [← hBBB]; exact hs)
  have hs3_mod : (s / (B * B * B)) % B < B110 := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact hs3_lt
  have hnotD_lt : mask - ((s / 2) % B111 + B111) < B111 := by omega
  have hs1_lt : (s / B) % B < B := Nat.mod_lt _ hBpos
  have hs2_lt : (s / (B * B)) % B < B := Nat.mod_lt _ hBpos
  have hc1_le : ((s / B) % B + (mask - ((s / 2) % B111 + B111))) / B ≤ 1 := by
    have hlt2 : ((s / B) % B + (mask - ((s / 2) % B111 + B111))) / B < 2 :=
      Nat.div_lt_of_lt_mul (by omega)
    omega
  have hc2_le : ((s / (B * B)) % B + (mask - ((s / 2) % B111 + B111)) +
      ((s / B) % B + (mask - ((s / 2) % B111 + B111))) / B) / B ≤ 1 := by
    have hlt2 : ((s / (B * B)) % B + (mask - ((s / 2) % B111 + B111)) +
        ((s / B) % B + (mask - ((s / 2) % B111 + B111))) / B) / B < 2 :=
      Nat.div_lt_of_lt_mul (by omega)
    omega
  exact Nat.div_eq_of_lt (by omega)

theorem ed448Comb_recode_no_carry (s : Nat) (hs : s < combBound446) :
    (combRecodeMLSB s).2.2.2.2 = 0 :=
  comb_no_carry_gen (2 ^ 110) (2 ^ 111) combBase112 combMask112 s
    (Nat.pow_pos (by decide)) rfl rfl rfl hs

#print axioms ed448Comb_recode_no_carry

private theorem comb_reconstruct_alg (B B111 B110 s : Nat)
    (h110 : 0 < B110) (h111 : B111 = 2 * B110) (hB : B = 2 * B111)
    (hs : s < B110 * B * B * B) (hodd : s % 2 = 1) :
    let d := (s / 2) % B111 + B111
    let notD := (B - 1) - d
    let s1 := (s / B) % B
    let s2 := (s / (B * B)) % B
    let s3 := (s / (B * B * B)) % B
    let u1 := (s1 + notD) % B
    let c1 := (s1 + notD) / B
    let u2 := (s2 + notD + c1) % B
    let c2 := (s2 + notD + c1) / B
    let u3 := (s3 + notD + c2) % B
    (2 * (d : Int) - ((B : Int) - 1))
      + ((u1 : Int) - (notD : Int)) * (B : Int)
      + ((u2 : Int) - (notD : Int)) * ((B * B : Nat) : Int)
      + ((u3 : Int) - (notD : Int)) * ((B * B * B : Nat) : Int) = (s : Int) := by
  have hc3 := comb_no_carry_gen B110 B111 B (B - 1) s h110 h111 hB rfl hs
  dsimp only at hc3 ⊢
  let d := (s / 2) % B111 + B111
  let notD := (B - 1) - d
  let s0 := s % B
  let s1 := (s / B) % B
  let s2 := (s / (B * B)) % B
  let s3 := (s / (B * B * B)) % B
  let u1 := (s1 + notD) % B
  let c1 := (s1 + notD) / B
  let u2 := (s2 + notD + c1) % B
  let c2 := (s2 + notD + c1) / B
  let u3 := (s3 + notD + c2) % B
  have hBpos : 0 < B := by omega
  have hs0_eq : 2 * (d : Int) - ((B : Int) - 1) = (s0 : Int) := by
    have hdm : s % B = 2 * ((s / 2) % B111) + 1 := by
      have h1 : s = 2 * (s / 2) + 1 := by omega
      have h2 : s / 2 = B111 * ((s / 2) / B111) + (s / 2) % B111 :=
        (Nat.div_add_mod (s / 2) B111).symm
      have h3 : s = B * ((s / 2) / B111) + (2 * ((s / 2) % B111) + 1) := by
        have ha : 2 * (B111 * ((s / 2) / B111) + (s / 2) % B111) =
            B * ((s / 2) / B111) + 2 * ((s / 2) % B111) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← hB]
        rw [← h2] at ha
        omega
      have hlt : 2 * ((s / 2) % B111) + 1 < B := by
        have hm : (s / 2) % B111 < B111 := Nat.mod_lt _ (by omega)
        omega
      have hm := Nat.mul_add_mod B ((s / 2) / B111) (2 * ((s / 2) % B111) + 1)
      rw [← h3, Nat.mod_eq_of_lt hlt] at hm
      exact hm
    dsimp only [s0, d]
    rw [hdm, hB]
    omega
  have hdiv1 : u1 + c1 * B = s1 + notD := by
    dsimp only [u1, c1]; rw [Nat.mul_comm c1 B]; exact Nat.mod_add_div _ _
  have hdiv2 : u2 + c2 * B = s2 + notD + c1 := by
    dsimp only [u2, c2]; rw [Nat.mul_comm c2 B]; exact Nat.mod_add_div _ _
  have hdiv3 : u3 = s3 + notD + c2 := by
    dsimp only [u3]
    have hdm := Nat.div_add_mod (s3 + notD + c2) B
    rw [hc3, Nat.mul_zero, Nat.zero_add] at hdm
    exact hdm
  have hs_decomp : s = s0 + s1 * B + s2 * (B * B) + s3 * (B * B * B) := by
    have h1 : s = s % B + B * (s / B) := (Nat.mod_add_div s B).symm
    have h2 : s / B = (s / B) % B + B * (s / (B * B)) := by
      have h := (Nat.mod_add_div (s / B) B).symm
      rw [Nat.div_div_eq_div_mul] at h
      exact h
    have hBBB : B110 * B * B * B = (B * B * B) * B110 := by ac_rfl
    have htop0 : s / (B * B * B) < B := by
      have hdiv_lt : s / (B * B * B) < B110 :=
        Nat.div_lt_of_lt_mul (by rw [← hBBB]; exact hs)
      omega
    have hs3_eq : s3 = s / (B * B * B) := Nat.mod_eq_of_lt htop0
    have h3 : s / (B * B) = (s / (B * B)) % B + B * s3 := by
      have h := (Nat.mod_add_div (s / (B * B)) B).symm
      rw [Nat.div_div_eq_div_mul, ← hs3_eq] at h
      exact h
    have hcomb : s = s0 + B * (s1 + B * (s2 + B * s3)) := by
      dsimp only [s0, s1, s2]
      rw [← h3, ← h2, ← h1]
    rw [hcomb]
    rw [Nat.mul_add B, Nat.mul_add B, Nat.mul_add B]
    have m1 : B * s1 = s1 * B := by ac_rfl
    have m2 : B * (B * s2) = s2 * (B * B) := by ac_rfl
    have m3 : B * (B * (B * s3)) = s3 * (B * B * B) := by ac_rfl
    rw [m1, m2, m3]
    omega
  have he1 : (u1 : Int) - (notD : Int) = (s1 : Int) - (c1 : Int) * (B : Int) := by
    have h : ((u1 + c1 * B : Nat) : Int) = ((s1 + notD : Nat) : Int) := congrArg Nat.cast hdiv1
    simp only [Int.ofNat_add, Int.ofNat_mul] at h
    omega
  have he2 : (u2 : Int) - (notD : Int) = (s2 : Int) + (c1 : Int) - (c2 : Int) * (B : Int) := by
    have h : ((u2 + c2 * B : Nat) : Int) = ((s2 + notD + c1 : Nat) : Int) := congrArg Nat.cast hdiv2
    simp only [Int.ofNat_add, Int.ofNat_mul] at h
    omega
  have he3 : (u3 : Int) - (notD : Int) = (s3 : Int) + (c2 : Int) := by
    have h : (u3 : Int) = ((s3 + notD + c2 : Nat) : Int) := congrArg Nat.cast hdiv3
    simp only [Int.ofNat_add] at h
    omega
  change (2 * (d : Int) - ((B : Int) - 1))
    + ((u1 : Int) - (notD : Int)) * (B : Int)
    + ((u2 : Int) - (notD : Int)) * ((B * B : Nat) : Int)
    + ((u3 : Int) - (notD : Int)) * ((B * B * B : Nat) : Int) = (s : Int)
  rw [hs0_eq, hs_decomp, he1, he2, he3]
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.sub_mul, Int.add_mul]
  have k1 : (c1 : Int) * (B : Int) * (B : Int) = (c1 : Int) * ((B : Int) * (B : Int)) := by ac_rfl
  have k2 : (c2 : Int) * (B : Int) * ((B : Int) * (B : Int)) = (c2 : Int) * ((B : Int) * (B : Int) * (B : Int)) := by ac_rfl
  rw [k1, k2]
  omega

theorem ed448Comb_recode_reconstruct (s : Nat) (hs : s < combBound446) (hodd : s % 2 = 1) :
    let r := combRecodeMLSB s
    r.2.2.2.2 = 0 ∧ combColumnSum 112 r.1 r.2.1 r.2.2.1 r.2.2.2.1 = (s : Int) := by
  have hc3 := ed448Comb_recode_no_carry s hs
  refine ⟨hc3, ?_⟩
  simp only [combRecodeMLSB]
  let B := combBase112
  let d := (s / 2) % 2 ^ 111 + 2 ^ 111
  let notD := combMask112 - d
  let s1 := (s / B) % B
  let s2 := (s / (B * B)) % B
  let s3 := (s / (B * B * B)) % B
  let u1 := (s1 + notD) % B
  let c1 := (s1 + notD) / B
  let u2 := (s2 + notD + c1) % B
  let c2 := (s2 + notD + c1) / B
  let u3 := (s3 + notD + c2) % B
  have h111 : 2 ^ 111 = 2 * 2 ^ 110 := rfl
  have hB : B = 2 * 2 ^ 111 := rfl
  have hd_lt : d < B := by
    have h1 : (s / 2) % 2 ^ 111 < 2 ^ 111 := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h2 : d < 2 * 2 ^ 111 := by dsimp only [d]; omega
    rw [← hB] at h2; exact h2
  have hnotD_lt : notD < B := by
    have hBpos : 0 < B := Nat.pow_pos (by decide)
    dsimp only [notD, combMask112]; omega
  have hcomp : d + notD = 2 ^ 112 - 1 := by
    have hd_le : d ≤ 2 ^ 112 - 1 := by
      have h : d < 2 ^ 112 := hd_lt
      omega
    dsimp only [notD, combMask112, combBase112]
    exact Nat.add_sub_of_le hd_le
  have hBpos : 0 < B := Nat.pow_pos (by decide)
  have hu1_lt : u1 < B := Nat.mod_lt _ hBpos
  have hu2_lt : u2 < B := Nat.mod_lt _ hBpos
  have hu3_lt : u3 < B := Nat.mod_lt _ hBpos
  rw [combColumnSum_split, combSignPlaneEval_eq,
    combPlaneSignedEval_xor 112 d notD u1 (Nat.le_refl 112) hcomp,
    combPlaneSignedEval_xor 112 d notD u2 (Nat.le_refl 112) hcomp,
    combPlaneSignedEval_xor 112 d notD u3 (Nat.le_refl 112) hcomp]
  have hd_mod : d % 2 ^ 112 = d := Nat.mod_eq_of_lt hd_lt
  have hnd_mod : notD % 2 ^ 112 = notD := Nat.mod_eq_of_lt hnotD_lt
  have hu1_mod : u1 % 2 ^ 112 = u1 := Nat.mod_eq_of_lt hu1_lt
  have hu2_mod : u2 % 2 ^ 112 = u2 := Nat.mod_eq_of_lt hu2_lt
  have hu3_mod : u3 % 2 ^ 112 = u3 := Nat.mod_eq_of_lt hu3_lt
  rw [hd_mod, hnd_mod, hu1_mod, hu2_mod, hu3_mod]
  exact comb_reconstruct_alg combBase112 (2 ^ 111) (2 ^ 110) s
    (Nat.pow_pos (by decide)) h111 hB hs hodd

#print axioms ed448Comb_recode_reconstruct

private theorem int_neg_nat_sub_eq (L m : Nat) (hm : m ≤ L) :
    -((L - m : Nat) : Int) = (m : Int) + (L : Int) * (-1) := by
  have h : ((L - m : Nat) : Int) + (m : Int) = (L : Int) := by
    rw [← Int.ofNat_add, Nat.sub_add_cancel hm]
  omega

private theorem comb_parity_aux (L B446 m : Nat)
    (hLodd : L % 2 = 1) (hLlt : L < B446) (hmL : m < L) :
    (m % 2 = 0 → (L - m) % 2 = 1 ∧ L - m < B446) ∧
      (m % 2 ≠ 0 → m % 2 = 1 ∧ m < B446) := by
  constructor <;> intro h <;> omega

private theorem comb_scalar_parity_gen (L B446 : Nat) (F : Nat → Int) (C : Nat → Nat)
    (hLodd : L % 2 = 1) (hLlt : L < B446)
    (hRec : ∀ s : Nat, s < B446 → s % 2 = 1 → C s = 0 ∧ F s = (s : Int))
    (m : Nat) (hmL : m < L) :
    let isEven := m % 2 = 0
    let s := if isEven then L - m else m
    s % 2 = 1 ∧ s < B446 ∧ C s = 0 ∧
      (if isEven then -F s else F s) % (L : Int) = (m : Int) % (L : Int) := by
  have hpar := comb_parity_aux L B446 m hLodd hLlt hmL
  by_cases hev : m % 2 = 0
  · simp only [hev, ite_true]
    have ⟨hodd, hlt⟩ := hpar.1 hev
    have ⟨hc, hf⟩ := hRec (L - m) hlt hodd
    refine ⟨hodd, hlt, hc, ?_⟩
    rw [hf, int_neg_nat_sub_eq L m (Nat.le_of_lt hmL), Int.add_mul_emod_self_left]
  · simp only [hev, ite_false]
    have ⟨hodd, hlt⟩ := hpar.2 hev
    have ⟨hc, hf⟩ := hRec m hlt hodd
    refine ⟨hodd, hlt, hc, ?_⟩
    rw [hf]

private theorem ed448OrderL_odd : ed448OrderL % 2 = 1 := by decide

private theorem ed448OrderL_lt_combBound446 : ed448OrderL < combBound446 := by decide

theorem ed448Comb_scalar_parity_reduce (m : Nat) (hmL : m < ed448OrderL) :
    let isEven := m % 2 = 0
    let s := if isEven then ed448OrderL - m else m
    let r := combRecodeMLSB s
    s % 2 = 1 ∧ s < combBound446 ∧ r.2.2.2.2 = 0 ∧
      (if isEven then -combColumnSum 112 r.1 r.2.1 r.2.2.1 r.2.2.2.1
       else combColumnSum 112 r.1 r.2.1 r.2.2.1 r.2.2.2.1) % (ed448OrderL : Int) =
      (m : Int) % (ed448OrderL : Int) :=
  comb_scalar_parity_gen ed448OrderL combBound446
    (fun s => let r := combRecodeMLSB s; combColumnSum 112 r.1 r.2.1 r.2.2.1 r.2.2.2.1)
    (fun s => (combRecodeMLSB s).2.2.2.2)
    ed448OrderL_odd ed448OrderL_lt_combBound446
    (fun s hs hodd => ed448Comb_recode_reconstruct s hs hodd)
    m hmL

#print axioms ed448Comb_scalar_parity_reduce

end Spec.Ed448
