import Std.Tactic.BVDecide

namespace Spec.SNTRUPNTT

-- =============================================================================
-- 0. Shared Layer 0 arithmetic constants (single source of truth for exports)
-- =============================================================================

-- 62-bit NTT prime P = 0x3fffffee00000001 = 4611685941117976577 (2^32 | P - 1).
def nttPNat : Nat := 0x3fffffee00000001
def nttTwoPNat : Nat := 0x7fffffdc00000002
def nttFourPNat : Nat := 0xffffffb800000004
def nttHalfPNat : Nat := 0x1ffffff700000001
def nttPInvNat : Nat := 0xc000001200000001

def fq4591Q : Nat := 4591
def fq4591Mult : Nat := 239492840
def fq4591Half : Nat := 2295
def fq4591Bound : Nat := 38000000000

def fq7177Q : Nat := 7177
def fq7177Mult : Nat := 153199335
def fq7177Half : Nat := 3588
def fq7177Bound : Nat := 55000000000

def fq7879Q : Nat := 7879
def fq7879Mult : Nat := 139549642
def fq7879Half : Nat := 3939
def fq7879Bound : Nat := 60000000000

-- =============================================================================
-- 1. Private BitVec <-> Nat / Int bridge lemmas (core Lean 4.16.0 only)
-- =============================================================================

private theorem bv64_toNat_zeroExtend128 (x : BitVec 64) :
    (x.zeroExtend 128).toNat = x.toNat := by
  have hx := x.isLt
  simp <;> omega

private theorem bv128_toNat_truncate64 (x : BitVec 128) :
    (x.truncate 64).toNat = x.toNat % 2 ^ 64 := by
  simp <;> omega

private theorem bv128_toNat_hi64 (x : BitVec 128) :
    ((x >>> 64).truncate 64).toNat = x.toNat / 2 ^ 64 := by
  have hx := x.isLt
  simp [Nat.shiftRight_eq_div_pow] <;> omega

private theorem bv64_toInt_cases (x : BitVec 64) :
    (x.toNat < 9223372036854775808 ∧ x.toInt = (x.toNat : Int)) ∨
    (9223372036854775808 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 18446744073709551616) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left
    omega
  · right
    omega

private theorem bv16_toInt_cases (x : BitVec 16) :
    (x.toNat < 32768 ∧ x.toInt = (x.toNat : Int)) ∨
    (32768 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 65536) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left
    omega
  · right
    omega

private theorem bv64_add_toInt (x y : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (9223372036854775808 : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx := bv64_toInt_cases x
  have hy := bv64_toInt_cases y
  have hxy := bv64_toInt_cases (x + y)
  rw [BitVec.toNat_add] at hxy
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩ <;>
  omega

private theorem bv64_sub_toInt (x y : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < (9223372036854775808 : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx := bv64_toInt_cases x
  have hy := bv64_toInt_cases y
  have hxy := bv64_toInt_cases (x - y)
  rw [BitVec.toNat_sub] at hxy
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_2p40 (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 1099511627776)
    (hhi : x.toInt * 1099511627776 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 1099511627776).toInt = x.toInt * 1099511627776 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 1099511627776)
  have hc : (BitVec.ofNat 64 1099511627776).toNat = 1099511627776 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_4591Mult (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 239492840)
    (hhi : x.toInt * 239492840 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 239492840).toInt = x.toInt * 239492840 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 239492840)
  have hc : (BitVec.ofNat 64 239492840).toNat = 239492840 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_4591Q (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 4591)
    (hhi : x.toInt * 4591 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 4591).toInt = x.toInt * 4591 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 4591)
  have hc : (BitVec.ofNat 64 4591).toNat = 4591 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_7177Mult (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 153199335)
    (hhi : x.toInt * 153199335 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 153199335).toInt = x.toInt * 153199335 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 153199335)
  have hc : (BitVec.ofNat 64 153199335).toNat = 153199335 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_7177Q (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 7177)
    (hhi : x.toInt * 7177 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 7177).toInt = x.toInt * 7177 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 7177)
  have hc : (BitVec.ofNat 64 7177).toNat = 7177 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_7879Mult (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 139549642)
    (hhi : x.toInt * 139549642 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 139549642).toInt = x.toInt * 139549642 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 139549642)
  have hc : (BitVec.ofNat 64 139549642).toNat = 139549642 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_mul_const_toInt_7879Q (x : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * 7879)
    (hhi : x.toInt * 7879 < (9223372036854775808 : Int)) :
    (x * BitVec.ofNat 64 7879).toInt = x.toInt * 7879 := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 7879)
  have hc : (BitVec.ofNat 64 7879).toNat = 7879 := by decide
  rw [BitVec.toNat_mul, hc] at hxc
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hxc with ⟨hxc1, hxc2⟩ | ⟨hxc1, hxc2⟩ <;>
  omega

private theorem bv64_shl40_eq_mul (q : BitVec 64) :
    q <<< 40 = q * BitVec.ofNat 64 1099511627776 := by
  apply BitVec.eq_of_toNat_eq
  have hc : (BitVec.ofNat 64 1099511627776).toNat = 1099511627776 := by decide
  have hp : (2 : Nat) ^ 40 = 1099511627776 := by decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, hc, Nat.shiftLeft_eq, hp]

private theorem bv64_sshiftRight40_decomp (x : BitVec 64) :
    x = (BitVec.sshiftRight x 40 <<< 40) +
        (x &&& BitVec.ofNat 64 1099511627775) ∧
      BitVec.sle (BitVec.ofInt 64 (-8388608)) (BitVec.sshiftRight x 40) = true ∧
      BitVec.sle (BitVec.sshiftRight x 40) (BitVec.ofNat 64 8388607) = true ∧
      BitVec.ult (x &&& BitVec.ofNat 64 1099511627775) (BitVec.ofNat 64 1099511627776) = true := by
  bv_decide

private theorem bv64_sshiftRight40_spec (x : BitVec 64) :
    ∃ r : Int, 0 ≤ r ∧ r < 1099511627776 ∧
      x.toInt = (BitVec.sshiftRight x 40).toInt * 1099511627776 + r := by
  have hd := bv64_sshiftRight40_decomp x
  rcases hd with ⟨heq0, hqlo, hqhi, hrem⟩
  have heq : x = (BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776) +
      (x &&& BitVec.ofNat 64 1099511627775) := by
    rw [← bv64_shl40_eq_mul]
    exact heq0
  have hqloI : (-8388608 : Int) ≤ (BitVec.sshiftRight x 40).toInt := by
    have h1 : (BitVec.ofInt 64 (-8388608)).toInt = -8388608 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hqlo
    exact hqlo
  have hqhiI : (BitVec.sshiftRight x 40).toInt ≤ 8388607 := by
    have h1 : (BitVec.ofNat 64 8388607).toInt = 8388607 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hqhi
    exact hqhi
  have hremN : (x &&& BitVec.ofNat 64 1099511627775).toNat < 1099511627776 := by
    have h1 : (BitVec.ofNat 64 1099511627776).toNat = 1099511627776 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hrem
    exact hrem
  have hremI : (x &&& BitVec.ofNat 64 1099511627775).toInt =
      ((x &&& BitVec.ofNat 64 1099511627775).toNat : Int) := by
    have h := bv64_toInt_cases (x &&& BitVec.ofNat 64 1099511627775)
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hmul : (BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776).toInt =
      (BitVec.sshiftRight x 40).toInt * 1099511627776 :=
    bv64_mul_const_toInt_2p40 (BitVec.sshiftRight x 40) (by omega) (by omega)
  have hadd :
      ((BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776) +
        (x &&& BitVec.ofNat 64 1099511627775)).toInt =
      (BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776).toInt +
        (x &&& BitVec.ofNat 64 1099511627775).toInt :=
    bv64_add_toInt _ _ (by omega) (by omega)
  refine ⟨(x &&& BitVec.ofNat 64 1099511627775).toInt, by omega, by omega, ?_⟩
  have hx : x.toInt =
      ((BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776) +
        (x &&& BitVec.ofNat 64 1099511627775)).toInt :=
    congrArg BitVec.toInt heq
  omega

private theorem bv64_truncate16_toInt (x : BitVec 64)
    (hlo : (-32768 : Int) ≤ x.toInt)
    (hhi : x.toInt ≤ 32767) :
    (x.truncate 16).toInt = x.toInt := by
  have hxlt := x.isLt
  have hx := bv64_toInt_cases x
  have ht := bv16_toInt_cases (x.truncate 16)
  have htn : (x.truncate 16).toNat = x.toNat % 2 ^ 16 := by simp <;> omega
  rw [htn] at ht
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;>
  omega

private theorem bv64_truncate16_sle_bounds (x : BitVec 64) (lo hi : BitVec 16)
    (hlo : BitVec.sle (lo.signExtend 64) x = true)
    (hhi : BitVec.sle x (hi.signExtend 64) = true) :
    BitVec.sle lo (x.truncate 16) = true ∧ BitVec.sle (x.truncate 16) hi = true := by
  bv_decide

private theorem bv64_truncate16_signExtend64_eq (x : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-32768)) x = true)
    (hhi : BitVec.sle x (BitVec.ofNat 64 32767) = true) :
    (x.truncate 16).signExtend 64 = x := by
  bv_decide

private theorem bv64_add_mul (a b c : BitVec 64) : (a + b) * c = a * c + b * c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
  rw [Nat.mul_mod ((a.toNat + b.toNat) % 2 ^ 64) c.toNat (2 ^ 64)]
  rw [Nat.mod_mod (a.toNat + b.toNat) (2 ^ 64)]
  rw [← Nat.mul_mod (a.toNat + b.toNat) c.toNat (2 ^ 64)]
  rw [Nat.add_mul, Nat.add_mod]

private theorem bv64_add_sub_sub_cancel (v x y : BitVec 64) :
    (x + y) + ((v - x) - y) = v := by
  bv_decide

private theorem bv64_barrett2_recombine (v qh1 qh2 q : BitVec 64) :
    (qh1 + qh2) * q + ((v - qh1 * q) - qh2 * q) = v := by
  rw [bv64_add_mul]
  exact bv64_add_sub_sub_cancel v (qh1 * q) (qh2 * q)

-- =============================================================================
-- 2. Two-step 64-bit centered Barrett reductions for sntrup Fq (4591/7177/7879)
-- =============================================================================

def sntrupFqReduce64Aux (q mult : BitVec 64) (v : BitVec 64) : BitVec 16 :=
  let qh1 : BitVec 64 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
  let v1 : BitVec 64 := v - qh1 * q
  let qh2 : BitVec 64 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
  (v1 - qh2 * q).truncate 16

def sntrupFqReduce64_4591 (v : BitVec 64) : BitVec 16 :=
  sntrupFqReduce64Aux (BitVec.ofNat 64 fq4591Q) (BitVec.ofNat 64 fq4591Mult) v

def sntrupFqReduce64_7177 (v : BitVec 64) : BitVec 16 :=
  sntrupFqReduce64Aux (BitVec.ofNat 64 fq7177Q) (BitVec.ofNat 64 fq7177Mult) v

def sntrupFqReduce64_7879 (v : BitVec 64) : BitVec 16 :=
  sntrupFqReduce64Aux (BitVec.ofNat 64 fq7879Q) (BitVec.ofNat 64 fq7879Mult) v

theorem sntrupFqReduce64_4591_spec (v : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-38000000000)) v = true)
    (hhi : BitVec.sle v (BitVec.ofNat 64 38000000000) = true) :
    let q := BitVec.ofNat 64 fq4591Q
    let mult := BitVec.ofNat 64 fq4591Mult
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64_4591 v
    BitVec.sle (BitVec.ofInt 16 (-2295)) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 2295) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (fq4591Q : Int) = v.toInt % (fq4591Q : Int) := by
  dsimp only [sntrupFqReduce64_4591, sntrupFqReduce64Aux, fq4591Q, fq4591Mult]
  let q : BitVec 64 := BitVec.ofNat 64 4591
  let mult : BitVec 64 := BitVec.ofNat 64 239492840
  let s1 : BitVec 64 := v * mult + BitVec.ofNat 64 549755813888
  let qh1 : BitVec 64 := BitVec.sshiftRight s1 40
  let v1 : BitVec 64 := v - qh1 * q
  let s2 : BitVec 64 := v1 * mult + BitVec.ofNat 64 549755813888
  let qh2 : BitVec 64 := BitVec.sshiftRight s2 40
  let v2 : BitVec 64 := v1 - qh2 * q
  let r : BitVec 16 := v2.truncate 16
  change BitVec.sle (BitVec.ofInt 16 (-2295)) r = true ∧
    BitVec.sle r (BitVec.ofNat 16 2295) = true ∧
    (qh1 + qh2) * q + r.signExtend 64 = v ∧
    r.toInt % (4591 : Int) = v.toInt % (4591 : Int)
  have hvlo : (-38000000000 : Int) ≤ v.toInt := by
    have h1 : (BitVec.ofInt 64 (-38000000000)).toInt = -38000000000 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hlo
    exact hlo
  have hvhi : v.toInt ≤ 38000000000 := by
    have h1 : (BitVec.ofNat 64 38000000000).toInt = 38000000000 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hhi
    exact hhi
  have hbias : (BitVec.ofNat 64 549755813888).toInt = 549755813888 := by decide
  have hvm1 : (v * mult).toInt = v.toInt * 239492840 :=
    bv64_mul_const_toInt_4591Mult v (by omega) (by omega)
  have hs1 : s1.toInt = v.toInt * 239492840 + 549755813888 := by
    dsimp only [s1]
    rw [bv64_add_toInt (v * mult) (BitVec.ofNat 64 549755813888) (by omega) (by omega), hvm1, hbias]
  have ⟨r1, hr1lo, hr1hi, hqh1eq⟩ := bv64_sshiftRight40_spec s1
  change s1.toInt = qh1.toInt * 1099511627776 + r1 at hqh1eq
  rw [hs1] at hqh1eq
  have hq1m : (qh1 * q).toInt = qh1.toInt * 4591 :=
    bv64_mul_const_toInt_4591Q qh1 (by omega) (by omega)
  have hv1 : v1.toInt = v.toInt - qh1.toInt * 4591 := by
    dsimp only [v1]
    rw [bv64_sub_toInt v (qh1 * q) (by omega) (by omega), hq1m]
  have hv1_bounds : (-2319 : Int) ≤ v1.toInt ∧ v1.toInt ≤ 2319 := by omega
  have hvm2 : (v1 * mult).toInt = v1.toInt * 239492840 :=
    bv64_mul_const_toInt_4591Mult v1 (by omega) (by omega)
  have hs2 : s2.toInt = v1.toInt * 239492840 + 549755813888 := by
    dsimp only [s2]
    rw [bv64_add_toInt (v1 * mult) (BitVec.ofNat 64 549755813888) (by omega) (by omega), hvm2, hbias]
  have ⟨r2, hr2lo, hr2hi, hqh2eq⟩ := bv64_sshiftRight40_spec s2
  change s2.toInt = qh2.toInt * 1099511627776 + r2 at hqh2eq
  rw [hs2] at hqh2eq
  have hq2m : (qh2 * q).toInt = qh2.toInt * 4591 :=
    bv64_mul_const_toInt_4591Q qh2 (by omega) (by omega)
  have hv2 : v2.toInt = v1.toInt - qh2.toInt * 4591 := by
    dsimp only [v2]
    rw [bv64_sub_toInt v1 (qh2 * q) (by omega) (by omega), hq2m]
  have hv2_bounds : (-2295 : Int) ≤ v2.toInt ∧ v2.toInt ≤ 2295 := by omega
  have hv2_sle_lo : BitVec.sle ((BitVec.ofInt 16 (-2295)).signExtend 64) v2 = true := by
    have h1 : ((BitVec.ofInt 16 (-2295)).signExtend 64).toInt = -2295 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hv2_sle_hi : BitVec.sle v2 ((BitVec.ofNat 16 2295).signExtend 64) = true := by
    have h1 : ((BitVec.ofNat 16 2295).signExtend 64).toInt = 2295 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hr_bounds :=
    bv64_truncate16_sle_bounds v2 (BitVec.ofInt 16 (-2295)) (BitVec.ofNat 16 2295) hv2_sle_lo hv2_sle_hi
  have hv2_se_lo : BitVec.sle (BitVec.ofInt 64 (-32768)) v2 = true := by
    have h1 : (BitVec.ofInt 64 (-32768)).toInt = -32768 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hv2_se_hi : BitVec.sle v2 (BitVec.ofNat 64 32767) = true := by
    have h1 : (BitVec.ofNat 64 32767).toInt = 32767 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hr_se : r.signExtend 64 = v2 :=
    bv64_truncate16_signExtend64_eq v2 hv2_se_lo hv2_se_hi
  have hr_toInt : r.toInt = v2.toInt :=
    bv64_truncate16_toInt v2 (by omega) (by omega)
  refine ⟨hr_bounds.1, hr_bounds.2, ?_, ?_⟩
  · rw [hr_se]
    exact bv64_barrett2_recombine v qh1 qh2 q
  · have hmodEq : v.toInt = r.toInt + 4591 * (qh1.toInt + qh2.toInt) := by omega
    rw [hmodEq, Int.add_mul_emod_self_left]

#print axioms sntrupFqReduce64_4591_spec

theorem sntrupFqReduce64_7177_spec (v : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-55000000000)) v = true)
    (hhi : BitVec.sle v (BitVec.ofNat 64 55000000000) = true) :
    let q := BitVec.ofNat 64 fq7177Q
    let mult := BitVec.ofNat 64 fq7177Mult
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64_7177 v
    BitVec.sle (BitVec.ofInt 16 (-3588)) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 3588) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (fq7177Q : Int) = v.toInt % (fq7177Q : Int) := by
  dsimp only [sntrupFqReduce64_7177, sntrupFqReduce64Aux, fq7177Q, fq7177Mult]
  let q : BitVec 64 := BitVec.ofNat 64 7177
  let mult : BitVec 64 := BitVec.ofNat 64 153199335
  let s1 : BitVec 64 := v * mult + BitVec.ofNat 64 549755813888
  let qh1 : BitVec 64 := BitVec.sshiftRight s1 40
  let v1 : BitVec 64 := v - qh1 * q
  let s2 : BitVec 64 := v1 * mult + BitVec.ofNat 64 549755813888
  let qh2 : BitVec 64 := BitVec.sshiftRight s2 40
  let v2 : BitVec 64 := v1 - qh2 * q
  let r : BitVec 16 := v2.truncate 16
  change BitVec.sle (BitVec.ofInt 16 (-3588)) r = true ∧
    BitVec.sle r (BitVec.ofNat 16 3588) = true ∧
    (qh1 + qh2) * q + r.signExtend 64 = v ∧
    r.toInt % (7177 : Int) = v.toInt % (7177 : Int)
  have hvlo : (-55000000000 : Int) ≤ v.toInt := by
    have h1 : (BitVec.ofInt 64 (-55000000000)).toInt = -55000000000 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hlo
    exact hlo
  have hvhi : v.toInt ≤ 55000000000 := by
    have h1 : (BitVec.ofNat 64 55000000000).toInt = 55000000000 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hhi
    exact hhi
  have hbias : (BitVec.ofNat 64 549755813888).toInt = 549755813888 := by decide
  have hvm1 : (v * mult).toInt = v.toInt * 153199335 :=
    bv64_mul_const_toInt_7177Mult v (by omega) (by omega)
  have hs1 : s1.toInt = v.toInt * 153199335 + 549755813888 := by
    dsimp only [s1]
    rw [bv64_add_toInt (v * mult) (BitVec.ofNat 64 549755813888) (by omega) (by omega), hvm1, hbias]
  have ⟨r1, hr1lo, hr1hi, hqh1eq⟩ := bv64_sshiftRight40_spec s1
  change s1.toInt = qh1.toInt * 1099511627776 + r1 at hqh1eq
  rw [hs1] at hqh1eq
  have hq1m : (qh1 * q).toInt = qh1.toInt * 7177 :=
    bv64_mul_const_toInt_7177Q qh1 (by omega) (by omega)
  have hv1 : v1.toInt = v.toInt - qh1.toInt * 7177 := by
    dsimp only [v1]
    rw [bv64_sub_toInt v (qh1 * q) (by omega) (by omega), hq1m]
  have hv1_bounds : (-3613 : Int) ≤ v1.toInt ∧ v1.toInt ≤ 3613 := by omega
  have hvm2 : (v1 * mult).toInt = v1.toInt * 153199335 :=
    bv64_mul_const_toInt_7177Mult v1 (by omega) (by omega)
  have hs2 : s2.toInt = v1.toInt * 153199335 + 549755813888 := by
    dsimp only [s2]
    rw [bv64_add_toInt (v1 * mult) (BitVec.ofNat 64 549755813888) (by omega) (by omega), hvm2, hbias]
  have ⟨r2, hr2lo, hr2hi, hqh2eq⟩ := bv64_sshiftRight40_spec s2
  change s2.toInt = qh2.toInt * 1099511627776 + r2 at hqh2eq
  rw [hs2] at hqh2eq
  have hq2m : (qh2 * q).toInt = qh2.toInt * 7177 :=
    bv64_mul_const_toInt_7177Q qh2 (by omega) (by omega)
  have hv2 : v2.toInt = v1.toInt - qh2.toInt * 7177 := by
    dsimp only [v2]
    rw [bv64_sub_toInt v1 (qh2 * q) (by omega) (by omega), hq2m]
  have hv2_bounds : (-3588 : Int) ≤ v2.toInt ∧ v2.toInt ≤ 3588 := by omega
  have hv2_sle_lo : BitVec.sle ((BitVec.ofInt 16 (-3588)).signExtend 64) v2 = true := by
    have h1 : ((BitVec.ofInt 16 (-3588)).signExtend 64).toInt = -3588 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hv2_sle_hi : BitVec.sle v2 ((BitVec.ofNat 16 3588).signExtend 64) = true := by
    have h1 : ((BitVec.ofNat 16 3588).signExtend 64).toInt = 3588 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hr_bounds :=
    bv64_truncate16_sle_bounds v2 (BitVec.ofInt 16 (-3588)) (BitVec.ofNat 16 3588) hv2_sle_lo hv2_sle_hi
  have hv2_se_lo : BitVec.sle (BitVec.ofInt 64 (-32768)) v2 = true := by
    have h1 : (BitVec.ofInt 64 (-32768)).toInt = -32768 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hv2_se_hi : BitVec.sle v2 (BitVec.ofNat 64 32767) = true := by
    have h1 : (BitVec.ofNat 64 32767).toInt = 32767 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hr_se : r.signExtend 64 = v2 :=
    bv64_truncate16_signExtend64_eq v2 hv2_se_lo hv2_se_hi
  have hr_toInt : r.toInt = v2.toInt :=
    bv64_truncate16_toInt v2 (by omega) (by omega)
  refine ⟨hr_bounds.1, hr_bounds.2, ?_, ?_⟩
  · rw [hr_se]
    exact bv64_barrett2_recombine v qh1 qh2 q
  · have hmodEq : v.toInt = r.toInt + 7177 * (qh1.toInt + qh2.toInt) := by omega
    rw [hmodEq, Int.add_mul_emod_self_left]

#print axioms sntrupFqReduce64_7177_spec

theorem sntrupFqReduce64_7879_spec (v : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-60000000000)) v = true)
    (hhi : BitVec.sle v (BitVec.ofNat 64 60000000000) = true) :
    let q := BitVec.ofNat 64 fq7879Q
    let mult := BitVec.ofNat 64 fq7879Mult
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64_7879 v
    BitVec.sle (BitVec.ofInt 16 (-3939)) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 3939) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (fq7879Q : Int) = v.toInt % (fq7879Q : Int) := by
  dsimp only [sntrupFqReduce64_7879, sntrupFqReduce64Aux, fq7879Q, fq7879Mult]
  let q : BitVec 64 := BitVec.ofNat 64 7879
  let mult : BitVec 64 := BitVec.ofNat 64 139549642
  let s1 : BitVec 64 := v * mult + BitVec.ofNat 64 549755813888
  let qh1 : BitVec 64 := BitVec.sshiftRight s1 40
  let v1 : BitVec 64 := v - qh1 * q
  let s2 : BitVec 64 := v1 * mult + BitVec.ofNat 64 549755813888
  let qh2 : BitVec 64 := BitVec.sshiftRight s2 40
  let v2 : BitVec 64 := v1 - qh2 * q
  let r : BitVec 16 := v2.truncate 16
  change BitVec.sle (BitVec.ofInt 16 (-3939)) r = true ∧
    BitVec.sle r (BitVec.ofNat 16 3939) = true ∧
    (qh1 + qh2) * q + r.signExtend 64 = v ∧
    r.toInt % (7879 : Int) = v.toInt % (7879 : Int)
  have hvlo : (-60000000000 : Int) ≤ v.toInt := by
    have h1 : (BitVec.ofInt 64 (-60000000000)).toInt = -60000000000 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hlo
    exact hlo
  have hvhi : v.toInt ≤ 60000000000 := by
    have h1 : (BitVec.ofNat 64 60000000000).toInt = 60000000000 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hhi
    exact hhi
  have hbias : (BitVec.ofNat 64 549755813888).toInt = 549755813888 := by decide
  have hvm1 : (v * mult).toInt = v.toInt * 139549642 :=
    bv64_mul_const_toInt_7879Mult v (by omega) (by omega)
  have hs1 : s1.toInt = v.toInt * 139549642 + 549755813888 := by
    dsimp only [s1]
    rw [bv64_add_toInt (v * mult) (BitVec.ofNat 64 549755813888) (by omega) (by omega), hvm1, hbias]
  have ⟨r1, hr1lo, hr1hi, hqh1eq⟩ := bv64_sshiftRight40_spec s1
  change s1.toInt = qh1.toInt * 1099511627776 + r1 at hqh1eq
  rw [hs1] at hqh1eq
  have hq1m : (qh1 * q).toInt = qh1.toInt * 7879 :=
    bv64_mul_const_toInt_7879Q qh1 (by omega) (by omega)
  have hv1 : v1.toInt = v.toInt - qh1.toInt * 7879 := by
    dsimp only [v1]
    rw [bv64_sub_toInt v (qh1 * q) (by omega) (by omega), hq1m]
  have hv1_bounds : (-4024 : Int) ≤ v1.toInt ∧ v1.toInt ≤ 4024 := by omega
  have hvm2 : (v1 * mult).toInt = v1.toInt * 139549642 :=
    bv64_mul_const_toInt_7879Mult v1 (by omega) (by omega)
  have hs2 : s2.toInt = v1.toInt * 139549642 + 549755813888 := by
    dsimp only [s2]
    rw [bv64_add_toInt (v1 * mult) (BitVec.ofNat 64 549755813888) (by omega) (by omega), hvm2, hbias]
  have ⟨r2, hr2lo, hr2hi, hqh2eq⟩ := bv64_sshiftRight40_spec s2
  change s2.toInt = qh2.toInt * 1099511627776 + r2 at hqh2eq
  rw [hs2] at hqh2eq
  have hq2m : (qh2 * q).toInt = qh2.toInt * 7879 :=
    bv64_mul_const_toInt_7879Q qh2 (by omega) (by omega)
  have hv2 : v2.toInt = v1.toInt - qh2.toInt * 7879 := by
    dsimp only [v2]
    rw [bv64_sub_toInt v1 (qh2 * q) (by omega) (by omega), hq2m]
  have hv2_bounds : (-3939 : Int) ≤ v2.toInt ∧ v2.toInt ≤ 3939 := by omega
  have hv2_sle_lo : BitVec.sle ((BitVec.ofInt 16 (-3939)).signExtend 64) v2 = true := by
    have h1 : ((BitVec.ofInt 16 (-3939)).signExtend 64).toInt = -3939 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hv2_sle_hi : BitVec.sle v2 ((BitVec.ofNat 16 3939).signExtend 64) = true := by
    have h1 : ((BitVec.ofNat 16 3939).signExtend 64).toInt = 3939 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hr_bounds :=
    bv64_truncate16_sle_bounds v2 (BitVec.ofInt 16 (-3939)) (BitVec.ofNat 16 3939) hv2_sle_lo hv2_sle_hi
  have hv2_se_lo : BitVec.sle (BitVec.ofInt 64 (-32768)) v2 = true := by
    have h1 : (BitVec.ofInt 64 (-32768)).toInt = -32768 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hv2_se_hi : BitVec.sle v2 (BitVec.ofNat 64 32767) = true := by
    have h1 : (BitVec.ofNat 64 32767).toInt = 32767 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    omega
  have hr_se : r.signExtend 64 = v2 :=
    bv64_truncate16_signExtend64_eq v2 hv2_se_lo hv2_se_hi
  have hr_toInt : r.toInt = v2.toInt :=
    bv64_truncate16_toInt v2 (by omega) (by omega)
  refine ⟨hr_bounds.1, hr_bounds.2, ?_, ?_⟩
  · rw [hr_se]
    exact bv64_barrett2_recombine v qh1 qh2 q
  · have hmodEq : v.toInt = r.toInt + 7879 * (qh1.toInt + qh2.toInt) := by omega
    rw [hmodEq, Int.add_mul_emod_self_left]

#print axioms sntrupFqReduce64_7879_spec

-- =============================================================================
-- 3. 62-bit NTT Montgomery multiplication (exact Nat arithmetic proof)
-- =============================================================================

private theorem nttP_inv_mod : (nttPInvNat * nttPNat) % 2 ^ 64 = 1 := by decide

def sntrupNTTMontMul (a b : BitVec 64) : BitVec 64 :=
  let ab : BitVec 128 := a.zeroExtend 128 * b.zeroExtend 128
  let hi : BitVec 64 := (ab >>> 64).truncate 64
  let lo : BitVec 64 := ab.truncate 64
  let m : BitVec 64 := lo * BitVec.ofNat 64 nttPInvNat
  let mp : BitVec 128 := m.zeroExtend 128 * BitVec.ofNat 128 nttPNat
  let mHi : BitVec 64 := (mp >>> 64).truncate 64
  (hi - mHi) + BitVec.ofNat 64 nttPNat

theorem sntrupNTTMontMul_spec (a b : BitVec 64)
    (h : a.toNat * b.toNat < nttPNat * 2 ^ 64) :
    let r := sntrupNTTMontMul a b
    0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat := by
  dsimp only [sntrupNTTMontMul]
  let ab : BitVec 128 := a.zeroExtend 128 * b.zeroExtend 128
  let hi : BitVec 64 := (ab >>> 64).truncate 64
  let lo : BitVec 64 := ab.truncate 64
  let m : BitVec 64 := lo * BitVec.ofNat 64 nttPInvNat
  let mp : BitVec 128 := m.zeroExtend 128 * BitVec.ofNat 128 nttPNat
  let mHi : BitVec 64 := (mp >>> 64).truncate 64
  let r : BitVec 64 := (hi - mHi) + BitVec.ofNat 64 nttPNat
  change 0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat
  have hab_lt : a.toNat * b.toNat < 2 ^ 128 :=
    Nat.lt_trans h (by decide)
  have hab : ab.toNat = a.toNat * b.toNat := by
    dsimp only [ab]
    rw [BitVec.toNat_mul, bv64_toNat_zeroExtend128, bv64_toNat_zeroExtend128,
      Nat.mod_eq_of_lt hab_lt]
  have hhi : hi.toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    dsimp only [hi]
    rw [bv128_toNat_hi64, hab]
  have hlo : lo.toNat = (a.toNat * b.toNat) % 2 ^ 64 := by
    dsimp only [lo]
    rw [bv128_toNat_truncate64, hab]
  have hm_lt := m.isLt
  have hmp_lt : m.toNat * nttPNat < 2 ^ 128 := by
    simp only [nttPNat]
    omega
  have hP128_val : (BitVec.ofNat 128 nttPNat).toNat = nttPNat := by decide
  have hPInv_val : (BitVec.ofNat 64 nttPInvNat).toNat = nttPInvNat := by decide
  have hP64_val : (BitVec.ofNat 64 nttPNat).toNat = nttPNat := by decide
  have hm : m.toNat = (lo.toNat * nttPInvNat) % 2 ^ 64 := by
    dsimp only [m]
    rw [BitVec.toNat_mul, hPInv_val]
  have hmp : mp.toNat = m.toNat * nttPNat := by
    dsimp only [mp]
    rw [BitVec.toNat_mul, bv64_toNat_zeroExtend128, hP128_val, Nat.mod_eq_of_lt hmp_lt]
  have hmHi : mHi.toNat = (m.toNat * nttPNat) / 2 ^ 64 := by
    dsimp only [mHi]
    rw [bv128_toNat_hi64, hmp]
  have hmLo : (m.toNat * nttPNat) % 2 ^ 64 = lo.toNat := by
    have hlo_lt := lo.isLt
    rw [hm]
    rw [Nat.mul_mod ((lo.toNat * nttPInvNat) % 2 ^ 64) nttPNat (2 ^ 64)]
    rw [Nat.mod_mod (lo.toNat * nttPInvNat) (2 ^ 64)]
    rw [← Nat.mul_mod (lo.toNat * nttPInvNat) nttPNat (2 ^ 64)]
    rw [Nat.mul_assoc lo.toNat nttPInvNat nttPNat]
    rw [Nat.mul_mod lo.toNat (nttPInvNat * nttPNat) (2 ^ 64)]
    rw [nttP_inv_mod, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hlo_lt]
  have hhi_lt : hi.toNat < nttPNat := by
    simp only [nttPNat] at h ⊢
    omega
  have hmHi_lt : mHi.toNat < nttPNat := by
    simp only [nttPNat] at hmHi ⊢
    omega
  have hr : r.toNat = hi.toNat + nttPNat - mHi.toNat := by
    dsimp only [r]
    rw [BitVec.toNat_add, BitVec.toNat_sub, hP64_val]
    simp only [nttPNat] at hhi_lt hmHi_lt ⊢
    omega
  have hab_div : hi.toNat * 2 ^ 64 + lo.toNat = a.toNat * b.toNat := by
    omega
  have hmp_div : mHi.toNat * 2 ^ 64 + lo.toNat = m.toNat * nttPNat := by
    simp only [nttPNat] at hmHi hmLo ⊢
    omega
  have hkey : r.toNat * 2 ^ 64 + m.toNat * nttPNat = a.toNat * b.toNat + nttPNat * 2 ^ 64 := by
    simp only [nttPNat] at hhi_lt hmHi_lt hr hmp_div ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [nttPNat] at hhi_lt hmHi_lt hr
    omega
  · simp only [nttPNat, nttTwoPNat] at hhi_lt hmHi_lt hr ⊢
    omega
  · have h1 := congrArg (· % nttPNat) hkey
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left] at h1
    exact h1

#print axioms sntrupNTTMontMul_spec

theorem sntrupNTTMontMul_2P_2P (a b : BitVec 64)
    (ha : a.toNat < nttTwoPNat)
    (hb : b.toNat < nttTwoPNat) :
    let r := sntrupNTTMontMul a b
    0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat := by
  have h1 : a.toNat * b.toNat ≤ (nttTwoPNat - 1) * (nttTwoPNat - 1) :=
    Nat.mul_le_mul (by simp only [nttTwoPNat] at ha ⊢; omega) (by simp only [nttTwoPNat] at hb ⊢; omega)
  have h2 : (nttTwoPNat - 1) * (nttTwoPNat - 1) < nttPNat * 2 ^ 64 := by decide
  exact sntrupNTTMontMul_spec a b (Nat.lt_of_le_of_lt h1 h2)

#print axioms sntrupNTTMontMul_2P_2P

theorem sntrupNTTMontMul_4P_P (a b : BitVec 64)
    (ha : a.toNat < nttFourPNat)
    (hb : b.toNat < nttPNat) :
    let r := sntrupNTTMontMul a b
    0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat := by
  have h1 : a.toNat * b.toNat ≤ (nttFourPNat - 1) * (nttPNat - 1) :=
    Nat.mul_le_mul (by simp only [nttFourPNat] at ha ⊢; omega) (by simp only [nttPNat] at hb ⊢; omega)
  have h2 : (nttFourPNat - 1) * (nttPNat - 1) < nttPNat * 2 ^ 64 := by decide
  exact sntrupNTTMontMul_spec a b (Nat.lt_of_le_of_lt h1 h2)

#print axioms sntrupNTTMontMul_4P_P

-- =============================================================================
-- 4. Constant-time NTT modular reduction, subtraction, canonicalization, & cast
-- =============================================================================

def sntrupNTTReduce2P (s : BitVec 64) : BitVec 64 :=
  let d := s - BitVec.ofNat 64 nttTwoPNat
  let mask := BitVec.ofNat 64 0 - (d >>> 63)
  d + (BitVec.ofNat 64 nttTwoPNat &&& mask)

theorem sntrupNTTReduce2P_spec (s : BitVec 64)
    (hs : BitVec.ult s (BitVec.ofNat 64 nttFourPNat) = true) :
    sntrupNTTReduce2P s =
      (if BitVec.ult s (BitVec.ofNat 64 nttTwoPNat) then s else s - BitVec.ofNat 64 nttTwoPNat) ∧
      BitVec.ult (sntrupNTTReduce2P s) (BitVec.ofNat 64 nttTwoPNat) = true := by
  simp only [sntrupNTTReduce2P, nttTwoPNat, nttFourPNat]
  bv_decide

#print axioms sntrupNTTReduce2P_spec

def sntrupNTTSub2P (u v : BitVec 64) : BitVec 64 :=
  let d := u - v
  let mask := BitVec.ofNat 64 0 - (d >>> 63)
  d + (BitVec.ofNat 64 nttTwoPNat &&& mask)

theorem sntrupNTTSub2P_spec (u v : BitVec 64)
    (hu : BitVec.ult u (BitVec.ofNat 64 nttTwoPNat) = true)
    (hv : BitVec.ult v (BitVec.ofNat 64 nttTwoPNat) = true) :
    sntrupNTTSub2P u v =
      (if BitVec.ule v u then u - v else u - v + BitVec.ofNat 64 nttTwoPNat) ∧
      BitVec.ult (sntrupNTTSub2P u v) (BitVec.ofNat 64 nttTwoPNat) = true := by
  simp only [sntrupNTTSub2P, nttTwoPNat]
  bv_decide

#print axioms sntrupNTTSub2P_spec

def sntrupNTTCanon (v : BitVec 64) : BitVec 64 :=
  let d := v - BitVec.ofNat 64 nttPNat
  let mask := BitVec.ofNat 64 0 - (d >>> 63)
  d + (BitVec.ofNat 64 nttPNat &&& mask)

theorem sntrupNTTCanon_spec (v : BitVec 64)
    (hv : BitVec.ult v (BitVec.ofNat 64 nttTwoPNat) = true) :
    sntrupNTTCanon v =
      (if BitVec.ult v (BitVec.ofNat 64 nttPNat) then v else v - BitVec.ofNat 64 nttPNat) ∧
      BitVec.ult (sntrupNTTCanon v) (BitVec.ofNat 64 nttPNat) = true := by
  simp only [sntrupNTTCanon, nttPNat, nttTwoPNat]
  bv_decide

#print axioms sntrupNTTCanon_spec

def sntrupNTTFromI16 (v : BitVec 16) : BitVec 64 :=
  let v32 : BitVec 32 := v.signExtend 32
  let sign : BitVec 32 := BitVec.sshiftRight v32 31
  let abs32 : BitVec 32 := (v32 ^^^ sign) - sign
  let abs : BitVec 64 := abs32.zeroExtend 64
  let sbit : BitVec 64 := (sign &&& BitVec.ofNat 32 1).zeroExtend 64
  let mask : BitVec 64 := BitVec.ofNat 64 0 - sbit
  (abs &&& BitVec.not mask) ||| ((BitVec.ofNat 64 nttPNat - abs) &&& mask)

theorem sntrupNTTFromI16_spec (v : BitVec 16) :
    let r := sntrupNTTFromI16 v
    BitVec.ult r (BitVec.ofNat 64 nttPNat) = true ∧
      r = (if BitVec.slt v (BitVec.ofNat 16 0) then BitVec.ofNat 64 nttPNat + v.signExtend 64 else v.signExtend 64) := by
  simp only [sntrupNTTFromI16, nttPNat]
  bv_decide

#print axioms sntrupNTTFromI16_spec

def sntrupNTTToI64 (x : BitVec 64) : BitVec 64 :=
  let d := x - BitVec.ofNat 64 nttPNat
  let cm := BitVec.ofNat 64 0 - (d >>> 63)
  let xc := d + (BitVec.ofNat 64 nttPNat &&& cm)
  let neg := BitVec.ofNat 64 1 ^^^ ((xc - BitVec.ofNat 64 nttHalfPNat) >>> 63)
  let mask := BitVec.ofNat 64 0 - neg
  xc - (BitVec.ofNat 64 nttPNat &&& mask)

theorem sntrupNTTToI64_spec (x : BitVec 64)
    (hx : BitVec.ult x (BitVec.ofNat 64 nttTwoPNat) = true) :
    let xc := sntrupNTTCanon x
    let r := sntrupNTTToI64 x
    r = (if BitVec.ult xc (BitVec.ofNat 64 nttHalfPNat) then xc else xc - BitVec.ofNat 64 nttPNat) ∧
      BitVec.sle (BitVec.ofInt 64 (-2305842970558988288)) r = true ∧
      BitVec.sle r (BitVec.ofNat 64 2305842970558988288) = true := by
  simp only [sntrupNTTToI64, sntrupNTTCanon, nttPNat, nttTwoPNat, nttHalfPNat]
  bv_decide

#print axioms sntrupNTTToI64_spec

theorem sntrupNTT_roundtrip_i16 (v : BitVec 16) :
    sntrupNTTToI64 (sntrupNTTFromI16 v) = v.signExtend 64 := by
  simp only [sntrupNTTToI64, sntrupNTTFromI16, nttPNat, nttHalfPNat]
  bv_decide

#print axioms sntrupNTT_roundtrip_i16

-- =============================================================================
-- 5. Bitsliced GF(3) linear combination (g * f0 - f * g0 mod 3, 64 lanes)
-- =============================================================================

def sntrupR3LinCombPos (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) : BitVec 64 :=
  let ap := (gp &&& fp0) ||| (gm &&& fm0)
  let am := (gm &&& fp0) ||| (gp &&& fm0)
  let bp := (fp &&& gm0) ||| (fm &&& gp0)
  let bm := (fm &&& gm0) ||| (fp &&& gp0)
  let s0 := ap ^^^ bp
  let s1 := am ^^^ bm
  (s0 &&& BitVec.not s1) ||| (am &&& bm)

def sntrupR3LinCombNeg (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) : BitVec 64 :=
  let ap := (gp &&& fp0) ||| (gm &&& fm0)
  let am := (gm &&& fp0) ||| (gp &&& fm0)
  let bp := (fp &&& gm0) ||| (fm &&& gp0)
  let bm := (fm &&& gm0) ||| (fp &&& gp0)
  let s0 := ap ^^^ bp
  let s1 := am ^^^ bm
  (s1 &&& BitVec.not s0) ||| (ap &&& bp)

theorem sntrupR3LinComb_disjoint (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64)
    (hg : (gp &&& gm) = BitVec.ofNat 64 0)
    (hf : (fp &&& fm) = BitVec.ofNat 64 0)
    (hf0 : (fp0 &&& fm0) = BitVec.ofNat 64 0)
    (hg0 : (gp0 &&& gm0) = BitVec.ofNat 64 0) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 &&&
      sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0) = BitVec.ofNat 64 0 := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide

#print axioms sntrupR3LinComb_disjoint

theorem sntrupR3LinComb_mask_comm (gp gm fp fm fp0 fm0 gp0 gm0 mask : BitVec 64) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 &&& mask) =
      sntrupR3LinCombPos (gp &&& mask) (gm &&& mask) (fp &&& mask) (fm &&& mask)
        (fp0 &&& mask) (fm0 &&& mask) (gp0 &&& mask) (gm0 &&& mask) ∧
    (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 &&& mask) =
      sntrupR3LinCombNeg (gp &&& mask) (gm &&& mask) (fp &&& mask) (fm &&& mask)
        (fp0 &&& mask) (fm0 &&& mask) (gp0 &&& mask) (gm0 &&& mask) := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide

#print axioms sntrupR3LinComb_mask_comm

theorem sntrupR3LinComb_gf3_lane (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64)
    (hgp : BitVec.ule gp (BitVec.ofNat 64 1) = true)
    (hgm : BitVec.ule gm (BitVec.ofNat 64 1) = true)
    (hfp : BitVec.ule fp (BitVec.ofNat 64 1) = true)
    (hfm : BitVec.ule fm (BitVec.ofNat 64 1) = true)
    (hfp0 : BitVec.ule fp0 (BitVec.ofNat 64 1) = true)
    (hfm0 : BitVec.ule fm0 (BitVec.ofNat 64 1) = true)
    (hgp0 : BitVec.ule gp0 (BitVec.ofNat 64 1) = true)
    (hgm0 : BitVec.ule gm0 (BitVec.ofNat 64 1) = true)
    (hg : (gp &&& gm) = BitVec.ofNat 64 0)
    (hf : (fp &&& fm) = BitVec.ofNat 64 0)
    (hf0 : (fp0 &&& fm0) = BitVec.ofNat 64 0)
    (hg0 : (gp0 &&& gm0) = BitVec.ofNat 64 0) :
    let pos := (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0).truncate 8
    let neg := (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0).truncate 8
    let g := gp.truncate 8 - gm.truncate 8
    let f := fp.truncate 8 - fm.truncate 8
    let f0 := fp0.truncate 8 - fm0.truncate 8
    let g0 := gp0.truncate 8 - gm0.truncate 8
    let lhs := pos - neg
    let rhs := g * f0 - f * g0
    BitVec.ule pos (BitVec.ofNat 8 1) = true ∧
      BitVec.ule neg (BitVec.ofNat 8 1) = true ∧
      (pos &&& neg) = BitVec.ofNat 8 0 ∧
      ((lhs == rhs) || (lhs == rhs + BitVec.ofNat 8 3) || (lhs == rhs - BitVec.ofNat 8 3)) = true := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide

#print axioms sntrupR3LinComb_gf3_lane

private theorem sntrupR3LinComb_shr1 (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 >>> 1) =
      sntrupR3LinCombPos (gp >>> 1) (gm >>> 1) (fp >>> 1) (fm >>> 1)
        (fp0 >>> 1) (fm0 >>> 1) (gp0 >>> 1) (gm0 >>> 1) ∧
    (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 >>> 1) =
      sntrupR3LinCombNeg (gp >>> 1) (gm >>> 1) (fp >>> 1) (fm >>> 1)
        (fp0 >>> 1) (fm0 >>> 1) (gp0 >>> 1) (gm0 >>> 1) := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide

private theorem bv64_ushiftRight_zero (x : BitVec 64) : x >>> 0 = x := by
  bv_decide

private theorem bv64_ushiftRight_succ (x : BitVec 64) (k : Nat) :
    x >>> (k + 1) = (x >>> k) >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.pow_one]

theorem sntrupR3LinComb_shift_equiv (k : Nat) (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 >>> k) =
      sntrupR3LinCombPos (gp >>> k) (gm >>> k) (fp >>> k) (fm >>> k)
        (fp0 >>> k) (fm0 >>> k) (gp0 >>> k) (gm0 >>> k) ∧
    (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 >>> k) =
      sntrupR3LinCombNeg (gp >>> k) (gm >>> k) (fp >>> k) (fm >>> k)
        (fp0 >>> k) (fm0 >>> k) (gp0 >>> k) (gm0 >>> k) := by
  induction k with
  | zero =>
    simp only [bv64_ushiftRight_zero]
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp only [bv64_ushiftRight_succ]
    rw [ih.1, ih.2]
    exact sntrupR3LinComb_shr1 (gp >>> m) (gm >>> m) (fp >>> m) (fm >>> m)
      (fp0 >>> m) (fm0 >>> m) (gp0 >>> m) (gm0 >>> m)

#print axioms sntrupR3LinComb_shift_equiv

private theorem bv64_lane_ule_one (x : BitVec 64) :
    BitVec.ule (x &&& BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = true := by
  bv_decide

private theorem bv64_lane_disjoint (x y : BitVec 64) (k : Nat)
    (h : (x &&& y) = BitVec.ofNat 64 0) :
    (((x >>> k) &&& BitVec.ofNat 64 1) &&& ((y >>> k) &&& BitVec.ofNat 64 1)) = BitVec.ofNat 64 0 := by
  have h1 : ∀ a b : BitVec 64, ((a &&& BitVec.ofNat 64 1) &&& (b &&& BitVec.ofNat 64 1)) =
      (a &&& b) &&& BitVec.ofNat 64 1 := by
    intro a b
    bv_decide
  have h2 : ∀ (n : Nat) (a b : BitVec 64), (a >>> n) &&& (b >>> n) = (a &&& b) >>> n := by
    intro n
    induction n with
    | zero =>
      intro a b
      rw [bv64_ushiftRight_zero, bv64_ushiftRight_zero, bv64_ushiftRight_zero]
    | succ m ih =>
      intro a b
      rw [bv64_ushiftRight_succ, bv64_ushiftRight_succ, bv64_ushiftRight_succ]
      have hshr1 : ∀ u v : BitVec 64, (u >>> 1) &&& (v >>> 1) = (u &&& v) >>> 1 := by
        intro u v
        bv_decide
      rw [hshr1, ih]
  have hz : ∀ n : Nat, (BitVec.ofNat 64 0 >>> n) = BitVec.ofNat 64 0 := by
    intro n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp
  rw [h1, h2, h, hz]
  bv_decide

theorem sntrupR3LinComb_gf3_all_lanes (k : Nat) (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64)
    (hg : (gp &&& gm) = BitVec.ofNat 64 0)
    (hf : (fp &&& fm) = BitVec.ofNat 64 0)
    (hf0 : (fp0 &&& fm0) = BitVec.ofNat 64 0)
    (hg0 : (gp0 &&& gm0) = BitVec.ofNat 64 0) :
    let posK := ((sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let negK := ((sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let g := ((gp >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((gm >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let f := ((fp >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((fm >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let f0 := ((fp0 >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((fm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let g0 := ((gp0 >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((gm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let lhs := posK - negK
    let rhs := g * f0 - f * g0
    BitVec.ule posK (BitVec.ofNat 8 1) = true ∧
      BitVec.ule negK (BitVec.ofNat 8 1) = true ∧
      (posK &&& negK) = BitVec.ofNat 8 0 ∧
      ((lhs == rhs) || (lhs == rhs + BitVec.ofNat 8 3) || (lhs == rhs - BitVec.ofNat 8 3)) = true := by
  have hsh := sntrupR3LinComb_shift_equiv k gp gm fp fm fp0 fm0 gp0 gm0
  have hmk := sntrupR3LinComb_mask_comm
    (gp >>> k) (gm >>> k) (fp >>> k) (fm >>> k)
    (fp0 >>> k) (fm0 >>> k) (gp0 >>> k) (gm0 >>> k)
    (BitVec.ofNat 64 1)
  have hlane := sntrupR3LinComb_gf3_lane
    ((gp >>> k) &&& BitVec.ofNat 64 1) ((gm >>> k) &&& BitVec.ofNat 64 1)
    ((fp >>> k) &&& BitVec.ofNat 64 1) ((fm >>> k) &&& BitVec.ofNat 64 1)
    ((fp0 >>> k) &&& BitVec.ofNat 64 1) ((fm0 >>> k) &&& BitVec.ofNat 64 1)
    ((gp0 >>> k) &&& BitVec.ofNat 64 1) ((gm0 >>> k) &&& BitVec.ofNat 64 1)
    (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _)
    (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _)
    (bv64_lane_disjoint gp gm k hg) (bv64_lane_disjoint fp fm k hf)
    (bv64_lane_disjoint fp0 fm0 k hf0) (bv64_lane_disjoint gp0 gm0 k hg0)
  dsimp only at hlane ⊢
  rw [hsh.1, hsh.2, hmk.1, hmk.2]
  exact hlane

#print axioms sntrupR3LinComb_gf3_all_lanes

end Spec.SNTRUPNTT
