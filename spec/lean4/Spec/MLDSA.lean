import Spec.Scalar

namespace Spec.MLDSA

def qNat : Nat := 8380417
def qInt : Int := 8380417
def rootZeta : Nat := 1753
def gamma2Low : Int := 95232
def gamma2High : Int := 261888

def bitRev8 (i : Nat) : Nat :=
  let b0 := (i >>> 0) &&& 1
  let b1 := (i >>> 1) &&& 1
  let b2 := (i >>> 2) &&& 1
  let b3 := (i >>> 3) &&& 1
  let b4 := (i >>> 4) &&& 1
  let b5 := (i >>> 5) &&& 1
  let b6 := (i >>> 6) &&& 1
  let b7 := (i >>> 7) &&& 1
  (b0 <<< 7) ||| (b1 <<< 6) ||| (b2 <<< 5) ||| (b3 <<< 4) |||
    (b4 <<< 3) ||| (b5 <<< 2) ||| (b6 <<< 1) ||| b7

def modPowAux (fuel base exp acc m : Nat) : Nat :=
  match fuel with
  | 0 => acc % m
  | k + 1 =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowAux k ((base * base) % m) (exp / 2) acc' m

def modPow (base exp m : Nat) : Nat :=
  modPowAux 16 (base % m) exp (1 % m) m

def checkPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, base => p base
  | k + 1, base => checkPow2 p k base && checkPow2 p k (base + 2 ^ k)

theorem checkPow2_sound (p : Nat → Bool) (k base : Nat)
    (h : checkPow2 p k base = true) (i : Nat) (hi : i < 2 ^ k) :
    p (base + i) = true := by
  induction k generalizing base i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [checkPow2] at h
    rw [Nat.add_zero]
    exact h
  | succ k ih =>
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ k
    · exact ih base h.1 i hlt
    · have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hge : i - 2 ^ k < 2 ^ k := by omega
      have hsum : base + 2 ^ k + (i - 2 ^ k) = base + i := by omega
      have res := ih (base + 2 ^ k) h.2 (i - 2 ^ k) hge
      rw [hsum] at res
      exact res

theorem checkPow2_fin (k : Nat) (P : Nat → Prop) [DecidablePred P]
    (h : checkPow2 (fun n => decide (P n)) k 0 = true)
    (b : Fin (2 ^ k)) : P b.val := by
  have hb := checkPow2_sound (fun n => decide (P n)) k 0 h b.val b.isLt
  rw [Nat.zero_add] at hb
  exact of_decide_eq_true hb

def nttZeta (k : Nat) : Int :=
  Int.ofNat (modPow rootZeta (bitRev8 k) qNat)

-- FIPS 204 Section 7.5 256-point NTT evaluation in Z_q[X]/(X^256 + 1).
def nttEvalAt (f : Vector Int 256) (i : Nat) : Int :=
  let z := Int.ofNat (modPow rootZeta (2 * bitRev8 i + 1) qNat)
  let rec loop (j : Nat) (acc powZ : Int) : Int :=
    match j with
    | 0 => acc % qInt
    | k + 1 =>
      let idx := 255 - k
      let c := f.get ⟨idx, by omega⟩
      loop k ((acc + c * powZ) % qInt) ((powZ * z) % qInt)
  loop 256 0 1

def ntt256Spec (f : Vector Int 256) : Vector Int 256 :=
  Vector.ofFn fun idx => nttEvalAt f idx.val

def pointwiseMul (a b : Vector Int 256) : Vector Int 256 :=
  Vector.ofFn fun idx => (a.get idx * b.get idx) % qInt

def ctButterfly (u v z : Int) : Int × Int :=
  ((u + z * v) % qInt, (u - z * v) % qInt)

def gsButterfly (x y z : Int) : Int × Int :=
  ((x + y) % qInt, ((x - y) * (-z)) % qInt)

def applyButterflyPair (bf : Int → Int → Int → Int × Int) (z : Int) (i0 i1 : Nat) (a : Array Int) : Array Int :=
  let pair := bf (a.getD i0 0) (a.getD i1 0) z
  (a.set! i0 pair.1).set! i1 pair.2

-- 8-layer iterative FIPS 204 Cooley-Tukey NTT over Z_q (matching internal/kernels/mldsa_ntt.go).
def nttLayer (f : Array Int) (len : Nat) : Array Int :=
  let blocks := 128 / len
  (List.range blocks).foldl (fun a b =>
    let z := nttZeta (blocks + b)
    let base := b * 2 * len
    (List.range len).foldl (fun acc j =>
      applyButterflyPair ctButterfly z (base + j) (base + j + len) acc) a) f

def ntt256Iter (f : Array Int) : Array Int :=
  let f := nttLayer f 128
  let f := nttLayer f 64
  let f := nttLayer f 32
  let f := nttLayer f 16
  let f := nttLayer f 8
  let f := nttLayer f 4
  let f := nttLayer f 2
  nttLayer f 1

-- 8-layer iterative FIPS 204 Gentleman-Sande INTT over Z_q (scaled by 256^-1 = 8347681 mod 8380417).
def inttLayer (f : Array Int) (len : Nat) : Array Int :=
  let blocks := 128 / len
  let zTop := 2 * blocks - 1
  (List.range blocks).foldl (fun a b =>
    let z := nttZeta (zTop - b)
    let base := b * 2 * len
    (List.range len).foldl (fun acc j =>
      applyButterflyPair gsButterfly z (base + j) (base + j + len) acc) a) f

def intt256Iter (f : Array Int) : Array Int :=
  let f := inttLayer f 1
  let f := inttLayer f 2
  let f := inttLayer f 4
  let f := inttLayer f 8
  let f := inttLayer f 16
  let f := inttLayer f 32
  let f := inttLayer f 64
  let f := inttLayer f 128
  f.map fun c => ((c * 8347681) % qInt + qInt) % qInt

def basisPoly (k : Nat) : Vector Int 256 :=
  Vector.ofFn fun i => if i.val == k then 1 else 0

theorem rootZeta_order_512 :
    modPow rootZeta 256 qNat = 8380416 ∧ modPow rootZeta 512 qNat = 1 := by
  decide

theorem inv256_mod_q :
    (256 * 8347681) % qNat = 1 := by
  decide

theorem montFactor_identity :
    ((256 * 41978) % qNat) = ((2 ^ 64) % qNat) := by
  decide

theorem pointwiseMul_comm (a b : Vector Int 256) :
    pointwiseMul a b = pointwiseMul b a := by
  simp only [pointwiseMul]
  congr 1
  funext idx
  rw [Int.mul_comm]

theorem ct_gs_butterfly_inversion (u v z zInv : Int) (hz : (z * zInv) % qInt = 1) :
    let p := ctButterfly u v z
    let g := gsButterfly p.1 p.2 (-zInv)
    g.1 % qInt = (2 * u) % qInt ∧ g.2 % qInt = (2 * v) % qInt := by
  simp only [ctButterfly, gsButterfly]
  constructor
  · rw [Int.emod_emod, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    have h1 : (u + z * v) + (u - z * v) = 2 * u := by omega
    rw [h1]
  · rw [Int.emod_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod, ← Int.mul_emod]
    have h2v : (2 : Int) * v = v + v := by omega
    have hu : (u + z * v) - (u - z * v) = z * v + z * v := by omega
    have h2 : ((u + z * v) - (u - z * v)) * (-(-zInv)) = (2 * v) * (z * zInv) := by
      rw [hu, h2v, Int.neg_neg, Int.add_mul, Int.add_mul]
      rw [Int.mul_assoc z v zInv, Int.mul_comm v zInv, ← Int.mul_assoc z zInv v, Int.mul_comm (z * zInv) v]
    rw [h2, Int.mul_emod, hz, Int.mul_one, Int.emod_emod]

theorem ctButterfly_linear (u1 v1 u2 v2 z : Int) :
    let p1 := ctButterfly u1 v1 z
    let p2 := ctButterfly u2 v2 z
    let ps := ctButterfly (u1 + u2) (v1 + v2) z
    ps.1 % qInt = (p1.1 + p2.1) % qInt ∧ ps.2 % qInt = (p1.2 + p2.2) % qInt := by
  simp only [ctButterfly]
  constructor
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : (u1 + u2) + z * (v1 + v2) = (u1 + z * v1) + (u2 + z * v2) := by
      simp only [Int.mul_add]; omega
    rw [h]
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : (u1 + u2) - z * (v1 + v2) = (u1 - z * v1) + (u2 - z * v2) := by
      simp only [Int.mul_add]; omega
    rw [h]

theorem gsButterfly_linear (x1 y1 x2 y2 z : Int) :
    let p1 := gsButterfly x1 y1 z
    let p2 := gsButterfly x2 y2 z
    let ps := gsButterfly (x1 + x2) (y1 + y2) z
    ps.1 % qInt = (p1.1 + p2.1) % qInt ∧ ps.2 % qInt = (p1.2 + p2.2) % qInt := by
  simp only [gsButterfly]
  constructor
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) := by omega
    rw [h]
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : ((x1 + x2) - (y1 + y2)) * (-z) = (x1 - y1) * (-z) + (x2 - y2) * (-z) := by
      rw [← Int.add_mul]; congr 1; omega
    rw [h]

def power2RoundSpec (a : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a1 := (a + (BitVec.ofNat 32 4095)) >>> 13
  let a0 := a - (a1 <<< 13)
  (a1, a0)

theorem power2Round_reconstruct (a : BitVec 32) (ha : BitVec.ult a (BitVec.ofNat 32 8380417)) :
    let p := power2RoundSpec a
    ((p.1 <<< 13) + p.2 == a) &&
    BitVec.slt (BitVec.ofInt 32 (-4096)) p.2 &&
    BitVec.sle p.2 (BitVec.ofNat 32 4096) := by
  simp only [power2RoundSpec]
  bv_decide

-- Pure functional layer representation enabling arbitrary-vector proofs over Fin 256 -> Int.
def intPow (x : Int) (e : Nat) : Int :=
  match e with
  | 0 => 1
  | k + 1 => (x * intPow x k) % qInt

def sumFin (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => (sumFin k g + g k) % qInt

def ntt256SpecFn (f : Fin 256 → Int) (idx : Fin 256) : Int :=
  let zNat := modPow rootZeta (2 * bitRev8 idx.val + 1) qNat
  sumFin 256 fun j =>
    f ⟨j % 256, Nat.mod_lt _ (by decide)⟩ * intPow (Int.ofNat zNat) j

def ctLayerFn (len : Nat) (f : Fin 256 → Int) (idx : Fin 256) : Int :=
  let blocks := 128 / len
  let block := idx.val / (2 * len)
  let z := nttZeta (blocks + block)
  if idx.val % (2 * len) < len then
    let partner : Fin 256 := ⟨(idx.val + len) % 256, Nat.mod_lt _ (by decide)⟩
    (f idx + z * f partner) % qInt
  else
    let partner : Fin 256 := ⟨idx.val - len, by have := idx.isLt; omega⟩
    (f partner - z * f idx) % qInt

def ntt256Fn (f : Fin 256 → Int) : Fin 256 → Int :=
  ctLayerFn 1 (ctLayerFn 2 (ctLayerFn 4 (ctLayerFn 8 (ctLayerFn 16 (ctLayerFn 32 (ctLayerFn 64 (ctLayerFn 128 f)))))))

def gsLayerFn (len : Nat) (f : Fin 256 → Int) (idx : Fin 256) : Int :=
  let blocks := 128 / len
  let zTop := 2 * blocks - 1
  let block := idx.val / (2 * len)
  let z := nttZeta (zTop - block)
  if idx.val % (2 * len) < len then
    let partner : Fin 256 := ⟨(idx.val + len) % 256, Nat.mod_lt _ (by decide)⟩
    (f idx + f partner) % qInt
  else
    let partner : Fin 256 := ⟨idx.val - len, by have := idx.isLt; omega⟩
    ((f partner - f idx) * (-z)) % qInt

def intt256Fn (f : Fin 256 → Int) : Fin 256 → Int :=
  let g := gsLayerFn 128 (gsLayerFn 64 (gsLayerFn 32 (gsLayerFn 16 (gsLayerFn 8 (gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 f)))))))
  fun i => (g i * 8347681) % qInt

def layerRoot : Nat → Nat → Int
  | 0, _ => -1
  | s + 1, b =>
    let z := nttZeta (2 ^ s + b / 2)
    if b % 2 == 0 then z else -z

def polyModStage (s : Nat) (f : Fin 256 → Int) (idx : Fin 256) : Int :=
  let L := 2 ^ (8 - s)
  let b := idx.val / L
  let j := idx.val % L
  let r := layerRoot s b
  sumFin (2 ^ s) fun m =>
    f ⟨(j + m * L) % 256, Nat.mod_lt _ (by decide)⟩ * intPow r m

theorem intPow_mod (a b : Int) (hab : a % qInt = b % qInt) (m : Nat) :
    intPow a m % qInt = intPow b m % qInt := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [intPow, Int.emod_emod]
    rw [Int.mul_emod a, Int.mul_emod b, hab, ih]

theorem intPow_even (z r : Int) (hsq : (z * z) % qInt = r % qInt) (m : Nat) :
    intPow z (2 * m) % qInt = intPow r m % qInt := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [intPow, Int.emod_emod]
    rw [Int.mul_emod z ((z * intPow z (2 * k)) % qInt), Int.emod_emod, ← Int.mul_emod]
    rw [← Int.mul_assoc, Int.mul_emod (z * z), hsq, ih, ← Int.mul_emod]

theorem intPow_odd (z r : Int) (hsq : (z * z) % qInt = r % qInt) (m : Nat) :
    intPow z (2 * m + 1) % qInt = (z * intPow r m) % qInt := by
  simp only [intPow, Int.emod_emod]
  rw [Int.mul_emod z (intPow z (2 * m)), intPow_even z r hsq m, ← Int.mul_emod]

theorem sumFin_congr (n : Nat) (g1 g2 : Nat → Int)
    (h : ∀ m : Nat, m < n → g1 m % qInt = g2 m % qInt) :
    sumFin n g1 % qInt = sumFin n g2 % qInt := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, Int.emod_emod]
    rw [Int.add_emod (sumFin k g1), Int.add_emod (sumFin k g2)]
    rw [ih (fun m hm => h m (by omega)), h k (by omega)]

theorem sumFin_scale (n : Nat) (c : Int) (g : Nat → Int) :
    sumFin n (fun m => c * g m) % qInt = (c * sumFin n g) % qInt := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, Int.emod_emod]
    rw [Int.add_emod (sumFin k (fun m => c * g m)), ih, ← Int.add_emod, ← Int.mul_add]
    rw [Int.mul_emod c ((sumFin k g + g k) % qInt), Int.emod_emod, ← Int.mul_emod]

theorem sumFin_double (n : Nat) (g : Nat → Int) :
    sumFin (2 * n) g % qInt =
      (sumFin n (fun m => g (2 * m)) + sumFin n (fun m => g (2 * m + 1))) % qInt := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [sumFin, Int.emod_emod]
    rw [Int.add_emod ((sumFin (2 * k) g + g (2 * k)) % qInt), Int.emod_emod]
    rw [Int.add_emod (sumFin (2 * k) g), ih]
    rw [← Int.add_emod (sumFin k (fun m => g (2 * m)) + sumFin k (fun m => g (2 * m + 1))) (g (2 * k))]
    rw [← Int.add_emod, ← Int.add_emod]
    have hre : (sumFin k (fun m => g (2 * m)) + sumFin k (fun m => g (2 * m + 1))) + g (2 * k) + g (2 * k + 1) =
        (sumFin k (fun m => g (2 * m)) + g (2 * k)) + (sumFin k (fun m => g (2 * m + 1)) + g (2 * k + 1)) := by
      omega
    rw [hre]

theorem ctLayerFn_mod (len : Nat) (a b : Fin 256 → Int)
    (hab : ∀ j : Fin 256, a j % qInt = b j % qInt) (idx : Fin 256) :
    ctLayerFn len a idx % qInt = ctLayerFn len b idx % qInt := by
  simp only [ctLayerFn]
  split
  · rw [Int.emod_emod, Int.emod_emod, Int.add_emod (a idx), Int.add_emod (b idx)]
    rw [Int.mul_emod _ (a _), Int.mul_emod _ (b _), hab idx, hab _]
  · rw [Int.emod_emod, Int.emod_emod, Int.sub_emod (a _), Int.sub_emod (b _)]
    rw [Int.mul_emod _ (a idx), Int.mul_emod _ (b idx), hab idx, hab _]

theorem gsLayerFn_mod (len : Nat) (a b : Fin 256 → Int)
    (hab : ∀ j : Fin 256, a j % qInt = b j % qInt) (idx : Fin 256) :
    gsLayerFn len a idx % qInt = gsLayerFn len b idx % qInt := by
  simp only [gsLayerFn]
  split
  · rw [Int.emod_emod, Int.emod_emod, Int.add_emod (a idx), Int.add_emod (b idx), hab idx, hab _]
  · rw [Int.emod_emod, Int.emod_emod, Int.mul_emod (a _ - a idx), Int.mul_emod (b _ - b idx)]
    rw [Int.sub_emod (a _), Int.sub_emod (b _), hab idx, hab _]

theorem gsLayerFn_scale (len : Nat) (c : Int) (a : Fin 256 → Int) (idx : Fin 256) :
    gsLayerFn len (fun j => c * a j) idx % qInt = (c * gsLayerFn len a idx) % qInt := by
  simp only [gsLayerFn]
  split
  · rw [Int.emod_emod, ← Int.mul_add, Int.mul_emod c ((a idx + a _) % qInt), Int.emod_emod, ← Int.mul_emod]
  · have h : (c * a ⟨idx.val - len, by have := idx.isLt; omega⟩ - c * a idx) * (-nttZeta (2 * (128 / len) - 1 - idx.val / (2 * len))) =
        c * ((a ⟨idx.val - len, by have := idx.isLt; omega⟩ - a idx) * (-nttZeta (2 * (128 / len) - 1 - idx.val / (2 * len)))) := by
      rw [← Int.mul_assoc c, Int.mul_comm c (a _ - a idx), Int.sub_mul (a _) (a idx) c, Int.mul_comm (a _) c, Int.mul_comm (a idx) c]
    rw [Int.emod_emod, h, Int.mul_emod c (((a _ - a idx) * _) % qInt), Int.emod_emod, ← Int.mul_emod]

theorem gsLayerFn_ctLayerFn_step (len : Nat)
    (hinv : ∀ b : Fin (128 / len), (nttZeta (128 / len + b.val) * (-nttZeta (2 * (128 / len) - 1 - b.val))) % qInt = 1)
    (hblk : ∀ x : Nat, x < 256 → x / (2 * len) < 128 / len)
    (hlo : ∀ x : Nat, x < 256 → x % (2 * len) < len →
      (x + len) % 256 = x + len ∧ ¬((x + len) % (2 * len) < len) ∧ (x + len) / (2 * len) = x / (2 * len) ∧ x + len - len = x)
    (hhi : ∀ x : Nat, x < 256 → ¬(x % (2 * len) < len) →
      (x - len) % (2 * len) < len ∧ (x - len) / (2 * len) = x / (2 * len) ∧ (x - len + len) % 256 = x)
    (f : Fin 256 → Int) (idx : Fin 256) :
    gsLayerFn len (ctLayerFn len f) idx % qInt = (2 * f idx) % qInt := by
  simp only [gsLayerFn]
  by_cases hlt : idx.val % (2 * len) < len
  · simp only [hlt, ite_true, ctLayerFn]
    have hp := hlo idx.val idx.isLt hlt
    have hp1 := hp.1
    have hp2 := hp.2.1
    have hp3 := hp.2.2.1
    have hp4 := hp.2.2.2
    have hpeq : (⟨(idx.val + len) % 256 - len, by have := Nat.mod_lt (idx.val + len) (by decide : 0 < 256); omega⟩ : Fin 256) = idx := by
      apply Fin.ext; simp only [hp1, hp4]
    rw [hpeq]
    simp only [hp1, hp2, ite_false, hp3]
    have hinv_b := hinv ⟨idx.val / (2 * len), hblk idx.val idx.isLt⟩
    have hbf := (ct_gs_butterfly_inversion (f idx) (f ⟨(idx.val + len) % 256, Nat.mod_lt _ (by decide)⟩)
      (nttZeta (128 / len + idx.val / (2 * len))) (-nttZeta (2 * (128 / len) - 1 - idx.val / (2 * len))) hinv_b).1
    simp only [ctButterfly, gsButterfly, hp1] at hbf
    exact hbf
  · simp only [hlt, ite_false, ctLayerFn]
    have hp := hhi idx.val idx.isLt hlt
    have hp1 := hp.1
    have hp2 := hp.2.1
    have hp3 := hp.2.2
    have hpeq : (⟨(idx.val - len + len) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = idx := by
      apply Fin.ext; exact hp3
    rw [hpeq]
    simp only [hp1, ite_true, hp2]
    have hinv_b := hinv ⟨idx.val / (2 * len), hblk idx.val idx.isLt⟩
    have hbf := (ct_gs_butterfly_inversion (f ⟨idx.val - len, by have := idx.isLt; omega⟩) (f idx)
      (nttZeta (128 / len + idx.val / (2 * len))) (-nttZeta (2 * (128 / len) - 1 - idx.val / (2 * len))) hinv_b).2
    simp only [ctButterfly, gsButterfly, Int.neg_neg] at hbf
    exact hbf

theorem ctLayerFn_polyModStage_step (s len : Nat)
    (hlen : 2 ^ (8 - s) = 2 * len)
    (hlen1 : 2 ^ (8 - (s + 1)) = len)
    (h2s : 2 ^ (s + 1) = 2 * 2 ^ s)
    (hblk : 128 / len = 2 ^ s)
    (hblt : ∀ x : Nat, x < 256 → x / (2 * len) < 2 ^ s)
    (hsq : ∀ b : Fin (2 ^ s), (nttZeta (2 ^ s + b.val) * nttZeta (2 ^ s + b.val)) % qInt = layerRoot s b.val % qInt)
    (hlo : ∀ x : Nat, x < 256 → x % (2 * len) < len →
      (x + len) % 256 = x + len ∧ (x + len) / (2 * len) = x / (2 * len) ∧
      (x + len) % (2 * len) = x % len + len ∧ x % (2 * len) = x % len ∧ x / len = 2 * (x / (2 * len)))
    (hhi : ∀ x : Nat, x < 256 → ¬(x % (2 * len) < len) →
      (x - len) / (2 * len) = x / (2 * len) ∧ (x - len) % (2 * len) = x % len ∧
      x % (2 * len) = x % len + len ∧ x / len = 2 * (x / (2 * len)) + 1)
    (f : Fin 256 → Int) (idx : Fin 256) :
    ctLayerFn len (polyModStage s f) idx % qInt = polyModStage (s + 1) f idx % qInt := by
  simp only [ctLayerFn, polyModStage, hlen, hlen1, h2s, hblk]
  have hsq_b := hsq ⟨idx.val / (2 * len), hblt idx.val idx.isLt⟩
  by_cases hlt : idx.val % (2 * len) < len
  · simp only [hlt, ite_true]
    have hp := hlo idx.val idx.isLt hlt
    have hp1 := hp.1
    have hp2 := hp.2.1
    have hp3 := hp.2.2.1
    have hp4 := hp.2.2.2.1
    have hp5 := hp.2.2.2.2
    have hmod2 : (2 * (idx.val / (2 * len))) % 2 = 0 := by omega
    have hdiv2 : (2 * (idx.val / (2 * len))) / 2 = idx.val / (2 * len) := by omega
    have hroot : layerRoot (s + 1) (idx.val / len) = nttZeta (2 ^ s + idx.val / (2 * len)) := by
      rw [hp5]; simp only [layerRoot, hmod2, hdiv2, beq_self_eq_true, ite_true]
    rw [hroot, sumFin_double, Int.emod_emod]
    rw [Int.add_emod (sumFin (2 ^ s) _), Int.add_emod (sumFin (2 ^ s) _)]
    congr 1
    · congr 1
      · apply sumFin_congr
        intro m _
        have hidx : (idx.val % (2 * len) + m * (2 * len)) % 256 = (idx.val % len + 2 * m * len) % 256 := by
          rw [hp4]; congr 1; rw [← Nat.mul_assoc m 2 len, Nat.mul_comm m 2]
        have harg : (⟨(idx.val % (2 * len) + m * (2 * len)) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) =
            ⟨(idx.val % len + 2 * m * len) % 256, Nat.mod_lt _ (by decide)⟩ := Fin.ext hidx
        rw [harg, Int.mul_emod, Int.mul_emod (f _), intPow_even _ _ hsq_b m]
      · rw [← sumFin_scale]
        apply sumFin_congr
        intro m _
        have hidx : ((idx.val + len) % 256 % (2 * len) + m * (2 * len)) % 256 =
            (idx.val % len + (2 * m + 1) * len) % 256 := by
          rw [hp1, hp3]; congr 1; rw [Nat.add_mul (2 * m) 1 len, Nat.one_mul, ← Nat.mul_assoc m 2 len, Nat.mul_comm m 2]; omega
        have harg : (⟨((idx.val + len) % 256 % (2 * len) + m * (2 * len)) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) =
            ⟨(idx.val % len + (2 * m + 1) * len) % 256, Nat.mod_lt _ (by decide)⟩ := Fin.ext hidx
        rw [harg, hp1, hp2, Int.mul_left_comm, Int.mul_emod, Int.mul_emod (f _), intPow_odd _ _ hsq_b m]
  · simp only [hlt, ite_false]
    have hp := hhi idx.val idx.isLt hlt
    have hp1 := hp.1
    have hp2 := hp.2.1
    have hp3 := hp.2.2.1
    have hp4 := hp.2.2.2
    have hmod2 : (2 * (idx.val / (2 * len)) + 1) % 2 = 1 := by omega
    have hdiv2 : (2 * (idx.val / (2 * len)) + 1) / 2 = idx.val / (2 * len) := by omega
    have hroot : layerRoot (s + 1) (idx.val / len) = -nttZeta (2 ^ s + idx.val / (2 * len)) := by
      rw [hp4]; simp only [layerRoot, hmod2, hdiv2]; rfl
    have hsq_neg : ((-nttZeta (2 ^ s + idx.val / (2 * len))) * (-nttZeta (2 ^ s + idx.val / (2 * len)))) % qInt =
        layerRoot s (idx.val / (2 * len)) % qInt := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact hsq_b
    have hsub : ∀ a b : Int, a - nttZeta (2 ^ s + idx.val / (2 * len)) * b =
        a + (-nttZeta (2 ^ s + idx.val / (2 * len))) * b := by
      intro a b; rw [Int.neg_mul]; omega
    rw [hroot, hsub, sumFin_double, Int.emod_emod]
    rw [Int.add_emod (sumFin (2 ^ s) _), Int.add_emod (sumFin (2 ^ s) _)]
    congr 1
    · congr 1
      · apply sumFin_congr
        intro m _
        have hidx : ((idx.val - len) % (2 * len) + m * (2 * len)) % 256 = (idx.val % len + 2 * m * len) % 256 := by
          rw [hp2]; congr 1; rw [← Nat.mul_assoc m 2 len, Nat.mul_comm m 2]
        have harg : (⟨((idx.val - len) % (2 * len) + m * (2 * len)) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) =
            ⟨(idx.val % len + 2 * m * len) % 256, Nat.mod_lt _ (by decide)⟩ := Fin.ext hidx
        rw [hp1, harg, Int.mul_emod, Int.mul_emod (f _), intPow_even _ _ hsq_neg m]
      · rw [← sumFin_scale]
        apply sumFin_congr
        intro m _
        have hidx : (idx.val % (2 * len) + m * (2 * len)) % 256 =
            (idx.val % len + (2 * m + 1) * len) % 256 := by
          rw [hp3]; congr 1; rw [Nat.add_mul (2 * m) 1 len, Nat.one_mul, ← Nat.mul_assoc m 2 len, Nat.mul_comm m 2]; omega
        have harg : (⟨(idx.val % (2 * len) + m * (2 * len)) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) =
            ⟨(idx.val % len + (2 * m + 1) * len) % 256, Nat.mod_lt _ (by decide)⟩ := Fin.ext hidx
        rw [harg, Int.mul_left_comm, Int.mul_emod, Int.mul_emod (f _), intPow_odd _ _ hsq_neg m]

theorem polyModStage_zero (f : Fin 256 → Int) (idx : Fin 256) :
    polyModStage 0 f idx % qInt = f idx % qInt := by
  have hL : 2 ^ (8 - 0) = 256 := rfl
  have hN : 2 ^ 0 = 1 := rfl
  have hmod : idx.val % 256 = idx.val := Nat.mod_eq_of_lt idx.isLt
  have harg : (⟨(idx.val % 256 + 0 * 256) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = idx := by
    apply Fin.ext; simp [hmod]
  simp only [polyModStage, hL, hN, sumFin, intPow, Int.emod_emod, Int.zero_add, Int.mul_one, harg]

theorem intPow_add (r : Int) (a b : Nat) :
    intPow r (a + b) % qInt = (intPow r a * intPow r b) % qInt := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    simp only [intPow, Int.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [intPow, Int.emod_emod]
    rw [Int.mul_emod r (intPow r (k + b)), ih, ← Int.mul_emod, ← Int.mul_assoc]
    rw [Int.mul_emod ((r * intPow r k) % qInt), Int.emod_emod, ← Int.mul_emod]

theorem intPow_mul (r : Int) (a b : Nat) :
    intPow r (a * b) % qInt = intPow (intPow r a) b % qInt := by
  induction b with
  | zero => simp only [Nat.mul_zero, intPow]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (a * k) a, intPow_add]
    simp only [intPow, Int.emod_emod]
    rw [Int.mul_emod (intPow r a) (intPow r (a * k)), ih, ← Int.mul_emod]

theorem intPow_one (m : Nat) : intPow 1 m % qInt = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    simp only [intPow, Int.emod_emod, Int.one_mul]
    exact ih

theorem intPow_neg_one_odd (t : Nat) : intPow (-1) (2 * t + 1) % qInt = (-1) % qInt := by
  induction t with
  | zero => decide
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hsq : intPow (-1) 2 % qInt = 1 := by decide
    rw [h2, intPow_add, Int.mul_emod, ih, hsq, Int.mul_one, Int.emod_emod]

theorem pow_ne_one_of_half_neg_one (e : Nat) (r : Int)
    (hhalf : intPow r (2 ^ e) % qInt = (-1) % qInt)
    (k : Nat) (hk0 : 0 < k) (hkle : k < 2 ^ (e + 1)) :
    intPow r k % qInt ≠ 1 := by
  induction e generalizing r k with
  | zero =>
    have h2 : 2 ^ 1 = 2 := rfl
    have hk1 : k = 1 := by omega
    subst hk1
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1] at hhalf
    rw [hhalf]
    decide
  | succ e ih =>
    by_cases heven : k % 2 = 0
    · have hk_eq : k = 2 * (k / 2) := by omega
      have hk0' : 0 < k / 2 := by omega
      have hpow : 2 ^ (e + 2) = 2 * 2 ^ (e + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hkle' : k / 2 < 2 ^ (e + 1) := by omega
      have hhalf' : intPow (intPow r 2) (2 ^ e) % qInt = (-1) % qInt := by
        rw [← intPow_mul, Nat.mul_comm 2 (2 ^ e), ← Nat.pow_succ]
        exact hhalf
      rw [hk_eq, intPow_mul]
      exact ih (intPow r 2) hhalf' (k / 2) hk0' hkle'
    · intro h1
      have hk_eq : k = 2 * (k / 2) + 1 := by omega
      have h1' : intPow r k % qInt = (1 : Int) % qInt := by rw [h1]; decide
      have hmul1 : intPow r (k * 2 ^ (e + 1)) % qInt = 1 := by
        rw [intPow_mul, intPow_mod _ 1 h1', intPow_one]
      have hmul2 : intPow r (k * 2 ^ (e + 1)) % qInt = (-1) % qInt := by
        rw [Nat.mul_comm, intPow_mul, intPow_mod _ (-1) hhalf, hk_eq, intPow_neg_one_odd]
      rw [hmul1] at hmul2
      have hne : (1 : Int) ≠ (-1) % qInt := by decide
      exact hne hmul2

theorem distinct_of_lt_pow2 (e : Nat) (r : Int)
    (hhalf : intPow r (2 ^ e) % qInt = (-1) % qInt)
    (a b : Nat) (hab : a < b) (hb : b < 2 ^ e) :
    intPow r (2 * a + 1) % qInt ≠ intPow r (2 * b + 1) % qInt := by
  intro heq
  have hfull : intPow r (2 ^ (e + 1)) % qInt = 1 := by
    have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by
      have hp := Nat.pow_succ 2 e
      omega
    rw [h2, intPow_add, Int.mul_emod, hhalf, ← Int.mul_emod]
    decide
  have hpow2 : 2 ^ (e + 1) = 2 * 2 ^ e := by
    rw [Nat.pow_succ, Nat.mul_comm]
  let c := 2 ^ (e + 1) - (2 * a + 1)
  let d := 2 * (b - a)
  have hac : 2 * a + 1 + c = 2 ^ (e + 1) := by omega
  have hbc : 2 * b + 1 + c = 2 ^ (e + 1) + d := by omega
  have hd0 : 0 < d := by omega
  have hdlt : d < 2 ^ (e + 1) := by omega
  have hmul : intPow r (2 * a + 1 + c) % qInt = intPow r (2 * b + 1 + c) % qInt := by
    rw [intPow_add, intPow_add, Int.mul_emod (intPow r (2 * a + 1)), Int.mul_emod (intPow r (2 * b + 1)), heq]
  rw [hac, hbc, hfull, intPow_add, Int.mul_emod (intPow r (2 ^ (e + 1))), hfull, Int.one_mul, Int.emod_emod] at hmul
  exact pow_ne_one_of_half_neg_one e r hhalf d hd0 hdlt hmul.symm

theorem rootZeta_half_neg_one : intPow (Int.ofNat rootZeta) (2 ^ 8) % qInt = (-1) % qInt := by
  have s1 : intPow 1753 256 % qInt = intPow 3073009 128 % qInt := intPow_even 1753 3073009 (by decide) 128
  have s2 : intPow 3073009 128 % qInt = intPow 3602218 64 % qInt := intPow_even 3073009 3602218 (by decide) 64
  have s3 : intPow 3602218 64 % qInt = intPow 5010068 32 % qInt := intPow_even 3602218 5010068 (by decide) 32
  have s4 : intPow 5010068 32 % qInt = intPow 7778734 16 % qInt := intPow_even 5010068 7778734 (by decide) 16
  have s5 : intPow 7778734 16 % qInt = intPow 5178923 8 % qInt := intPow_even 7778734 5178923 (by decide) 8
  have s6 : intPow 5178923 8 % qInt = intPow 3765607 4 % qInt := intPow_even 5178923 3765607 (by decide) 4
  have s7 : intPow 3765607 4 % qInt = intPow 4808194 2 % qInt := intPow_even 3765607 4808194 (by decide) 2
  have s8 : intPow 4808194 2 % qInt = (-1) % qInt := by decide
  change intPow 1753 256 % qInt = (-1) % qInt
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

theorem bitRev8_invol (i : Fin 256) : bitRev8 (bitRev8 i.val) = i.val :=
  checkPow2_fin 8 (fun n => bitRev8 (bitRev8 n) = n) (by decide) i

theorem bitRev8_lt (i : Fin 256) : bitRev8 i.val < 256 :=
  checkPow2_fin 8 (fun n => bitRev8 n < 256) (by decide) i

theorem all_ntt_roots_distinct_mod_q (i j : Fin 256) (hij : i ≠ j) :
    intPow (Int.ofNat rootZeta) (2 * bitRev8 i.val + 1) % qInt ≠
      intPow (Int.ofNat rootZeta) (2 * bitRev8 j.val + 1) % qInt := by
  have hne : bitRev8 i.val ≠ bitRev8 j.val := by
    intro heq
    apply hij
    apply Fin.ext
    have hi := bitRev8_invol i
    have hj := bitRev8_invol j
    rw [← hi, ← hj, heq]
  have hlt_i : bitRev8 i.val < 2 ^ 8 := bitRev8_lt i
  have hlt_j : bitRev8 j.val < 2 ^ 8 := bitRev8_lt j
  by_cases h : bitRev8 i.val < bitRev8 j.val
  · exact distinct_of_lt_pow2 8 (Int.ofNat rootZeta) rootZeta_half_neg_one (bitRev8 i.val) (bitRev8 j.val) h hlt_j
  · have hgt : bitRev8 j.val < bitRev8 i.val := by omega
    intro heq
    exact distinct_of_lt_pow2 8 (Int.ofNat rootZeta) rootZeta_half_neg_one (bitRev8 j.val) (bitRev8 i.val) hgt hlt_i heq.symm

theorem layerSq0 : ∀ b : Fin (2 ^ 0), (nttZeta (2 ^ 0 + b.val) * nttZeta (2 ^ 0 + b.val)) % qInt = layerRoot 0 b.val % qInt :=
  checkPow2_fin 0 (fun n => (nttZeta (2 ^ 0 + n) * nttZeta (2 ^ 0 + n)) % qInt = layerRoot 0 n % qInt) (by decide)
theorem layerSq1 : ∀ b : Fin (2 ^ 1), (nttZeta (2 ^ 1 + b.val) * nttZeta (2 ^ 1 + b.val)) % qInt = layerRoot 1 b.val % qInt :=
  checkPow2_fin 1 (fun n => (nttZeta (2 ^ 1 + n) * nttZeta (2 ^ 1 + n)) % qInt = layerRoot 1 n % qInt) (by decide)
theorem layerSq2 : ∀ b : Fin (2 ^ 2), (nttZeta (2 ^ 2 + b.val) * nttZeta (2 ^ 2 + b.val)) % qInt = layerRoot 2 b.val % qInt :=
  checkPow2_fin 2 (fun n => (nttZeta (2 ^ 2 + n) * nttZeta (2 ^ 2 + n)) % qInt = layerRoot 2 n % qInt) (by decide)
theorem layerSq3 : ∀ b : Fin (2 ^ 3), (nttZeta (2 ^ 3 + b.val) * nttZeta (2 ^ 3 + b.val)) % qInt = layerRoot 3 b.val % qInt :=
  checkPow2_fin 3 (fun n => (nttZeta (2 ^ 3 + n) * nttZeta (2 ^ 3 + n)) % qInt = layerRoot 3 n % qInt) (by decide)
theorem layerSq4 : ∀ b : Fin (2 ^ 4), (nttZeta (2 ^ 4 + b.val) * nttZeta (2 ^ 4 + b.val)) % qInt = layerRoot 4 b.val % qInt :=
  checkPow2_fin 4 (fun n => (nttZeta (2 ^ 4 + n) * nttZeta (2 ^ 4 + n)) % qInt = layerRoot 4 n % qInt) (by decide)
theorem layerSq5 : ∀ b : Fin (2 ^ 5), (nttZeta (2 ^ 5 + b.val) * nttZeta (2 ^ 5 + b.val)) % qInt = layerRoot 5 b.val % qInt :=
  checkPow2_fin 5 (fun n => (nttZeta (2 ^ 5 + n) * nttZeta (2 ^ 5 + n)) % qInt = layerRoot 5 n % qInt) (by decide)
theorem layerSq6 : ∀ b : Fin (2 ^ 6), (nttZeta (2 ^ 6 + b.val) * nttZeta (2 ^ 6 + b.val)) % qInt = layerRoot 6 b.val % qInt :=
  checkPow2_fin 6 (fun n => (nttZeta (2 ^ 6 + n) * nttZeta (2 ^ 6 + n)) % qInt = layerRoot 6 n % qInt) (by decide)
theorem layerSq7 : ∀ b : Fin (2 ^ 7), (nttZeta (2 ^ 7 + b.val) * nttZeta (2 ^ 7 + b.val)) % qInt = layerRoot 7 b.val % qInt :=
  checkPow2_fin 7 (fun n => (nttZeta (2 ^ 7 + n) * nttZeta (2 ^ 7 + n)) % qInt = layerRoot 7 n % qInt) (by decide)

theorem layerInv1 : ∀ b : Fin (128 / 1), (nttZeta (128 / 1 + b.val) * (-nttZeta (2 * (128 / 1) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 7 (fun n => (nttZeta (128 / 1 + n) * (-nttZeta (2 * (128 / 1) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv2 : ∀ b : Fin (128 / 2), (nttZeta (128 / 2 + b.val) * (-nttZeta (2 * (128 / 2) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 6 (fun n => (nttZeta (128 / 2 + n) * (-nttZeta (2 * (128 / 2) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv4 : ∀ b : Fin (128 / 4), (nttZeta (128 / 4 + b.val) * (-nttZeta (2 * (128 / 4) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 5 (fun n => (nttZeta (128 / 4 + n) * (-nttZeta (2 * (128 / 4) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv8 : ∀ b : Fin (128 / 8), (nttZeta (128 / 8 + b.val) * (-nttZeta (2 * (128 / 8) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 4 (fun n => (nttZeta (128 / 8 + n) * (-nttZeta (2 * (128 / 8) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv16 : ∀ b : Fin (128 / 16), (nttZeta (128 / 16 + b.val) * (-nttZeta (2 * (128 / 16) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 3 (fun n => (nttZeta (128 / 16 + n) * (-nttZeta (2 * (128 / 16) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv32 : ∀ b : Fin (128 / 32), (nttZeta (128 / 32 + b.val) * (-nttZeta (2 * (128 / 32) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 2 (fun n => (nttZeta (128 / 32 + n) * (-nttZeta (2 * (128 / 32) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv64 : ∀ b : Fin (128 / 64), (nttZeta (128 / 64 + b.val) * (-nttZeta (2 * (128 / 64) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 1 (fun n => (nttZeta (128 / 64 + n) * (-nttZeta (2 * (128 / 64) - 1 - n))) % qInt = 1) (by decide)
theorem layerInv128 : ∀ b : Fin (128 / 128), (nttZeta (128 / 128 + b.val) * (-nttZeta (2 * (128 / 128) - 1 - b.val))) % qInt = 1 :=
  checkPow2_fin 0 (fun n => (nttZeta (128 / 128 + n) * (-nttZeta (2 * (128 / 128) - 1 - n))) % qInt = 1) (by decide)

theorem layerRoot_final_eq_spec :
    ∀ b : Fin 256, layerRoot 8 b.val % qInt = Int.ofNat (modPow rootZeta (2 * bitRev8 b.val + 1) qNat) % qInt :=
  checkPow2_fin 8 (fun n => layerRoot 8 n % qInt = Int.ofNat (modPow rootZeta (2 * bitRev8 n + 1) qNat) % qInt) (by decide)

theorem ntt256Fn_eq_spec (f : Fin 256 → Int) (i : Fin 256) :
    ntt256Fn f i % qInt = ntt256SpecFn f i % qInt := by
  have h0 : ∀ j : Fin 256, polyModStage 0 f j % qInt = f j % qInt := polyModStage_zero f
  have h1 : ∀ j : Fin 256, ctLayerFn 128 f j % qInt = polyModStage 1 f j % qInt := fun j => by
    rw [← ctLayerFn_mod 128 (polyModStage 0 f) f h0 j]
    exact ctLayerFn_polyModStage_step 0 128 rfl rfl rfl rfl (by intro x hx; omega) layerSq0
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h2 : ∀ j : Fin 256, ctLayerFn 64 (ctLayerFn 128 f) j % qInt = polyModStage 2 f j % qInt := fun j => by
    rw [ctLayerFn_mod 64 _ _ h1 j]
    exact ctLayerFn_polyModStage_step 1 64 rfl rfl rfl rfl (by intro x hx; omega) layerSq1
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h3 : ∀ j : Fin 256, ctLayerFn 32 (ctLayerFn 64 (ctLayerFn 128 f)) j % qInt = polyModStage 3 f j % qInt := fun j => by
    rw [ctLayerFn_mod 32 _ _ h2 j]
    exact ctLayerFn_polyModStage_step 2 32 rfl rfl rfl rfl (by intro x hx; omega) layerSq2
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h4 : ∀ j : Fin 256, ctLayerFn 16 (ctLayerFn 32 (ctLayerFn 64 (ctLayerFn 128 f))) j % qInt = polyModStage 4 f j % qInt := fun j => by
    rw [ctLayerFn_mod 16 _ _ h3 j]
    exact ctLayerFn_polyModStage_step 3 16 rfl rfl rfl rfl (by intro x hx; omega) layerSq3
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h5 : ∀ j : Fin 256, ctLayerFn 8 (ctLayerFn 16 (ctLayerFn 32 (ctLayerFn 64 (ctLayerFn 128 f)))) j % qInt = polyModStage 5 f j % qInt := fun j => by
    rw [ctLayerFn_mod 8 _ _ h4 j]
    exact ctLayerFn_polyModStage_step 4 8 rfl rfl rfl rfl (by intro x hx; omega) layerSq4
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h6 : ∀ j : Fin 256, ctLayerFn 4 (ctLayerFn 8 (ctLayerFn 16 (ctLayerFn 32 (ctLayerFn 64 (ctLayerFn 128 f))))) j % qInt = polyModStage 6 f j % qInt := fun j => by
    rw [ctLayerFn_mod 4 _ _ h5 j]
    exact ctLayerFn_polyModStage_step 5 4 rfl rfl rfl rfl (by intro x hx; omega) layerSq5
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h7 : ∀ j : Fin 256, ctLayerFn 2 (ctLayerFn 4 (ctLayerFn 8 (ctLayerFn 16 (ctLayerFn 32 (ctLayerFn 64 (ctLayerFn 128 f)))))) j % qInt = polyModStage 7 f j % qInt := fun j => by
    rw [ctLayerFn_mod 2 _ _ h6 j]
    exact ctLayerFn_polyModStage_step 6 2 rfl rfl rfl rfl (by intro x hx; omega) layerSq6
      (by intro x hx h; omega) (by intro x hx h; omega) f j
  have h8 : ntt256Fn f i % qInt = polyModStage 8 f i % qInt := by
    simp only [ntt256Fn]
    rw [ctLayerFn_mod 1 _ _ h7 i]
    exact ctLayerFn_polyModStage_step 7 1 rfl rfl rfl rfl (by intro x hx; omega) layerSq7
      (by intro x hx h; omega) (by intro x hx h; omega) f i
  rw [h8]
  have hL : 2 ^ (8 - 8) = 1 := rfl
  have hN : 2 ^ 8 = 256 := rfl
  simp only [polyModStage, hL, hN, ntt256SpecFn]
  apply sumFin_congr
  intro m _
  have hidx : (i.val % 1 + m * 1) % 256 = m % 256 := by congr 1; omega
  have harg : (⟨(i.val % 1 + m * 1) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) =
      ⟨m % 256, Nat.mod_lt _ (by decide)⟩ := Fin.ext hidx
  have hdiv : i.val / 1 = i.val := by omega
  rw [harg, hdiv, Int.mul_emod, Int.mul_emod (f _), intPow_mod _ _ (layerRoot_final_eq_spec i) m]

theorem intt256Fn_ntt256Fn (f : Fin 256 → Int) (i : Fin 256) :
    intt256Fn (ntt256Fn f) i % qInt = f i % qInt := by
  let f1 := ctLayerFn 128 f
  let f2 := ctLayerFn 64 f1
  let f3 := ctLayerFn 32 f2
  let f4 := ctLayerFn 16 f3
  let f5 := ctLayerFn 8 f4
  let f6 := ctLayerFn 4 f5
  let f7 := ctLayerFn 2 f6
  have g1 : ∀ j : Fin 256, gsLayerFn 1 (ctLayerFn 1 f7) j % qInt = (2 * f7 j) % qInt := fun j =>
    gsLayerFn_ctLayerFn_step 1 layerInv1 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f7 j
  have g2 : ∀ j : Fin 256, gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7)) j % qInt = (4 * f6 j) % qInt := fun j => by
    rw [gsLayerFn_mod 2 _ _ g1 j, gsLayerFn_scale, Int.mul_emod 2,
      gsLayerFn_ctLayerFn_step 2 layerInv2 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f6 j,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  have g3 : ∀ j : Fin 256, gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7))) j % qInt = (8 * f5 j) % qInt := fun j => by
    rw [gsLayerFn_mod 4 _ _ g2 j, gsLayerFn_scale, Int.mul_emod 4,
      gsLayerFn_ctLayerFn_step 4 layerInv4 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f5 j,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  have g4 : ∀ j : Fin 256, gsLayerFn 8 (gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7)))) j % qInt = (16 * f4 j) % qInt := fun j => by
    rw [gsLayerFn_mod 8 _ _ g3 j, gsLayerFn_scale, Int.mul_emod 8,
      gsLayerFn_ctLayerFn_step 8 layerInv8 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f4 j,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  have g5 : ∀ j : Fin 256, gsLayerFn 16 (gsLayerFn 8 (gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7))))) j % qInt = (32 * f3 j) % qInt := fun j => by
    rw [gsLayerFn_mod 16 _ _ g4 j, gsLayerFn_scale, Int.mul_emod 16,
      gsLayerFn_ctLayerFn_step 16 layerInv16 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f3 j,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  have g6 : ∀ j : Fin 256, gsLayerFn 32 (gsLayerFn 16 (gsLayerFn 8 (gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7)))))) j % qInt = (64 * f2 j) % qInt := fun j => by
    rw [gsLayerFn_mod 32 _ _ g5 j, gsLayerFn_scale, Int.mul_emod 32,
      gsLayerFn_ctLayerFn_step 32 layerInv32 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f2 j,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  have g7 : ∀ j : Fin 256, gsLayerFn 64 (gsLayerFn 32 (gsLayerFn 16 (gsLayerFn 8 (gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7))))))) j % qInt = (128 * f1 j) % qInt := fun j => by
    rw [gsLayerFn_mod 64 _ _ g6 j, gsLayerFn_scale, Int.mul_emod 64,
      gsLayerFn_ctLayerFn_step 64 layerInv64 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f1 j,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  have g8 : gsLayerFn 128 (gsLayerFn 64 (gsLayerFn 32 (gsLayerFn 16 (gsLayerFn 8 (gsLayerFn 4 (gsLayerFn 2 (gsLayerFn 1 (ctLayerFn 1 f7)))))))) i % qInt = (256 * f i) % qInt := by
    rw [gsLayerFn_mod 128 _ _ g7 i, gsLayerFn_scale, Int.mul_emod 128,
      gsLayerFn_ctLayerFn_step 128 layerInv128 (by intro x hx; omega) (by intro x hx h; omega) (by intro x hx h; omega) f i,
      ← Int.mul_emod, ← Int.mul_assoc]
    rfl
  simp only [intt256Fn, ntt256Fn, Int.emod_emod]
  rw [Int.mul_emod _ 8347681, g8, ← Int.mul_emod]
  have h256 : (256 * f i) * 8347681 = f i * (256 * 8347681) := by
    rw [Int.mul_comm 256 (f i), Int.mul_assoc]
  have hinv256 : (256 * 8347681 : Int) % qInt = 1 := by decide
  rw [h256, Int.mul_emod (f i), hinv256, Int.mul_one, Int.emod_emod]

#print axioms rootZeta_order_512
#print axioms inv256_mod_q
#print axioms montFactor_identity
#print axioms all_ntt_roots_distinct_mod_q
#print axioms pointwiseMul_comm
#print axioms ct_gs_butterfly_inversion
#print axioms ctButterfly_linear
#print axioms gsButterfly_linear
#print axioms ntt256Fn_eq_spec
#print axioms intt256Fn_ntt256Fn
#print axioms power2Round_reconstruct

#print axioms checkPow2_sound
#print axioms checkPow2_fin
#print axioms intPow_mod
#print axioms intPow_even
#print axioms intPow_odd
#print axioms sumFin_congr
#print axioms sumFin_scale
#print axioms sumFin_double
#print axioms ctLayerFn_mod
#print axioms gsLayerFn_mod
#print axioms gsLayerFn_scale
#print axioms gsLayerFn_ctLayerFn_step
#print axioms ctLayerFn_polyModStage_step
#print axioms polyModStage_zero
#print axioms intPow_add
#print axioms intPow_mul
#print axioms intPow_one
#print axioms intPow_neg_one_odd
#print axioms pow_ne_one_of_half_neg_one
#print axioms distinct_of_lt_pow2
#print axioms rootZeta_half_neg_one
#print axioms bitRev8_invol
#print axioms bitRev8_lt
#print axioms layerSq0
#print axioms layerSq1
#print axioms layerSq2
#print axioms layerSq3
#print axioms layerSq4
#print axioms layerSq5
#print axioms layerSq6
#print axioms layerSq7
#print axioms layerInv1
#print axioms layerInv2
#print axioms layerInv4
#print axioms layerInv8
#print axioms layerInv16
#print axioms layerInv32
#print axioms layerInv64
#print axioms layerInv128
#print axioms layerRoot_final_eq_spec

end Spec.MLDSA
