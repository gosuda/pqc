import Std.Tactic.BVDecide

namespace Spec.Phase2

-- =============================================================================
-- 0. Shared Layer 0 arithmetic constants (single source of truth for exports)
-- =============================================================================

def fq4591Q : Nat := 4591
def fq4591Mult : Nat := 239492840
def fq7177Q : Nat := 7177
def fq7177Mult : Nat := 153199335
def fq7879Q : Nat := 7879
def fq7879Mult : Nat := 139549642

def hqc17669N : Nat := 17669
def hqc17669Mult : Nat := 62228288
def hqc35851N : Nat := 35851
def hqc35851Mult : Nat := 30668924
def hqc57637N : Nat := 57637
def hqc57637Mult : Nat := 19076489

-- =============================================================================
-- 1. Streamlined NTRU Prime scalar kernels (F3Freeze, FqFreeze*, DivStepInner)
-- =============================================================================

def f3Freeze (a : BitVec 16) : BitVec 16 :=
  let a32 : BitVec 32 := a.signExtend 32
  let qhat : BitVec 32 := BitVec.sshiftRight (a32 * BitVec.ofNat 32 43691 + BitVec.ofNat 32 65536) 17
  (a32 - qhat * BitVec.ofNat 32 3).truncate 16

theorem f3Freeze_spec (a : BitVec 16) :
    let r := f3Freeze a
    let a32 := a.signExtend 32
    let qhat := BitVec.sshiftRight (a32 * BitVec.ofNat 32 43691 + BitVec.ofNat 32 65536) 17
    BitVec.sle (BitVec.ofInt 16 (-1)) r = true ∧ BitVec.sle r (BitVec.ofNat 16 1) = true ∧
      qhat * BitVec.ofNat 32 3 + r.signExtend 32 = a32 := by
  simp only [f3Freeze]
  bv_decide

#print axioms f3Freeze_spec

def fqFreezeAux (q mult : BitVec 64) (a : BitVec 32) : BitVec 16 :=
  let a64 : BitVec 64 := a.signExtend 64
  let qhat : BitVec 64 := BitVec.sshiftRight (a64 * mult + BitVec.ofNat 64 549755813888) 40
  (a64 - qhat * q).truncate 16

def fqFreeze4591 (a : BitVec 32) : BitVec 16 := fqFreezeAux (BitVec.ofNat 64 fq4591Q) (BitVec.ofNat 64 fq4591Mult) a
def fqFreeze7177 (a : BitVec 32) : BitVec 16 := fqFreezeAux (BitVec.ofNat 64 fq7177Q) (BitVec.ofNat 64 fq7177Mult) a
def fqFreeze7879 (a : BitVec 32) : BitVec 16 := fqFreezeAux (BitVec.ofNat 64 fq7879Q) (BitVec.ofNat 64 fq7879Mult) a

set_option maxHeartbeats 800000 in
theorem fqFreeze4591_spec (a : BitVec 32)
    (hlo : BitVec.sle (BitVec.ofInt 32 (-33554432)) a = true)
    (hhi : BitVec.sle a (BitVec.ofNat 32 33554432) = true) :
    let r := fqFreeze4591 a
    let a64 := a.signExtend 64
    let qhat := BitVec.sshiftRight (a64 * BitVec.ofNat 64 fq4591Mult + BitVec.ofNat 64 549755813888) 40
    BitVec.sle (BitVec.ofInt 16 (-2295)) r = true ∧ BitVec.sle r (BitVec.ofNat 16 2295) = true ∧
      qhat * BitVec.ofNat 64 fq4591Q + r.signExtend 64 = a64 := by
  simp only [fqFreeze4591, fqFreezeAux, fq4591Q, fq4591Mult]
  refine ⟨?_, ?_, ?_⟩
  · bv_decide (config := { timeout := 60 })
  · bv_decide (config := { timeout := 60 })
  · bv_decide (config := { timeout := 60 })

#print axioms fqFreeze4591_spec

set_option maxHeartbeats 800000 in
theorem fqFreeze7177_spec (a : BitVec 32)
    (hlo : BitVec.sle (BitVec.ofInt 32 (-33554432)) a = true)
    (hhi : BitVec.sle a (BitVec.ofNat 32 33554432) = true) :
    let r := fqFreeze7177 a
    let a64 := a.signExtend 64
    let qhat := BitVec.sshiftRight (a64 * BitVec.ofNat 64 fq7177Mult + BitVec.ofNat 64 549755813888) 40
    BitVec.sle (BitVec.ofInt 16 (-3588)) r = true ∧ BitVec.sle r (BitVec.ofNat 16 3588) = true ∧
      qhat * BitVec.ofNat 64 fq7177Q + r.signExtend 64 = a64 := by
  simp only [fqFreeze7177, fqFreezeAux, fq7177Q, fq7177Mult]
  refine ⟨?_, ?_, ?_⟩
  · bv_decide (config := { timeout := 60 })
  · bv_decide (config := { timeout := 60 })
  · bv_decide (config := { timeout := 60 })

#print axioms fqFreeze7177_spec

set_option maxHeartbeats 800000 in
theorem fqFreeze7879_spec (a : BitVec 32)
    (hlo : BitVec.sle (BitVec.ofInt 32 (-33554432)) a = true)
    (hhi : BitVec.sle a (BitVec.ofNat 32 33554432) = true) :
    let r := fqFreeze7879 a
    let a64 := a.signExtend 64
    let qhat := BitVec.sshiftRight (a64 * BitVec.ofNat 64 fq7879Mult + BitVec.ofNat 64 549755813888) 40
    BitVec.sle (BitVec.ofInt 16 (-3939)) r = true ∧ BitVec.sle r (BitVec.ofNat 16 3939) = true ∧
      qhat * BitVec.ofNat 64 fq7879Q + r.signExtend 64 = a64 := by
  simp only [fqFreeze7879, fqFreezeAux, fq7879Q, fq7879Mult]
  refine ⟨?_, ?_, ?_⟩
  · bv_decide (config := { timeout := 60 })
  · bv_decide (config := { timeout := 60 })
  · bv_decide (config := { timeout := 60 })

#print axioms fqFreeze7879_spec

def divStepInner (delta : BitVec 32) (g0 : BitVec 16) : BitVec 32 :=
  let negD := BitVec.ofNat 32 0 - delta
  let dPos := negD >>> 31
  let g32 := g0.signExtend 32
  let gNZ := (g32 ||| (BitVec.ofNat 32 0 - g32)) >>> 31
  let swap := dPos &&& gNZ
  let sign := BitVec.ofNat 32 1 - BitVec.ofNat 32 2 * swap
  let dNew := BitVec.ofNat 32 1 + delta * sign
  let dLo := (dNew.truncate 16).zeroExtend 32
  (swap <<< 31) ||| dLo

def divStepInnerRef (delta : BitVec 32) (g0 : BitVec 16) : BitVec 32 :=
  let doSwap := BitVec.slt (BitVec.ofNat 32 0) delta && g0 != BitVec.ofNat 16 0
  let dNew := if doSwap then BitVec.ofNat 32 1 - delta else BitVec.ofNat 32 1 + delta
  let sBit : BitVec 32 := if doSwap then BitVec.ofNat 32 1 <<< 31 else BitVec.ofNat 32 0
  sBit ||| (dNew.truncate 16).zeroExtend 32

theorem divStepInner_spec (delta : BitVec 32) (g0 : BitVec 16)
    (hdlo : BitVec.sle (BitVec.ofInt 32 (-4096)) delta = true)
    (hdhi : BitVec.sle delta (BitVec.ofNat 32 4096) = true)
    (hglo : BitVec.sle (BitVec.ofInt 16 (-4096)) g0 = true)
    (hghi : BitVec.sle g0 (BitVec.ofNat 16 4096) = true) :
    divStepInner delta g0 = divStepInnerRef delta g0 := by
  simp only [divStepInner, divStepInnerRef]
  bv_decide

#print axioms divStepInner_spec

-- =============================================================================
-- 2. HQC v5.1 scalar kernels (GF(2^8) mod 0x11b mul, Barrett mod n, FHT, dup check)
-- =============================================================================

def hqcGFMul (a b : BitVec 8) : BitVec 8 :=
  let a16 := a.zeroExtend 16
  let b16 := b.zeroExtend 16
  let z16 : BitVec 16 := BitVec.ofNat 16 0
  let o16 : BitVec 16 := BitVec.ofNat 16 1
  let p1 := z16 ^^^ (a16 &&& (z16 - (b16 &&& o16)))
  let p2 := p1 ^^^ ((a16 <<< 1) &&& (z16 - ((b16 >>> 1) &&& o16)))
  let p3 := p2 ^^^ ((a16 <<< 2) &&& (z16 - ((b16 >>> 2) &&& o16)))
  let p4 := p3 ^^^ ((a16 <<< 3) &&& (z16 - ((b16 >>> 3) &&& o16)))
  let p5 := p4 ^^^ ((a16 <<< 4) &&& (z16 - ((b16 >>> 4) &&& o16)))
  let p6 := p5 ^^^ ((a16 <<< 5) &&& (z16 - ((b16 >>> 5) &&& o16)))
  let p7 := p6 ^^^ ((a16 <<< 6) &&& (z16 - ((b16 >>> 6) &&& o16)))
  let p8 := p7 ^^^ ((a16 <<< 7) &&& (z16 - ((b16 >>> 7) &&& o16)))
  let poly : BitVec 16 := BitVec.ofNat 16 0x011b
  let r14 := p8 ^^^ ((poly <<< 6) &&& (z16 - (p8 >>> 14)))
  let r13 := r14 ^^^ ((poly <<< 5) &&& (z16 - (r14 >>> 13)))
  let r12 := r13 ^^^ ((poly <<< 4) &&& (z16 - (r13 >>> 12)))
  let r11 := r12 ^^^ ((poly <<< 3) &&& (z16 - (r12 >>> 11)))
  let r10 := r11 ^^^ ((poly <<< 2) &&& (z16 - (r11 >>> 10)))
  let r9 := r10 ^^^ ((poly <<< 1) &&& (z16 - (r10 >>> 9)))
  let r8 := r9 ^^^ (poly &&& (z16 - (r9 >>> 8)))
  r8.truncate 8

-- Textbook GF(2)[x] / (x^8 + x^4 + x^3 + x + 1) reference via explicit carryless
-- schoolbook multiplication followed by degree-by-degree reduction modulo 0x11b.
def gf2PolyStep (acc a16 : BitVec 16) (b : BitVec 8) (i : Nat) : BitVec 16 :=
  if (b &&& (BitVec.ofNat 8 1 <<< i)) != BitVec.ofNat 8 0 then acc ^^^ (a16 <<< i) else acc

def gf2ReduceMod11bStep (p : BitVec 16) (deg : Nat) : BitVec 16 :=
  if (p &&& (BitVec.ofNat 16 1 <<< deg)) != BitVec.ofNat 16 0 then
    p ^^^ (BitVec.ofNat 16 0x011b <<< (deg - 8))
  else
    p

def hqcGFMulRef (a b : BitVec 8) : BitVec 8 :=
  let a16 := a.zeroExtend 16
  let p1 := gf2PolyStep (BitVec.ofNat 16 0) a16 b 0
  let p2 := gf2PolyStep p1 a16 b 1
  let p3 := gf2PolyStep p2 a16 b 2
  let p4 := gf2PolyStep p3 a16 b 3
  let p5 := gf2PolyStep p4 a16 b 4
  let p6 := gf2PolyStep p5 a16 b 5
  let p7 := gf2PolyStep p6 a16 b 6
  let p8 := gf2PolyStep p7 a16 b 7
  let r14 := gf2ReduceMod11bStep p8 14
  let r13 := gf2ReduceMod11bStep r14 13
  let r12 := gf2ReduceMod11bStep r13 12
  let r11 := gf2ReduceMod11bStep r12 11
  let r10 := gf2ReduceMod11bStep r11 10
  let r9 := gf2ReduceMod11bStep r10 9
  let r8 := gf2ReduceMod11bStep r9 8
  r8.truncate 8

private def hqcPolyProd (a b : BitVec 8) : BitVec 16 :=
  let a16 := a.zeroExtend 16
  let b16 := b.zeroExtend 16
  let z16 : BitVec 16 := BitVec.ofNat 16 0
  let o16 : BitVec 16 := BitVec.ofNat 16 1
  let p1 := z16 ^^^ (a16 &&& (z16 - (b16 &&& o16)))
  let p2 := p1 ^^^ ((a16 <<< 1) &&& (z16 - ((b16 >>> 1) &&& o16)))
  let p3 := p2 ^^^ ((a16 <<< 2) &&& (z16 - ((b16 >>> 2) &&& o16)))
  let p4 := p3 ^^^ ((a16 <<< 3) &&& (z16 - ((b16 >>> 3) &&& o16)))
  let p5 := p4 ^^^ ((a16 <<< 4) &&& (z16 - ((b16 >>> 4) &&& o16)))
  let p6 := p5 ^^^ ((a16 <<< 5) &&& (z16 - ((b16 >>> 5) &&& o16)))
  let p7 := p6 ^^^ ((a16 <<< 6) &&& (z16 - ((b16 >>> 6) &&& o16)))
  p7 ^^^ ((a16 <<< 7) &&& (z16 - ((b16 >>> 7) &&& o16)))

private def hqcPolyProdRef (a b : BitVec 8) : BitVec 16 :=
  let a16 := a.zeroExtend 16
  let p1 := gf2PolyStep (BitVec.ofNat 16 0) a16 b 0
  let p2 := gf2PolyStep p1 a16 b 1
  let p3 := gf2PolyStep p2 a16 b 2
  let p4 := gf2PolyStep p3 a16 b 3
  let p5 := gf2PolyStep p4 a16 b 4
  let p6 := gf2PolyStep p5 a16 b 5
  let p7 := gf2PolyStep p6 a16 b 6
  gf2PolyStep p7 a16 b 7

private theorem hqcPolyProd_eq_ref (a b : BitVec 8) :
    hqcPolyProd a b = hqcPolyProdRef a b := by
  simp only [hqcPolyProd, hqcPolyProdRef, gf2PolyStep]
  bv_decide

private theorem hqcPolyProd_hi_zero (a b : BitVec 8) :
    hqcPolyProd a b >>> 15 = BitVec.ofNat 16 0 := by
  simp only [hqcPolyProd]
  bv_decide

private def redMaskStep (p : BitVec 16) (deg : Nat) : BitVec 16 :=
  p ^^^ ((BitVec.ofNat 16 0x011b <<< (deg - 8)) &&& (BitVec.ofNat 16 0 - (p >>> deg)))

private def redMaskStep8 (p : BitVec 16) : BitVec 16 :=
  p ^^^ (BitVec.ofNat 16 0x011b &&& (BitVec.ofNat 16 0 - (p >>> 8)))

private theorem redStep14 (p : BitVec 16) (h : p >>> 15 = BitVec.ofNat 16 0) :
    redMaskStep p 14 = gf2ReduceMod11bStep p 14 ∧ redMaskStep p 14 >>> 14 = BitVec.ofNat 16 0 := by
  simp only [redMaskStep, gf2ReduceMod11bStep]; bv_decide

private theorem redStep13 (p : BitVec 16) (h : p >>> 14 = BitVec.ofNat 16 0) :
    redMaskStep p 13 = gf2ReduceMod11bStep p 13 ∧ redMaskStep p 13 >>> 13 = BitVec.ofNat 16 0 := by
  simp only [redMaskStep, gf2ReduceMod11bStep]; bv_decide

private theorem redStep12 (p : BitVec 16) (h : p >>> 13 = BitVec.ofNat 16 0) :
    redMaskStep p 12 = gf2ReduceMod11bStep p 12 ∧ redMaskStep p 12 >>> 12 = BitVec.ofNat 16 0 := by
  simp only [redMaskStep, gf2ReduceMod11bStep]; bv_decide

private theorem redStep11 (p : BitVec 16) (h : p >>> 12 = BitVec.ofNat 16 0) :
    redMaskStep p 11 = gf2ReduceMod11bStep p 11 ∧ redMaskStep p 11 >>> 11 = BitVec.ofNat 16 0 := by
  simp only [redMaskStep, gf2ReduceMod11bStep]; bv_decide

private theorem redStep10 (p : BitVec 16) (h : p >>> 11 = BitVec.ofNat 16 0) :
    redMaskStep p 10 = gf2ReduceMod11bStep p 10 ∧ redMaskStep p 10 >>> 10 = BitVec.ofNat 16 0 := by
  simp only [redMaskStep, gf2ReduceMod11bStep]; bv_decide

private theorem redStep9 (p : BitVec 16) (h : p >>> 10 = BitVec.ofNat 16 0) :
    redMaskStep p 9 = gf2ReduceMod11bStep p 9 ∧ redMaskStep p 9 >>> 9 = BitVec.ofNat 16 0 := by
  simp only [redMaskStep, gf2ReduceMod11bStep]; bv_decide

private theorem redStep8 (p : BitVec 16) (h : p >>> 9 = BitVec.ofNat 16 0) :
    redMaskStep8 p = gf2ReduceMod11bStep p 8 := by
  simp only [redMaskStep8, gf2ReduceMod11bStep]; bv_decide

theorem hqcGFMul_eq_ref (a b : BitVec 8) :
    hqcGFMul a b = hqcGFMulRef a b := by
  change (redMaskStep8 (redMaskStep (redMaskStep (redMaskStep (redMaskStep (redMaskStep (redMaskStep (hqcPolyProd a b) 14) 13) 12) 11) 10) 9)).truncate 8 =
         (gf2ReduceMod11bStep (gf2ReduceMod11bStep (gf2ReduceMod11bStep (gf2ReduceMod11bStep (gf2ReduceMod11bStep (gf2ReduceMod11bStep (gf2ReduceMod11bStep (hqcPolyProdRef a b) 14) 13) 12) 11) 10) 9) 8).truncate 8
  have h14 := redStep14 (hqcPolyProd a b) (hqcPolyProd_hi_zero a b)
  have h13 := redStep13 _ h14.2
  have h12 := redStep12 _ h13.2
  have h11 := redStep11 _ h12.2
  have h10 := redStep10 _ h11.2
  have h9 := redStep9 _ h10.2
  have h8 := redStep8 _ h9.2
  rw [h8, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, hqcPolyProd_eq_ref]

#print axioms hqcGFMul_eq_ref

theorem hqcGFMul_comm (a b : BitVec 8) :
    hqcGFMul a b = hqcGFMul b a := by
  simp (config := { zeta := false }) only [hqcGFMul]
  bv_decide

#print axioms hqcGFMul_comm

theorem hqcGFMul_distrib_xor (a b c : BitVec 8) :
    hqcGFMul a (b ^^^ c) = hqcGFMul a b ^^^ hqcGFMul a c := by
  simp (config := { zeta := false }) only [hqcGFMul]
  bv_decide

#print axioms hqcGFMul_distrib_xor

theorem hqcGFMul_mod_poly :
    hqcGFMul (BitVec.ofNat 8 0x80) (BitVec.ofNat 8 0x02) = BitVec.ofNat 8 0x1b := by
  simp only [hqcGFMul]
  bv_decide

#print axioms hqcGFMul_mod_poly

theorem hqcGFMul_zero_right (a : BitVec 8) :
    hqcGFMul a (BitVec.ofNat 8 0) = BitVec.ofNat 8 0 := by
  simp only [hqcGFMul]
  bv_decide

#print axioms hqcGFMul_zero_right

theorem hqcGFMul_one_right (a : BitVec 8) :
    hqcGFMul a (BitVec.ofNat 8 1) = a := by
  simp only [hqcGFMul]
  bv_decide

#print axioms hqcGFMul_one_right

private theorem hqcGFMul_zero_left (b : BitVec 8) :
    hqcGFMul (BitVec.ofNat 8 0) b = BitVec.ofNat 8 0 := by
  rw [hqcGFMul_comm]
  exact hqcGFMul_zero_right b

private theorem hqcGFMul_distrib_xor_left (a b c : BitVec 8) :
    hqcGFMul (a ^^^ b) c = hqcGFMul a c ^^^ hqcGFMul b c := by
  rw [hqcGFMul_comm, hqcGFMul_distrib_xor, hqcGFMul_comm c a, hqcGFMul_comm c b]

private theorem bv8_xor_ind (P : BitVec 8 → Prop)
    (h0 : P (BitVec.ofNat 8 0))
    (hbasis : ∀ i : Fin 8, P (BitVec.ofNat 8 1 <<< i.val))
    (hxor : ∀ x y, P x → P y → P (x ^^^ y)) :
    ∀ x : BitVec 8, P x := by
  intro x
  have hbit : ∀ i : Fin 8, P (x &&& (BitVec.ofNat 8 1 <<< i.val)) := by
    intro i
    have hcase : (x &&& (BitVec.ofNat 8 1 <<< i.val)) = BitVec.ofNat 8 0 ∨
                 (x &&& (BitVec.ofNat 8 1 <<< i.val)) = (BitVec.ofNat 8 1 <<< i.val) := by
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => bv_decide
      | 1, _ => bv_decide
      | 2, _ => bv_decide
      | 3, _ => bv_decide
      | 4, _ => bv_decide
      | 5, _ => bv_decide
      | 6, _ => bv_decide
      | 7, _ => bv_decide
    rcases hcase with h | h <;> rw [h]
    · exact h0
    · exact hbasis i
  have hdecomp : x =
      ((((((x &&& (BitVec.ofNat 8 1 <<< 0)) ^^^ (x &&& (BitVec.ofNat 8 1 <<< 1))) ^^^
        (x &&& (BitVec.ofNat 8 1 <<< 2))) ^^^ (x &&& (BitVec.ofNat 8 1 <<< 3))) ^^^
        (x &&& (BitVec.ofNat 8 1 <<< 4))) ^^^ (x &&& (BitVec.ofNat 8 1 <<< 5))) ^^^
        (x &&& (BitVec.ofNat 8 1 <<< 6)) ^^^ (x &&& (BitVec.ofNat 8 1 <<< 7)) := by
    bv_decide
  rw [hdecomp]
  exact hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _
    (hbit ⟨0, by decide⟩) (hbit ⟨1, by decide⟩)) (hbit ⟨2, by decide⟩))
    (hbit ⟨3, by decide⟩)) (hbit ⟨4, by decide⟩)) (hbit ⟨5, by decide⟩))
    (hbit ⟨6, by decide⟩)) (hbit ⟨7, by decide⟩)

private theorem hqcGFMul_assoc_basis (i j k : Fin 8) :
    hqcGFMul (hqcGFMul (BitVec.ofNat 8 1 <<< i.val) (BitVec.ofNat 8 1 <<< j.val)) (BitVec.ofNat 8 1 <<< k.val) =
      hqcGFMul (BitVec.ofNat 8 1 <<< i.val) (hqcGFMul (BitVec.ofNat 8 1 <<< j.val) (BitVec.ofNat 8 1 <<< k.val)) := by
  revert i j k
  decide

theorem hqcGFMul_assoc (a b c : BitVec 8) :
    hqcGFMul (hqcGFMul a b) c = hqcGFMul a (hqcGFMul b c) := by
  have hc : ∀ (i j : Fin 8) (c : BitVec 8),
      hqcGFMul (hqcGFMul (BitVec.ofNat 8 1 <<< i.val) (BitVec.ofNat 8 1 <<< j.val)) c =
        hqcGFMul (BitVec.ofNat 8 1 <<< i.val) (hqcGFMul (BitVec.ofNat 8 1 <<< j.val) c) := by
    intro i j
    apply bv8_xor_ind
    · simp only [hqcGFMul_zero_right]
    · intro k; exact hqcGFMul_assoc_basis i j k
    · intro x y hx hy
      simp only [hqcGFMul_distrib_xor, hx, hy]
  have hb : ∀ (i : Fin 8) (b : BitVec 8),
      hqcGFMul (hqcGFMul (BitVec.ofNat 8 1 <<< i.val) b) c =
        hqcGFMul (BitVec.ofNat 8 1 <<< i.val) (hqcGFMul b c) := by
    intro i
    apply bv8_xor_ind
    · simp only [hqcGFMul_zero_right, hqcGFMul_zero_left]
    · intro j; exact hc i j c
    · intro x y hx hy
      simp only [hqcGFMul_distrib_xor, hqcGFMul_distrib_xor_left, hx, hy]
  revert a
  apply bv8_xor_ind
  · simp only [hqcGFMul_zero_left]
  · intro i; exact hb i b
  · intro x y hx hy
    simp only [hqcGFMul_distrib_xor_left, hx, hy]

#print axioms hqcGFMul_assoc

def hqcBarrettAux (n mult : BitVec 64) (x : BitVec 32) : BitVec 16 :=
  let x64 := x.zeroExtend 64
  let qh := (x64 * mult) >>> 40
  let r32 := (x64 - qh * n).truncate 32
  let n32 := n.truncate 32
  let diff := r32 - n32
  let borrow := diff >>> 31
  let mask := BitVec.ofNat 32 0 - borrow
  (diff + (n32 &&& mask)).truncate 16

def hqcBarrettReduce17669 (x : BitVec 32) : BitVec 16 := hqcBarrettAux (BitVec.ofNat 64 hqc17669N) (BitVec.ofNat 64 hqc17669Mult) x
def hqcBarrettReduce35851 (x : BitVec 32) : BitVec 16 := hqcBarrettAux (BitVec.ofNat 64 hqc35851N) (BitVec.ofNat 64 hqc35851Mult) x
def hqcBarrettReduce57637 (x : BitVec 32) : BitVec 16 := hqcBarrettAux (BitVec.ofNat 64 hqc57637N) (BitVec.ofNat 64 hqc57637Mult) x

theorem hqcBarrettReduce17669_spec (x : BitVec 32)
    (hx : BitVec.ult x (BitVec.ofNat 32 16777216) = true) :
    let r := hqcBarrettReduce17669 x
    let x64 := x.zeroExtend 64
    let qh := (x64 * BitVec.ofNat 64 hqc17669Mult) >>> 40
    let r0 := (x64 - qh * BitVec.ofNat 64 hqc17669N).truncate 32
    let q := if BitVec.ule (BitVec.ofNat 32 hqc17669N) r0 then qh + BitVec.ofNat 64 1 else qh
    BitVec.ult r (BitVec.ofNat 16 hqc17669N) = true ∧ q * BitVec.ofNat 64 hqc17669N + r.zeroExtend 64 = x64 := by
  simp only [hqcBarrettReduce17669, hqcBarrettAux, hqc17669N, hqc17669Mult]
  bv_decide

#print axioms hqcBarrettReduce17669_spec

theorem hqcBarrettReduce35851_spec (x : BitVec 32)
    (hx : BitVec.ult x (BitVec.ofNat 32 16777216) = true) :
    let r := hqcBarrettReduce35851 x
    let x64 := x.zeroExtend 64
    let qh := (x64 * BitVec.ofNat 64 hqc35851Mult) >>> 40
    let r0 := (x64 - qh * BitVec.ofNat 64 hqc35851N).truncate 32
    let q := if BitVec.ule (BitVec.ofNat 32 hqc35851N) r0 then qh + BitVec.ofNat 64 1 else qh
    BitVec.ult r (BitVec.ofNat 16 hqc35851N) = true ∧ q * BitVec.ofNat 64 hqc35851N + r.zeroExtend 64 = x64 := by
  simp only [hqcBarrettReduce35851, hqcBarrettAux, hqc35851N, hqc35851Mult]
  bv_decide

#print axioms hqcBarrettReduce35851_spec

theorem hqcBarrettReduce57637_spec (x : BitVec 32)
    (hx : BitVec.ult x (BitVec.ofNat 32 16777216) = true) :
    let r := hqcBarrettReduce57637 x
    let x64 := x.zeroExtend 64
    let qh := (x64 * BitVec.ofNat 64 hqc57637Mult) >>> 40
    let r0 := (x64 - qh * BitVec.ofNat 64 hqc57637N).truncate 32
    let q := if BitVec.ule (BitVec.ofNat 32 hqc57637N) r0 then qh + BitVec.ofNat 64 1 else qh
    BitVec.ult r (BitVec.ofNat 16 hqc57637N) = true ∧ q * BitVec.ofNat 64 hqc57637N + r.zeroExtend 64 = x64 := by
  simp only [hqcBarrettReduce57637, hqcBarrettAux, hqc57637N, hqc57637Mult]
  bv_decide

#print axioms hqcBarrettReduce57637_spec

def hqcRMHadamardStep (a b : BitVec 16) : BitVec 32 :=
  let s := (a + b).zeroExtend 32
  let d := (a - b).zeroExtend 32
  (s <<< 16) ||| d

theorem hqcRMHadamardStep_spec (a b : BitVec 16)
    (halo : BitVec.sle (BitVec.ofInt 16 (-16383)) a = true)
    (hahi : BitVec.sle a (BitVec.ofNat 16 16383) = true)
    (hblo : BitVec.sle (BitVec.ofInt 16 (-16383)) b = true)
    (hbhi : BitVec.sle b (BitVec.ofNat 16 16383) = true) :
    let packed := hqcRMHadamardStep a b
    let sum16 := (packed >>> 16).truncate 16
    let diff16 := packed.truncate 16
    sum16.signExtend 32 = a.signExtend 32 + b.signExtend 32 ∧
      diff16.signExtend 32 = a.signExtend 32 - b.signExtend 32 := by
  simp only [hqcRMHadamardStep]
  bv_decide

#print axioms hqcRMHadamardStep_spec

def hqcCTDupCheckStep (cand existing found : BitVec 32) : BitVec 32 :=
  let diff := cand ^^^ existing
  let nz := (diff ||| (BitVec.ofNat 32 0 - diff)) >>> 31
  let eq := BitVec.ofNat 32 1 ^^^ nz
  found ||| eq

theorem hqcCTDupCheckStep_spec (cand existing found : BitVec 32)
    (hc : BitVec.ult cand (BitVec.ofNat 32 65536) = true)
    (he : BitVec.ult existing (BitVec.ofNat 32 65536) = true)
    (hf : BitVec.ule found (BitVec.ofNat 32 1) = true) :
    hqcCTDupCheckStep cand existing found =
      (if found == BitVec.ofNat 32 1 || cand == existing then BitVec.ofNat 32 1 else BitVec.ofNat 32 0) := by
  simp only [hqcCTDupCheckStep]
  bv_decide

#print axioms hqcCTDupCheckStep_spec

-- =============================================================================
-- 3. FrodoKEM 4x8 MAC lane & X448 single-limb carry step (full uint64 lo)
-- =============================================================================

def frodoMAC4x8Lane (acc a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 16) : BitVec 16 :=
  (((acc + a0 * b0) + a1 * b1) + a2 * b2) + a3 * b3

theorem frodoMAC4x8Lane_spec (acc a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 16) :
    frodoMAC4x8Lane acc a0 b0 a1 b1 a2 b2 a3 b3 =
      acc + (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) := by
  simp only [frodoMAC4x8Lane]
  bv_decide

#print axioms frodoMAC4x8Lane_spec

def x448CarryStep (lo hi carryIn : BitVec 64) : BitVec 64 :=
  let sumLo := lo + carryIn
  let c64 := ((lo &&& carryIn) ||| ((lo ||| carryIn) &&& (BitVec.not sumLo))) >>> 63
  let sumHi := hi + c64
  (sumLo >>> 56) ||| (sumHi <<< 8)

-- Proven over ALL lo : BitVec 64 (full [0, 2^64 - 1] range matching X448FeMulPureGo).
theorem x448CarryStep_spec (lo hi carryIn : BitVec 64)
    (hhi : BitVec.ult hi (BitVec.ofNat 64 36028797018963968) = true)
    (hcin : BitVec.ult carryIn (BitVec.ofNat 64 4611686018427387904) = true) :
    let sumLo := lo + carryIn
    let lo56 := sumLo &&& BitVec.ofNat 64 0x00ffffffffffffff
    let carryOut := x448CarryStep lo hi carryIn
    lo56.zeroExtend 128 + (carryOut.zeroExtend 128 <<< 56) =
      lo.zeroExtend 128 + (hi.zeroExtend 128 <<< 64) + carryIn.zeroExtend 128 := by
  simp only [x448CarryStep]
  bv_decide

#print axioms x448CarryStep_spec

-- =============================================================================
-- 4. Algebraic proofs for sntrup poly reduction, 16-lane MAC, & X448 Goldilocks
-- =============================================================================

-- sntrup polynomial reduction modulo (x^p - x - 1): folding c[p+i] into c[i] and c[i+1]
-- shifts the evaluation at any x by an exact multiple of (x^p - x - 1).
theorem sntrupPolyReduce_mod_ideal (x xp_i c : Int) (p : Nat) :
    c * (x ^ p * xp_i) - c * ((x + 1) * xp_i) = (x ^ p - x - 1) * (c * xp_i) := by
  have h1 : c * (x ^ p * xp_i) = x ^ p * (c * xp_i) := by
    rw [Int.mul_left_comm]
  have h2 : c * ((x + 1) * xp_i) = (x + 1) * (c * xp_i) := by
    rw [Int.mul_left_comm]
  rw [h1, h2, ← Int.sub_mul]
  have h3 : x ^ p - (x + 1) = x ^ p - x - 1 := by omega
  rw [h3]

#print axioms sntrupPolyReduce_mod_ideal

def sntrupPolyMulAccLane (dst : BitVec 32) (a b : BitVec 16) : BitVec 32 :=
  dst + a.signExtend 32 * b.signExtend 32

-- Proves every lane of SNTRUPPolyMulAcc16 is free of int32 signed overflow and matches
-- exact integer schoolbook multiply-accumulate dst + a * b.
theorem sntrupPolyMulAcc16_lane_spec (dst : BitVec 32) (a b : BitVec 16)
    (hdlo : BitVec.sle (BitVec.ofInt 32 (-1000000000)) dst = true)
    (hdhi : BitVec.sle dst (BitVec.ofNat 32 1000000000) = true)
    (halo : BitVec.sle (BitVec.ofInt 16 (-4095)) a = true)
    (hahi : BitVec.sle a (BitVec.ofNat 16 4095) = true)
    (hblo : BitVec.sle (BitVec.ofInt 16 (-4095)) b = true)
    (hbhi : BitVec.sle b (BitVec.ofNat 16 4095) = true) :
    let r := sntrupPolyMulAccLane dst a b
    r.signExtend 64 = dst.signExtend 64 + a.signExtend 64 * b.signExtend 64 ∧
      BitVec.sle (BitVec.ofInt 32 (-1020000000)) r = true ∧
      BitVec.sle r (BitVec.ofNat 32 1020000000) = true := by
  simp only [sntrupPolyMulAccLane]
  bv_decide

#print axioms sntrupPolyMulAcc16_lane_spec

def sntrupPolyMulAcc16 (dst : Fin 16 → BitVec 32) (a : Fin 16 → BitVec 16) (b : BitVec 16) :
    Fin 16 → BitVec 32 :=
  fun i => sntrupPolyMulAccLane (dst i) (a i) b

theorem sntrupPolyMulAcc16_spec (dst : Fin 16 → BitVec 32) (a : Fin 16 → BitVec 16) (b : BitVec 16)
    (hd : ∀ i, BitVec.sle (BitVec.ofInt 32 (-1000000000)) (dst i) = true ∧
               BitVec.sle (dst i) (BitVec.ofNat 32 1000000000) = true)
    (ha : ∀ i, BitVec.sle (BitVec.ofInt 16 (-4095)) (a i) = true ∧
               BitVec.sle (a i) (BitVec.ofNat 16 4095) = true)
    (hb : BitVec.sle (BitVec.ofInt 16 (-4095)) b = true ∧
          BitVec.sle b (BitVec.ofNat 16 4095) = true)
    (i : Fin 16) :
    let r := sntrupPolyMulAcc16 dst a b i
    r.signExtend 64 = (dst i).signExtend 64 + (a i).signExtend 64 * b.signExtend 64 ∧
      BitVec.sle (BitVec.ofInt 32 (-1020000000)) r = true ∧
      BitVec.sle r (BitVec.ofNat 32 1020000000) = true :=
  sntrupPolyMulAcc16_lane_spec (dst i) (a i) b (hd i).1 (hd i).2 (ha i).1 (ha i).2 hb.1 hb.2

#print axioms sntrupPolyMulAcc16_spec

-- Goldilocks prime p = 2^448 - 2^224 - 1 with phi = 2^224.
def goldilocksPhi : Int := (2 : Int) ^ 224
def goldilocksP : Int := goldilocksPhi * goldilocksPhi - goldilocksPhi - 1

theorem x448Goldilocks_phi2_mod_p :
    goldilocksPhi * goldilocksPhi = goldilocksP + (goldilocksPhi + 1) := by
  simp only [goldilocksP]
  omega

#print axioms x448Goldilocks_phi2_mod_p

theorem x448Goldilocks_phi3_mod_p :
    goldilocksPhi * (goldilocksPhi * goldilocksPhi) =
      goldilocksP * (goldilocksPhi + 1) + (2 * goldilocksPhi + 1) := by
  have h2 := x448Goldilocks_phi2_mod_p
  rw [h2]
  have hmul : goldilocksPhi * (goldilocksP + (goldilocksPhi + 1)) =
      goldilocksPhi * goldilocksP + goldilocksPhi * goldilocksPhi + goldilocksPhi := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.add_assoc]
  rw [hmul, h2]
  have hrhs : goldilocksP * (goldilocksPhi + 1) = goldilocksPhi * goldilocksP + goldilocksP := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm goldilocksP goldilocksPhi]
  rw [hrhs]
  omega

#print axioms x448Goldilocks_phi3_mod_p

def base56 : Int := (2 : Int) ^ 56

def eval15 (c : Fin 15 → Int) : Int :=
  c 0
  + c 1 * base56
  + c 2 * base56 ^ 2
  + c 3 * base56 ^ 3
  + goldilocksPhi * (c 4 + c 5 * base56 + c 6 * base56 ^ 2 + c 7 * base56 ^ 3)
  + (goldilocksPhi * goldilocksPhi) * (c 8 + c 9 * base56 + c 10 * base56 ^ 2 + c 11 * base56 ^ 3)
  + (goldilocksPhi * (goldilocksPhi * goldilocksPhi)) * (c 12 + c 13 * base56 + c 14 * base56 ^ 2)

def evalFolded8 (c : Fin 15 → Int) : Int :=
  (c 0 + c 8 + c 12)
  + (c 1 + c 9 + c 13) * base56
  + (c 2 + c 10 + c 14) * base56 ^ 2
  + (c 3 + c 11) * base56 ^ 3
  + goldilocksPhi * (
      (c 4 + c 8 + 2 * c 12)
      + (c 5 + c 9 + 2 * c 13) * base56
      + (c 6 + c 10 + 2 * c 14) * base56 ^ 2
      + (c 7 + c 11) * base56 ^ 3)

theorem x448FeFold_mod_p (c : Fin 15 → Int) :
    eval15 c % goldilocksP = evalFolded8 c % goldilocksP := by
  let H2 := c 8 + c 9 * base56 + c 10 * base56 ^ 2 + c 11 * base56 ^ 3
  let H3 := c 12 + c 13 * base56 + c 14 * base56 ^ 2
  have hDiff : eval15 c - evalFolded8 c = goldilocksP * (H2 + (goldilocksPhi + 1) * H3) := by
    simp only [eval15, evalFolded8, H2, H3]
    rw [x448Goldilocks_phi3_mod_p, x448Goldilocks_phi2_mod_p]
    have h2r : ∀ (x : Int), goldilocksPhi * (2 * x) = 2 * (goldilocksPhi * x) := by
      intro x
      rw [← Int.mul_assoc, Int.mul_comm goldilocksPhi 2, Int.mul_assoc]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc]
    simp only [h2r]
    omega
  have hEq : eval15 c = evalFolded8 c + goldilocksP * (H2 + (goldilocksPhi + 1) * H3) := by
    omega
  rw [hEq, Int.add_mul_emod_self_left]

#print axioms x448FeFold_mod_p

theorem x448FeCarryWeak_mod_p (lo sum4 carry : Int) :
    (lo + goldilocksPhi * sum4 + (goldilocksPhi * goldilocksPhi) * carry) % goldilocksP =
      ((lo + carry) + goldilocksPhi * (sum4 + carry)) % goldilocksP := by
  have hEq : lo + goldilocksPhi * sum4 + (goldilocksPhi * goldilocksPhi) * carry =
      ((lo + carry) + goldilocksPhi * (sum4 + carry)) + goldilocksP * carry := by
    rw [x448Goldilocks_phi2_mod_p]
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_add]
    omega
  rw [hEq, Int.add_mul_emod_self_left]

#print axioms x448FeCarryWeak_mod_p

end Spec.Phase2
