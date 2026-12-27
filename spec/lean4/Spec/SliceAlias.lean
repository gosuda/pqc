namespace Spec.SliceAlias

/-- Interval overlap predicate matching `internal/slicealias.AnyOverlap` over non-wrapping
    32-bit or 64-bit address spaces (`base + len <= 2^W`). -/
def anyOverlap (bx lx by_ ly : Nat) : Bool :=
  decide (0 < lx ∧ 0 < ly ∧ bx ≤ by_ + (ly - 1) ∧ by_ ≤ bx + (lx - 1))

/-- Non-corresponding overlap predicate matching `internal/slicealias.InexactOverlap`. -/
def inexactOverlap (bx lx by_ ly : Nat) : Bool :=
  if lx = 0 ∨ ly = 0 ∨ bx = by_ then false else anyOverlap bx lx by_ ly

theorem anyOverlap_iff_exists_common_addr (bx lx by_ ly : Nat) :
    anyOverlap bx lx by_ ly = true ↔
      ∃ p : Nat, bx ≤ p ∧ p < bx + lx ∧ by_ ≤ p ∧ p < by_ + ly := by
  unfold anyOverlap
  simp only [decide_eq_true_eq]
  constructor
  · intro ⟨hlx, hly, h1, h2⟩
    refine ⟨max bx by_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro ⟨p, h1, h2, h3, h4⟩
    omega

#print axioms anyOverlap_iff_exists_common_addr

theorem anyOverlap_symm (bx lx by_ ly : Nat) :
    anyOverlap bx lx by_ ly = anyOverlap by_ ly bx lx := by
  unfold anyOverlap
  by_cases h : 0 < lx ∧ 0 < ly ∧ bx ≤ by_ + (ly - 1) ∧ by_ ≤ bx + (lx - 1)
  · have h' : 0 < ly ∧ 0 < lx ∧ by_ ≤ bx + (lx - 1) ∧ bx ≤ by_ + (ly - 1) := by omega
    simp [h, h']
  · have h' : ¬(0 < ly ∧ 0 < lx ∧ by_ ≤ bx + (lx - 1) ∧ bx ≤ by_ + (ly - 1)) := by omega
    simp [h, h']

#print axioms anyOverlap_symm

theorem anyOverlap_empty_left (bx by_ ly : Nat) :
    anyOverlap bx 0 by_ ly = false := by
  unfold anyOverlap
  simp

#print axioms anyOverlap_empty_left

theorem anyOverlap_empty_right (bx lx by_ : Nat) :
    anyOverlap bx lx by_ 0 = false := by
  unfold anyOverlap
  simp

#print axioms anyOverlap_empty_right

theorem inexactOverlap_iff (bx lx by_ ly : Nat) :
    inexactOverlap bx lx by_ ly = true ↔
      (bx ≠ by_ ∧ ∃ p : Nat, bx ≤ p ∧ p < bx + lx ∧ by_ ≤ p ∧ p < by_ + ly) := by
  unfold inexactOverlap
  by_cases h0 : lx = 0 ∨ ly = 0 ∨ bx = by_
  · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨hne, p, h1, h2, h3, h4⟩
    omega
  · simp only [h0, ↓reduceIte]
    rw [anyOverlap_iff_exists_common_addr]
    constructor
    · intro hex
      exact ⟨by omega, hex⟩
    · intro ⟨_, hex⟩
      exact hex

#print axioms inexactOverlap_iff

/-- `ProspectiveAppend(dst, extra)` overflow and slice-bounds safety theorem valid for
    both 32-bit (`maxInt = 2^31 - 1`) and 64-bit (`maxInt = 2^63 - 1`) signed `int`. -/
theorem prospectiveAppend_no_overflow (origLen capLen extra maxInt : Int)
    (hLen : 0 ≤ origLen)
    (hCap : origLen ≤ capLen)
    (hMax : capLen ≤ maxInt)
    (hExtra : 0 < extra)
    (hRoom : extra ≤ capLen - origLen) :
    origLen < origLen + extra ∧ origLen + extra ≤ capLen ∧ origLen + extra ≤ maxInt ∧
      (origLen + extra) - origLen = extra := by
  omega

#print axioms prospectiveAppend_no_overflow

end Spec.SliceAlias
