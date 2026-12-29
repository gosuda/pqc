import Spec.Scalar

namespace Spec.Keccak

-- =============================================================================
-- 1. FIPS 202 Section 3.2.5 Algorithm 5 LFSR round constant generator rc(t)
-- =============================================================================

structure LFSRState where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

private def bxor (a b : Bool) : Bool :=
  if b then !a else a

def lfsrInit : LFSRState :=
  { b0 := true, b1 := false, b2 := false, b3 := false,
    b4 := false, b5 := false, b6 := false, b7 := false }

def lfsrStep (s : LFSRState) : LFSRState :=
  let fb := s.b7
  { b0 := fb
    b1 := s.b0
    b2 := s.b1
    b3 := s.b2
    b4 := bxor s.b3 fb
    b5 := bxor s.b4 fb
    b6 := bxor s.b5 fb
    b7 := s.b6 }

def lfsrIter : Nat → LFSRState → LFSRState
  | 0, s => s
  | k + 1, s => lfsrIter k (lfsrStep s)

def keccakRCBit (t : Nat) : Bool :=
  (lfsrIter (t % 255) lfsrInit).b0

def keccakRCFromState (s : LFSRState) : BitVec 64 × LFSRState :=
  let s0 := s
  let s1 := lfsrStep s0
  let s2 := lfsrStep s1
  let s3 := lfsrStep s2
  let s4 := lfsrStep s3
  let s5 := lfsrStep s4
  let s6 := lfsrStep s5
  let s7 := lfsrStep s6
  let v : Nat :=
    (if s0.b0 then 1 else 0) +
    (if s1.b0 then 2 else 0) +
    (if s2.b0 then 8 else 0) +
    (if s3.b0 then 128 else 0) +
    (if s4.b0 then 32768 else 0) +
    (if s5.b0 then 2147483648 else 0) +
    (if s6.b0 then 9223372036854775808 else 0)
  (BitVec.ofNat 64 v, s7)

def keccakRC (ir : Nat) : BitVec 64 :=
  (keccakRCFromState (lfsrIter ((7 * ir) % 255) lfsrInit)).1

def keccakRCFromBits (ir : Nat) : BitVec 64 :=
  let v : Nat :=
    (if keccakRCBit (7 * ir) then 1 else 0) +
    (if keccakRCBit (7 * ir + 1) then 2 else 0) +
    (if keccakRCBit (7 * ir + 2) then 8 else 0) +
    (if keccakRCBit (7 * ir + 3) then 128 else 0) +
    (if keccakRCBit (7 * ir + 4) then 32768 else 0) +
    (if keccakRCBit (7 * ir + 5) then 2147483648 else 0) +
    (if keccakRCBit (7 * ir + 6) then 9223372036854775808 else 0)
  BitVec.ofNat 64 v

def rc (i : Fin 24) : BitVec 64 :=
  keccakRC i.val

set_option maxRecDepth 4096 in
theorem lfsr_period_255 :
    lfsrIter 255 lfsrInit = lfsrInit := by
  decide

#print axioms lfsr_period_255

theorem lfsrIter_add (m n : Nat) (s : LFSRState) :
    lfsrIter (m + n) s = lfsrIter n (lfsrIter m s) := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [lfsrIter]
    exact ih (lfsrStep s)

#print axioms lfsrIter_add

theorem keccakRC_eq_fromBits (i : Fin 24) :
    keccakRC i.val = keccakRCFromBits i.val := by
  have hlt0 : 7 * i.val < 255 := by have := i.isLt; omega
  have hlt1 : 7 * i.val + 1 < 255 := by have := i.isLt; omega
  have hlt2 : 7 * i.val + 2 < 255 := by have := i.isLt; omega
  have hlt3 : 7 * i.val + 3 < 255 := by have := i.isLt; omega
  have hlt4 : 7 * i.val + 4 < 255 := by have := i.isLt; omega
  have hlt5 : 7 * i.val + 5 < 255 := by have := i.isLt; omega
  have hlt6 : 7 * i.val + 6 < 255 := by have := i.isLt; omega
  simp only [keccakRC, keccakRCFromState, keccakRCFromBits, keccakRCBit,
    Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
    Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4, Nat.mod_eq_of_lt hlt5,
    Nat.mod_eq_of_lt hlt6, lfsrIter_add]
  rfl

#print axioms keccakRC_eq_fromBits

theorem keccakRC_0 :
    keccakRC 0 = BitVec.ofNat 64 0x0000000000000001 := by
  decide

#print axioms keccakRC_0

theorem keccakRC_12 :
    keccakRC 12 = BitVec.ofNat 64 0x000000008000808B := by
  decide

#print axioms keccakRC_12

set_option maxRecDepth 4096 in
theorem keccakRC_23 :
    keccakRC 23 = BitVec.ofNat 64 0x8000000080008008 := by
  decide

#print axioms keccakRC_23

theorem keccakRC_table_fips202 :
    (List.range 24).map keccakRC = [
      BitVec.ofNat 64 0x0000000000000001,
      BitVec.ofNat 64 0x0000000000008082,
      BitVec.ofNat 64 0x800000000000808A,
      BitVec.ofNat 64 0x8000000080008000,
      BitVec.ofNat 64 0x000000000000808B,
      BitVec.ofNat 64 0x0000000080000001,
      BitVec.ofNat 64 0x8000000080008081,
      BitVec.ofNat 64 0x8000000000008009,
      BitVec.ofNat 64 0x000000000000008A,
      BitVec.ofNat 64 0x0000000000000088,
      BitVec.ofNat 64 0x0000000080008009,
      BitVec.ofNat 64 0x000000008000000A,
      BitVec.ofNat 64 0x000000008000808B,
      BitVec.ofNat 64 0x800000000000008B,
      BitVec.ofNat 64 0x8000000000008089,
      BitVec.ofNat 64 0x8000000000008003,
      BitVec.ofNat 64 0x8000000000008002,
      BitVec.ofNat 64 0x8000000000000080,
      BitVec.ofNat 64 0x000000000000800A,
      BitVec.ofNat 64 0x800000008000000A,
      BitVec.ofNat 64 0x8000000080008081,
      BitVec.ofNat 64 0x8000000000008080,
      BitVec.ofNat 64 0x0000000080000001,
      BitVec.ofNat 64 0x8000000080008008
    ] := by
  decide

#print axioms keccakRC_table_fips202

-- =============================================================================
-- 2. Keccak-f[1600] 24-round (FIPS 202) and 12-round (RFC 9861 TurboSHAKE)
-- =============================================================================

def keccakRounds (start count : Nat) (st : Vector (BitVec 64) 25) : Vector (BitVec 64) 25 :=
  match count with
  | 0 => st
  | k + 1 => keccakRounds (start + 1) k (Spec.keccakF1600Round st (keccakRC start))

def keccakF1600_24 (st : Vector (BitVec 64) 25) : Vector (BitVec 64) 25 :=
  keccakRounds 0 24 st

def keccakF1600_12 (st : Vector (BitVec 64) 25) : Vector (BitVec 64) 25 :=
  keccakRounds 12 12 st

theorem keccakRounds_zero (start : Nat) (st : Vector (BitVec 64) 25) :
    keccakRounds start 0 st = st := rfl

#print axioms keccakRounds_zero

theorem keccakRounds_one (start : Nat) (st : Vector (BitVec 64) 25) :
    keccakRounds start 1 st = Spec.keccakF1600Round st (keccakRC start) := rfl

#print axioms keccakRounds_one

theorem keccakRounds_add (start m n : Nat) (st : Vector (BitVec 64) 25) :
    keccakRounds start (m + n) st = keccakRounds (start + m) n (keccakRounds start m st) := by
  induction m generalizing start st with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
    rfl
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [keccakRounds]
    rw [ih (start + 1) (Spec.keccakF1600Round st (keccakRC start))]
    have h : start + 1 + k = start + (k + 1) := by omega
    rw [h]

#print axioms keccakRounds_add

theorem keccakF1600_24_eq_12_after_12 (st : Vector (BitVec 64) 25) :
    keccakF1600_24 st = keccakF1600_12 (keccakRounds 0 12 st) := by
  unfold keccakF1600_24 keccakF1600_12
  exact keccakRounds_add 0 12 12 st

#print axioms keccakF1600_24_eq_12_after_12

end Spec.Keccak


namespace Spec.Keccak

-- =============================================================================
-- 3. FIPS 202 / RFC 9861 Sponge Parameters, Domain Separators, and pad10*1
-- =============================================================================

def keccakWidthBits : Nat := 1600
def keccakWidthBytes : Nat := 200
def keccakLaneBytes : Nat := 8
def keccakNumLanes : Nat := 25

def rateSHA3_256 : Nat := 136
def rateSHA3_512 : Nat := 72
def rateSHAKE128 : Nat := 168
def rateSHAKE256 : Nat := 136
def rateTurboSHAKE128 : Nat := 168
def rateTurboSHAKE256 : Nat := 136

def capacityBytes (rate : Nat) : Nat :=
  keccakWidthBytes - rate

def rateLanes (rate : Nat) : Nat :=
  rate / keccakLaneBytes

def dsSHA3 : UInt8 := 0x06
def dsSHAKE : UInt8 := 0x1F
def dsTurboSHAKEDefault : UInt8 := 0x1F

def isValidRateBytes (rate : Nat) : Prop :=
  0 < rate ∧ rate ≤ 168 ∧ rate % 8 = 0

def isValidRateBytesBool (rate : Nat) : Bool :=
  decide (0 < rate) && decide (rate ≤ 168) && decide (rate % 8 = 0)

def isValid4xRateBytes (rate : Nat) : Prop :=
  rate = rateSHAKE128 ∨ rate = rateSHAKE256

def isValid4xRateBytesBool (rate : Nat) : Bool :=
  decide (rate = rateSHAKE128) || decide (rate = rateSHAKE256)

def validTurboDS (d : UInt8) : Bool :=
  decide (1 ≤ d.toNat) && decide (d.toNat ≤ 127)

def resolveTurboDSSpec (d : UInt8) : Option UInt8 :=
  if d == 0 then some dsTurboSHAKEDefault
  else if validTurboDS d then some d
  else none

def spongeStateValid (rate pos : Nat) (squeezing : Bool) : Prop :=
  isValidRateBytes rate ∧ (if squeezing then pos ≤ rate else pos < rate)

-- Bit-level FIPS 202 Section 5.1 pad10*1(x, m): appends 1 || 0^j || 1 so that
-- (m + length) is a multiple of x.
def pad10star1ZeroCount (x m : Nat) : Nat :=
  (x - ((m + 2) % x)) % x

def pad10star1Bits (x m : Nat) : List Bool :=
  [true] ++ List.replicate (pad10star1ZeroCount x m) false ++ [true]

-- Byte-level domain-separated pad10*1 block finalization on a rate-byte block
-- whose absorbed prefix occupies [0, pos) with pos < rate.
def pad10star1ByteAt (buf : Nat → UInt8) (rate pos : Nat) (ds : UInt8) (i : Nat) : UInt8 :=
  if i < pos then
    buf i
  else if i < rate then
    (if i = pos then ds else 0) ^^^ (if i = rate - 1 then (0x80 : UInt8) else 0)
  else
    buf i

-- Sponge absorb and squeeze step specifications.
structure AbsorbPlan where
  take : Nat
  permute : Bool
  nextPos : Nat
  deriving DecidableEq, Repr

def absorbStepSpec (rate pos remLen : Nat) : Option AbsorbPlan :=
  if isValidRateBytesBool rate && decide (pos < rate) && decide (0 < remLen) then
    if pos == 0 && decide (rate ≤ remLen) then
      some { take := rate, permute := true, nextPos := 0 }
    else
      let avail := rate - pos
      if remLen < avail then
        some { take := remLen, permute := false, nextPos := pos + remLen }
      else
        some { take := avail, permute := true, nextPos := 0 }
  else
    none

structure SqueezePlan where
  needPermute : Bool
  startPos : Nat
  take : Nat
  nextPos : Nat
  deriving DecidableEq, Repr

def squeezeStepSpec (rate pos outLen : Nat) : Option SqueezePlan :=
  if isValidRateBytesBool rate && decide (pos ≤ rate) && decide (0 < outLen) then
    let need := decide (pos = rate)
    let start := if pos = rate then 0 else pos
    let avail := rate - start
    if outLen < avail then
      some { needPermute := need, startPos := start, take := outLen, nextPos := start + outLen }
    else
      some { needPermute := need, startPos := start, take := avail, nextPos := rate }
  else
    none

-- =============================================================================
-- 4. Lane-Array / Vector Bridge Helpers
-- =============================================================================

def lanesToVec (a : Array UInt64) : Vector (BitVec 64) 25 :=
  Vector.ofFn fun i => (a.getD i.val 0).toBitVec

def vecToLanes (v : Vector (BitVec 64) 25) : Array UInt64 :=
  Array.ofFn (n := 25) fun i => UInt64.mk v[i.val]

-- =============================================================================
-- 5. Independent Sponge, Padding, and Bridge Theorems
-- =============================================================================

theorem isValidRateBytesBool_iff (rate : Nat) :
    isValidRateBytesBool rate = true ↔ isValidRateBytes rate := by
  unfold isValidRateBytesBool isValidRateBytes
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

#print axioms isValidRateBytesBool_iff

theorem isValid4xRateBytesBool_iff (rate : Nat) :
    isValid4xRateBytesBool rate = true ↔ isValid4xRateBytes rate := by
  unfold isValid4xRateBytesBool isValid4xRateBytes
  simp only [Bool.or_eq_true, decide_eq_true_eq]

#print axioms isValid4xRateBytesBool_iff

theorem fips202_rate_capacity_invariants :
    isValidRateBytes rateSHA3_256 ∧ rateSHA3_256 + capacityBytes rateSHA3_256 = keccakWidthBytes ∧
      rateLanes rateSHA3_256 * keccakLaneBytes = rateSHA3_256 ∧
    isValidRateBytes rateSHA3_512 ∧ rateSHA3_512 + capacityBytes rateSHA3_512 = keccakWidthBytes ∧
      rateLanes rateSHA3_512 * keccakLaneBytes = rateSHA3_512 ∧
    isValidRateBytes rateSHAKE128 ∧ rateSHAKE128 + capacityBytes rateSHAKE128 = keccakWidthBytes ∧
      rateLanes rateSHAKE128 * keccakLaneBytes = rateSHAKE128 ∧
    isValidRateBytes rateSHAKE256 ∧ rateSHAKE256 + capacityBytes rateSHAKE256 = keccakWidthBytes ∧
      rateLanes rateSHAKE256 * keccakLaneBytes = rateSHAKE256 ∧
    isValidRateBytes rateTurboSHAKE128 ∧ rateTurboSHAKE128 + capacityBytes rateTurboSHAKE128 = keccakWidthBytes ∧
      rateLanes rateTurboSHAKE128 * keccakLaneBytes = rateTurboSHAKE128 ∧
    isValidRateBytes rateTurboSHAKE256 ∧ rateTurboSHAKE256 + capacityBytes rateTurboSHAKE256 = keccakWidthBytes ∧
      rateLanes rateTurboSHAKE256 * keccakLaneBytes = rateTurboSHAKE256 := by
  unfold isValidRateBytes capacityBytes rateLanes keccakWidthBytes keccakLaneBytes
  unfold rateSHA3_256 rateSHA3_512 rateSHAKE128 rateSHAKE256 rateTurboSHAKE128 rateTurboSHAKE256
  decide

#print axioms fips202_rate_capacity_invariants

private theorem getLast?_append_singleton {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    cases rest with
    | nil => rfl
    | cons _ _ => exact ih

private theorem vec_getElem_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) :
    (Vector.ofFn f)[i] = f ⟨i, hi⟩ := by
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn f i _

theorem pad10star1Bits_spec (x m : Nat) (hx : 0 < x) :
    let p := pad10star1Bits x m
    2 ≤ p.length ∧
    (m + p.length) % x = 0 ∧
    p.head? = some true ∧
    p.getLast? = some true := by
  dsimp only
  unfold pad10star1Bits pad10star1ZeroCount
  have hlen : ([true] ++ List.replicate ((x - (m + 2) % x) % x) false ++ [true]).length =
      (x - (m + 2) % x) % x + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hlen]
    have hlt : (m + 2) % x < x := Nat.mod_lt (m + 2) hx
    have hsum : m + ((x - (m + 2) % x) % x + 2) = (m + 2) + (x - (m + 2) % x) % x := by omega
    rw [hsum, Nat.add_mod, Nat.mod_mod]
    by_cases h0 : (m + 2) % x = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hlt2 : x - (m + 2) % x < x := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      have hxeq : (m + 2) % x + (x - (m + 2) % x) = x := by omega
      rw [hxeq, Nat.mod_self]
  · simp only [List.cons_append, List.nil_append, List.head?_cons]
  · exact getLast?_append_singleton ([true] ++ List.replicate ((x - (m + 2) % x) % x) false) true

#print axioms pad10star1Bits_spec

theorem pad10star1ByteAt_pos_eq_last (buf : Nat → UInt8) (rate : Nat) (ds : UInt8)
    (hr : 0 < rate) :
    pad10star1ByteAt buf rate (rate - 1) ds (rate - 1) = ds ^^^ (0x80 : UInt8) := by
  unfold pad10star1ByteAt
  have h1 : ¬ (rate - 1 < rate - 1) := by omega
  have h2 : rate - 1 < rate := by omega
  simp only [h1, h2, ↓reduceIte]

#print axioms pad10star1ByteAt_pos_eq_last

theorem pad10star1ByteAt_distinct (buf : Nat → UInt8) (rate pos : Nat) (ds : UInt8)
    (hpos : pos + 1 < rate) :
    (∀ i : Nat, i < pos → pad10star1ByteAt buf rate pos ds i = buf i) ∧
    pad10star1ByteAt buf rate pos ds pos = ds ∧
    (∀ i : Nat, pos < i → i < rate - 1 → pad10star1ByteAt buf rate pos ds i = 0) ∧
    pad10star1ByteAt buf rate pos ds (rate - 1) = (0x80 : UInt8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold pad10star1ByteAt
    simp only [hi, ↓reduceIte]
  · unfold pad10star1ByteAt
    have h1 : ¬ (pos < pos) := by omega
    have h2 : pos < rate := by omega
    have h3 : pos ≠ rate - 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    have hx : ds ^^^ (0 : UInt8) = ds := by
      apply UInt8.toBitVec_inj.mp
      rw [UInt8.toBitVec_xor]
      change ds.toBitVec ^^^ (0 : BitVec 8) = ds.toBitVec
      exact BitVec.xor_zero
    exact hx
  · intro i hi1 hi2
    unfold pad10star1ByteAt
    have h1 : ¬ (i < pos) := by omega
    have h2 : i < rate := by omega
    have h3 : i ≠ pos := by omega
    have h4 : i ≠ rate - 1 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    rfl
  · unfold pad10star1ByteAt
    have h1 : ¬ (rate - 1 < pos) := by omega
    have h2 : rate - 1 < rate := by omega
    have h3 : rate - 1 ≠ pos := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    rfl

#print axioms pad10star1ByteAt_distinct

theorem resolveTurboDSSpec_valid (d r : UInt8) (h : resolveTurboDSSpec d = some r) :
    validTurboDS r = true := by
  unfold resolveTurboDSSpec at h
  by_cases hd0 : d == 0
  · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    decide
  · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hv : validTurboDS d = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact hv
    · simp only [hv, ↓reduceIte] at h
      cases h

#print axioms resolveTurboDSSpec_valid

theorem absorbStepSpec_invariant (rate pos remLen : Nat) (plan : AbsorbPlan)
    (h : absorbStepSpec rate pos remLen = some plan) :
    isValidRateBytes rate ∧
    0 < plan.take ∧ plan.take ≤ remLen ∧ plan.nextPos < rate ∧
    (plan.permute = true ↔ pos + plan.take = rate) := by
  unfold absorbStepSpec at h
  by_cases hpre : (isValidRateBytesBool rate && decide (pos < rate) && decide (0 < remLen)) = true
  · simp only [hpre, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    have hrate : isValidRateBytes rate := (isValidRateBytesBool_iff rate).mp hpre.1.1
    have hpos : pos < rate := hpre.1.2
    have hrem : 0 < remLen := hpre.2
    by_cases hfull : (pos == 0 && decide (rate ≤ remLen)) = true
    · simp only [hfull, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfull
      rw [← h]
      dsimp only
      refine ⟨hrate, hrate.1, hfull.2, hrate.1, ?_⟩
      exact ⟨fun _ => by omega, fun _ => rfl⟩
    · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : remLen < rate - pos
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        dsimp only
        refine ⟨hrate, hrem, Nat.le_refl _, by omega, ?_⟩
        constructor
        · intro hf; cases hf
        · intro heq; omega
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        dsimp only
        refine ⟨hrate, by omega, by omega, hrate.1, ?_⟩
        exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hpre, ↓reduceIte] at h
    cases h

#print axioms absorbStepSpec_invariant

theorem squeezeStepSpec_invariant (rate pos outLen : Nat) (plan : SqueezePlan)
    (h : squeezeStepSpec rate pos outLen = some plan) :
    isValidRateBytes rate ∧
    0 < plan.take ∧ plan.take ≤ outLen ∧ plan.nextPos ≤ rate ∧
    plan.startPos + plan.take = plan.nextPos := by
  unfold squeezeStepSpec at h
  by_cases hpre : (isValidRateBytesBool rate && decide (pos ≤ rate) && decide (0 < outLen)) = true
  · simp only [hpre, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    have hrate : isValidRateBytes rate := (isValidRateBytesBool_iff rate).mp hpre.1.1
    have hpos : pos ≤ rate := hpre.1.2
    have hout : 0 < outLen := hpre.2
    have hrpos : 0 < rate := hrate.1
    by_cases hpr : pos = rate
    · simp only [hpr, ↓reduceIte, Nat.sub_zero] at h
      by_cases hlt : outLen < rate
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        dsimp only
        exact ⟨hrate, hout, Nat.le_refl _, by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        dsimp only
        exact ⟨hrate, hrpos, by omega, Nat.le_refl _, by omega⟩
    · simp only [hpr, ↓reduceIte] at h
      by_cases hlt : outLen < rate - pos
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        dsimp only
        exact ⟨hrate, hout, Nat.le_refl _, by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        dsimp only
        exact ⟨hrate, by omega, by omega, Nat.le_refl _, by omega⟩
  · simp only [hpre, ↓reduceIte] at h
    cases h

#print axioms squeezeStepSpec_invariant

private theorem vec_ext {α : Type} {n : Nat} {u v : Vector α n}
    (h : ∀ i : Nat, (hi : i < n) → u[i] = v[i]) : u = v := by
  cases u with
  | mk ua hua =>
    cases v with
    | mk va hva =>
      congr 1
      apply Array.ext
      · omega
      · intro i hi1 _
        exact h i (by omega)

private theorem array_getD_eq {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD
  rw [dif_pos h]
  rfl

theorem lanesToVec_vecToLanes (v : Vector (BitVec 64) 25) :
    lanesToVec (vecToLanes v) = v := by
  apply vec_ext
  intro i hi
  unfold lanesToVec
  rw [vec_getElem_ofFn]
  unfold vecToLanes
  have hs : i < (Array.ofFn (n := 25) fun j => UInt64.mk v[j.val]).size := by
    rw [Array.size_ofFn]; exact hi
  rw [array_getD_eq _ i 0 hs, Array.getElem_ofFn]

#print axioms lanesToVec_vecToLanes

theorem vecToLanes_lanesToVec (a : Array UInt64) (ha : a.size = 25) :
    vecToLanes (lanesToVec a) = a := by
  apply Array.ext
  · simp only [vecToLanes, Array.size_ofFn, ha]
  · intro i hi1 hi2
    unfold vecToLanes lanesToVec
    have hi25 : i < 25 := by omega
    rw [Array.getElem_ofFn]
    rw [vec_getElem_ofFn]
    simp only [Array.getD, ha, hi25, ↓reduceDIte]
    rfl

#print axioms vecToLanes_lanesToVec

end Spec.Keccak
