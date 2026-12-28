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
    (if s0.b0 then 2 ^ (2 ^ 0 - 1) else 0) +
    (if s1.b0 then 2 ^ (2 ^ 1 - 1) else 0) +
    (if s2.b0 then 2 ^ (2 ^ 2 - 1) else 0) +
    (if s3.b0 then 2 ^ (2 ^ 3 - 1) else 0) +
    (if s4.b0 then 2 ^ (2 ^ 4 - 1) else 0) +
    (if s5.b0 then 2 ^ (2 ^ 5 - 1) else 0) +
    (if s6.b0 then 2 ^ (2 ^ 6 - 1) else 0)
  (BitVec.ofNat 64 v, s7)

def keccakRC (ir : Nat) : BitVec 64 :=
  (keccakRCFromState (lfsrIter ((7 * ir) % 255) lfsrInit)).1

def keccakRCFromBits (ir : Nat) : BitVec 64 :=
  let v : Nat :=
    (if keccakRCBit (7 * ir) then 2 ^ (2 ^ 0 - 1) else 0) +
    (if keccakRCBit (7 * ir + 1) then 2 ^ (2 ^ 1 - 1) else 0) +
    (if keccakRCBit (7 * ir + 2) then 2 ^ (2 ^ 2 - 1) else 0) +
    (if keccakRCBit (7 * ir + 3) then 2 ^ (2 ^ 3 - 1) else 0) +
    (if keccakRCBit (7 * ir + 4) then 2 ^ (2 ^ 4 - 1) else 0) +
    (if keccakRCBit (7 * ir + 5) then 2 ^ (2 ^ 5 - 1) else 0) +
    (if keccakRCBit (7 * ir + 6) then 2 ^ (2 ^ 6 - 1) else 0)
  BitVec.ofNat 64 v

def rc (i : Fin 24) : BitVec 64 :=
  keccakRC i.val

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
  simp only [keccakRC, keccakRCFromState, keccakRCFromBits, keccakRCBit]
  rw [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1,
      Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4,
      Nat.mod_eq_of_lt hlt5, Nat.mod_eq_of_lt hlt6]
  rw [lfsrIter_add (7 * i.val) 1, lfsrIter_add (7 * i.val) 2,
      lfsrIter_add (7 * i.val) 3, lfsrIter_add (7 * i.val) 4,
      lfsrIter_add (7 * i.val) 5, lfsrIter_add (7 * i.val) 6]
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
