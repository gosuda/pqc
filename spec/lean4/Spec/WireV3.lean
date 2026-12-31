import Std.Tactic.BVDecide

namespace Spec.WireV3

-- =============================================================================
-- 1. Wire v3 2-byte StartHeader packing (Version || Mode, SuiteID)
-- =============================================================================

def wireVersionV3 : Nat := 3

def validNibble (x : Nat) : Prop :=
  x < 16

-- Byte-level framing bound; assignment is a separate table lookup.
def validSuiteByte (s : Nat) : Prop :=
  1 ≤ s ∧ s ≤ 0xEF

structure SuiteHeaderRules where
  modes : List Nat
  keyKinds : List Nat
  deriving DecidableEq

def suiteHeaderRules (id : Nat) : Option SuiteHeaderRules :=
  match id with
  | 0x11 | 0x12 | 0x13 => some ⟨[0, 1], [1]⟩
  | 0x1A => some ⟨[0], [1]⟩
  | 0x21 | 0x22 | 0x23 | 0x24 | 0x25 | 0x26 => some ⟨[0, 1], [8, 9]⟩
  | 0x31 | 0x32 | 0x33 | 0x34 | 0x35 => some ⟨[0, 1, 2, 3], [2, 3]⟩
  | 0x41 | 0x42 | 0x43 | 0x44 | 0x45 | 0x46 => some ⟨[0, 1, 2], [4, 5, 6, 7]⟩
  | _ => none

def acceptsStartHeader (b0 b1 : Nat) : Bool :=
  b0 / 16 == wireVersionV3 &&
    ((suiteHeaderRules b1).any fun rules => rules.modes.contains (b0 % 16))

def acceptsKeyHeader (b0 b1 : Nat) : Bool :=
  b0 / 16 == wireVersionV3 &&
    ((suiteHeaderRules b1).any fun rules => rules.keyKinds.contains (b0 % 16))

theorem rejects_v2_headers (b0 b1 : Nat) (hv : b0 / 16 = 2) :
    acceptsStartHeader b0 b1 = false ∧ acceptsKeyHeader b0 b1 = false := by
  simp [acceptsStartHeader, acceptsKeyHeader, hv, wireVersionV3]

#print axioms Spec.WireV3.rejects_v2_headers

theorem rejects_unassigned_suite (b0 b1 : Nat) (hs : suiteHeaderRules b1 = none) :
    acceptsStartHeader b0 b1 = false ∧ acceptsKeyHeader b0 b1 = false := by
  simp [acceptsStartHeader, acceptsKeyHeader, hs]

#print axioms Spec.WireV3.rejects_unassigned_suite

theorem v3_headers_reachable :
    acceptsStartHeader 0x32 0x34 = true ∧ acceptsKeyHeader 0x35 0x45 = true := by
  decide

#print axioms Spec.WireV3.v3_headers_reachable

def encodeStartHeader (ver mode suiteID : Nat) : Nat × Nat :=
  (ver * 16 + mode, suiteID)

def decodeStartHeader (b0 b1 : Nat) : Nat × Nat × Nat :=
  (b0 / 16, b0 % 16, b1)

theorem encodeStartHeader_bytes_lt_256 (ver mode suiteID : Nat)
    (hv : validNibble ver) (hm : validNibble mode) (hs : validSuiteByte suiteID) :
    (encodeStartHeader ver mode suiteID).1 < 256 ∧
      (encodeStartHeader ver mode suiteID).2 < 256 := by
  simp only [encodeStartHeader]
  simp only [validNibble, validSuiteByte] at hv hm hs
  exact ⟨by omega, by omega⟩

#print axioms encodeStartHeader_bytes_lt_256

theorem decodeStartHeader_encodeStartHeader (ver mode suiteID : Nat)
    (hv : validNibble ver) (hm : validNibble mode) (hs : validSuiteByte suiteID) :
    decodeStartHeader (encodeStartHeader ver mode suiteID).1
      (encodeStartHeader ver mode suiteID).2 = (ver, mode, suiteID) := by
  simp only [encodeStartHeader, decodeStartHeader]
  simp only [validNibble, validSuiteByte] at hv hm hs
  have hdiv : (ver * 16 + mode) / 16 = ver := by omega
  have hmod : (ver * 16 + mode) % 16 = mode := by omega
  rw [hdiv, hmod]

#print axioms decodeStartHeader_encodeStartHeader

theorem encodeStartHeader_injective (v1 m1 s1 v2 m2 s2 : Nat)
    (hv1 : validNibble v1) (hm1 : validNibble m1) (hs1 : validSuiteByte s1)
    (hv2 : validNibble v2) (hm2 : validNibble m2) (hs2 : validSuiteByte s2)
    (heq : encodeStartHeader v1 m1 s1 = encodeStartHeader v2 m2 s2) :
    v1 = v2 ∧ m1 = m2 ∧ s1 = s2 := by
  have h1 : (encodeStartHeader v1 m1 s1).1 = (encodeStartHeader v2 m2 s2).1 :=
    congrArg Prod.fst heq
  have h2 : (encodeStartHeader v1 m1 s1).2 = (encodeStartHeader v2 m2 s2).2 :=
    congrArg Prod.snd heq
  simp only [encodeStartHeader] at h1 h2
  simp only [validNibble, validSuiteByte] at hv1 hm1 hs1 hv2 hm2 hs2
  exact ⟨by omega, by omega, by omega⟩

#print axioms encodeStartHeader_injective

theorem validSuiteByte_rejects_zero : ¬ validSuiteByte 0 := by
  unfold validSuiteByte
  omega

#print axioms validSuiteByte_rejects_zero

theorem validSuiteByte_rejects_reserved (s : Nat) (hge : 0xF0 ≤ s) :
    ¬ validSuiteByte s := by
  unfold validSuiteByte
  omega

#print axioms validSuiteByte_rejects_reserved

def packNibbleByteBV (hi lo : BitVec 8) : BitVec 8 :=
  (hi <<< 4) ||| lo

theorem packNibbleByteBV_roundtrip (hi lo : BitVec 8)
    (hhi : BitVec.ule hi (BitVec.ofNat 8 15) = true)
    (hlo : BitVec.ule lo (BitVec.ofNat 8 15) = true) :
    (packNibbleByteBV hi lo >>> 4) = hi ∧
      (packNibbleByteBV hi lo &&& BitVec.ofNat 8 0x0F) = lo := by
  simp only [packNibbleByteBV]
  bv_decide

#print axioms packNibbleByteBV_roundtrip

theorem packNibbleByteBV_injective (hi1 lo1 hi2 lo2 : BitVec 8)
    (hhi1 : BitVec.ule hi1 (BitVec.ofNat 8 15) = true)
    (hlo1 : BitVec.ule lo1 (BitVec.ofNat 8 15) = true)
    (hhi2 : BitVec.ule hi2 (BitVec.ofNat 8 15) = true)
    (hlo2 : BitVec.ule lo2 (BitVec.ofNat 8 15) = true)
    (heq : packNibbleByteBV hi1 lo1 = packNibbleByteBV hi2 lo2) :
    hi1 = hi2 ∧ lo1 = lo2 := by
  simp only [packNibbleByteBV] at heq
  bv_decide

#print axioms packNibbleByteBV_injective

theorem packNibbleByteBV_eq_arith (hi lo : BitVec 8)
    (hhi : BitVec.ule hi (BitVec.ofNat 8 15) = true)
    (hlo : BitVec.ule lo (BitVec.ofNat 8 15) = true) :
    packNibbleByteBV hi lo = hi * BitVec.ofNat 8 16 + lo := by
  simp only [packNibbleByteBV]
  bv_decide

#print axioms packNibbleByteBV_eq_arith

-- =============================================================================
-- 2. Wire v3 2-byte KeyHeader packing (Version || KeyKind, SuiteID)
-- =============================================================================

def validKeyKind (k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ 9

def encodeKeyHeader (ver keyKind suiteID : Nat) : Nat × Nat :=
  (ver * 16 + keyKind, suiteID)

def decodeKeyHeader (b0 b1 : Nat) : Nat × Nat × Nat :=
  (b0 / 16, b0 % 16, b1)

theorem encodeKeyHeader_bytes_lt_256 (ver keyKind suiteID : Nat)
    (hv : validNibble ver) (hk : validKeyKind keyKind) (hs : validSuiteByte suiteID) :
    (encodeKeyHeader ver keyKind suiteID).1 < 256 ∧
      (encodeKeyHeader ver keyKind suiteID).2 < 256 := by
  simp only [encodeKeyHeader]
  simp only [validNibble, validKeyKind, validSuiteByte] at hv hk hs
  exact ⟨by omega, by omega⟩

#print axioms encodeKeyHeader_bytes_lt_256

theorem decodeKeyHeader_encodeKeyHeader (ver keyKind suiteID : Nat)
    (hv : validNibble ver) (hk : validKeyKind keyKind) (hs : validSuiteByte suiteID) :
    decodeKeyHeader (encodeKeyHeader ver keyKind suiteID).1
      (encodeKeyHeader ver keyKind suiteID).2 = (ver, keyKind, suiteID) := by
  simp only [encodeKeyHeader, decodeKeyHeader]
  simp only [validNibble, validKeyKind, validSuiteByte] at hv hk hs
  have hdiv : (ver * 16 + keyKind) / 16 = ver := by omega
  have hmod : (ver * 16 + keyKind) % 16 = keyKind := by omega
  rw [hdiv, hmod]

#print axioms decodeKeyHeader_encodeKeyHeader

theorem encodeKeyHeader_injective (v1 k1 s1 v2 k2 s2 : Nat)
    (hv1 : validNibble v1) (hk1 : validKeyKind k1) (hs1 : validSuiteByte s1)
    (hv2 : validNibble v2) (hk2 : validKeyKind k2) (hs2 : validSuiteByte s2)
    (heq : encodeKeyHeader v1 k1 s1 = encodeKeyHeader v2 k2 s2) :
    v1 = v2 ∧ k1 = k2 ∧ s1 = s2 := by
  have h1 : (encodeKeyHeader v1 k1 s1).1 = (encodeKeyHeader v2 k2 s2).1 :=
    congrArg Prod.fst heq
  have h2 : (encodeKeyHeader v1 k1 s1).2 = (encodeKeyHeader v2 k2 s2).2 :=
    congrArg Prod.snd heq
  simp only [encodeKeyHeader] at h1 h2
  simp only [validNibble, validKeyKind, validSuiteByte] at hv1 hk1 hs1 hv2 hk2 hs2
  exact ⟨by omega, by omega, by omega⟩

#print axioms encodeKeyHeader_injective

theorem validKeyKind_rejects_zero : ¬ validKeyKind 0 := by
  unfold validKeyKind
  omega

#print axioms validKeyKind_rejects_zero

theorem validKeyKind_rejects_gt_nine (k : Nat) (hge : 10 ≤ k) :
    ¬ validKeyKind k := by
  unfold validKeyKind
  omega

#print axioms validKeyKind_rejects_gt_nine

-- =============================================================================
-- 3. Prefix-free list helpers and LP8 domain label framing
-- =============================================================================

private theorem list_append_assoc {α : Type} :
    ∀ (s t u : List α), (s ++ t) ++ u = s ++ (t ++ u)
  | [], _, _ => rfl
  | x :: xs, t, u => by
    show x :: ((xs ++ t) ++ u) = x :: (xs ++ (t ++ u))
    rw [list_append_assoc xs t u]

private theorem list_append_eq_of_length_eq {α : Type} :
    ∀ (a b r1 r2 : List α), a.length = b.length → a ++ r1 = b ++ r2 → a = b ∧ r1 = r2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _ => by cases hlen
  | x :: xs, y :: ys, r1, r2, hlen, h => by
    have hcons : x :: (xs ++ r1) = y :: (ys ++ r2) := h
    injection hcons with hxy htail
    have hlen' : xs.length = ys.length := by
      have hl : xs.length + 1 = ys.length + 1 := hlen
      omega
    have ih := list_append_eq_of_length_eq xs ys r1 r2 hlen' htail
    exact ⟨by rw [hxy, ih.1], ih.2⟩

def lp8 (bs : List Nat) : List Nat :=
  (bs.length % 256) :: bs

theorem lp8_prefix_free (a b r1 r2 : List Nat)
    (ha : a.length < 256) (hb : b.length < 256)
    (heq : lp8 a ++ r1 = lp8 b ++ r2) :
    a = b ∧ r1 = r2 := by
  have hcons : (a.length % 256) :: (a ++ r1) = (b.length % 256) :: (b ++ r2) := heq
  injection hcons with hlenMod htail
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hlenMod
  exact list_append_eq_of_length_eq a b r1 r2 hlenMod htail

#print axioms lp8_prefix_free

theorem lp8_injective (a b : List Nat)
    (ha : a.length < 256) (hb : b.length < 256)
    (heq : lp8 a = lp8 b) :
    a = b :=
  (lp8_prefix_free a b [] [] ha hb (congrArg (fun l => l ++ []) heq)).1

#print axioms lp8_injective

theorem lp8_pair_injective (a1 a2 b1 b2 : List Nat)
    (ha1 : a1.length < 256) (ha2 : a2.length < 256)
    (hb1 : b1.length < 256) (hb2 : b2.length < 256)
    (heq : lp8 a1 ++ lp8 a2 = lp8 b1 ++ lp8 b2) :
    a1 = b1 ∧ a2 = b2 := by
  have h1 := lp8_prefix_free a1 b1 (lp8 a2) (lp8 b2) ha1 hb1 heq
  exact ⟨h1.1, lp8_injective a2 b2 ha2 hb2 h1.2⟩

#print axioms lp8_pair_injective

-- =============================================================================
-- 4. Big-endian uint64 (u64be) and LP64 transcript framing injectivity
-- =============================================================================

def encodeBEAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, n, acc => encodeBEAux k (n / 256) ((n % 256) :: acc)

def u64be (n : Nat) : List Nat :=
  encodeBEAux 8 n []

def decodeBEAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: bs => decodeBEAux (acc * 256 + b) bs

def decodeU64be (bs : List Nat) : Nat :=
  decodeBEAux 0 bs

def allBytesValid : List Nat → Prop
  | [] => True
  | b :: bs => b < 256 ∧ allBytesValid bs

private theorem encodeBEAux_length :
    ∀ (k n : Nat) (acc : List Nat), (encodeBEAux k n acc).length = k + acc.length
  | 0, _, acc => by
    show acc.length = 0 + acc.length
    omega
  | k + 1, n, acc => by
    show (encodeBEAux k (n / 256) ((n % 256) :: acc)).length = (k + 1) + acc.length
    rw [encodeBEAux_length k (n / 256) ((n % 256) :: acc)]
    have hl : ((n % 256) :: acc).length = acc.length + 1 := rfl
    rw [hl]
    omega

private theorem encodeBEAux_allBytesValid :
    ∀ (k n : Nat) (acc : List Nat),
      allBytesValid acc → allBytesValid (encodeBEAux k n acc)
  | 0, _, _, hacc => hacc
  | k + 1, n, acc, hacc =>
    encodeBEAux_allBytesValid k (n / 256) ((n % 256) :: acc)
      ⟨Nat.mod_lt n (by decide : 0 < 256), hacc⟩

private theorem encodeBEAux_append :
    ∀ (k n : Nat) (acc r : List Nat),
      encodeBEAux k n acc ++ r = encodeBEAux k n (acc ++ r)
  | 0, _, _, _ => rfl
  | k + 1, n, acc, r => by
    simp only [encodeBEAux]
    exact encodeBEAux_append k (n / 256) ((n % 256) :: acc) r

private theorem encodeBEAux_injective :
    ∀ (k a b : Nat) (acc1 acc2 : List Nat),
      a < 256 ^ k → b < 256 ^ k →
      encodeBEAux k a acc1 = encodeBEAux k b acc2 →
      a = b ∧ acc1 = acc2
  | 0, a, b, acc1, acc2, ha, hb, heq => by
    simp only [encodeBEAux] at heq
    have hpow : (256 : Nat) ^ 0 = 1 := rfl
    rw [hpow] at ha hb
    exact ⟨by omega, heq⟩
  | k + 1, a, b, acc1, acc2, ha, hb, heq => by
    simp only [encodeBEAux] at heq
    have hpow : (256 : Nat) ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    rw [hpow] at ha hb
    have ha' : a / 256 < 256 ^ k := by omega
    have hb' : b / 256 < 256 ^ k := by omega
    have ih := encodeBEAux_injective k (a / 256) (b / 256)
      ((a % 256) :: acc1) ((b % 256) :: acc2) ha' hb' heq
    have hcons : (a % 256) :: acc1 = (b % 256) :: acc2 := ih.2
    injection hcons with hmod hacc
    have hdiv : a / 256 = b / 256 := ih.1
    exact ⟨by omega, hacc⟩

private theorem decodeBEAux_encodeBEAux :
    ∀ (k n : Nat) (tail : List Nat),
      n < 256 ^ k →
      decodeBEAux 0 (encodeBEAux k n tail) = decodeBEAux n tail
  | 0, n, tail, hn => by
    have hpow : (256 : Nat) ^ 0 = 1 := rfl
    rw [hpow] at hn
    have hn0 : n = 0 := by omega
    rw [hn0]
    rfl
  | k + 1, n, tail, hn => by
    simp only [encodeBEAux]
    have hpow : (256 : Nat) ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    rw [hpow] at hn
    have hn' : n / 256 < 256 ^ k := by omega
    rw [decodeBEAux_encodeBEAux k (n / 256) ((n % 256) :: tail) hn']
    simp only [decodeBEAux]
    have hrec : n / 256 * 256 + n % 256 = n := by omega
    rw [hrec]

theorem u64be_length (n : Nat) : (u64be n).length = 8 := by
  unfold u64be
  rw [encodeBEAux_length 8 n []]
  rfl

#print axioms u64be_length

theorem u64be_allBytesValid (n : Nat) : allBytesValid (u64be n) :=
  encodeBEAux_allBytesValid 8 n [] trivial

#print axioms u64be_allBytesValid

theorem u64be_test_vector :
    u64be 0x0102030405060708 = [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08] := by
  decide

#print axioms u64be_test_vector

theorem decodeU64be_u64be (n : Nat) (hn : n < 2 ^ 64) :
    decodeU64be (u64be n) = n := by
  unfold decodeU64be u64be
  have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [← hpow] at hn
  rw [decodeBEAux_encodeBEAux 8 n [] hn]
  rfl

#print axioms decodeU64be_u64be

theorem u64be_prefix_free (a b : Nat) (r1 r2 : List Nat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : u64be a ++ r1 = u64be b ++ r2) :
    a = b ∧ r1 = r2 := by
  unfold u64be at heq
  rw [encodeBEAux_append, encodeBEAux_append] at heq
  have heq' : encodeBEAux 8 a r1 = encodeBEAux 8 b r2 := heq
  have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [← hpow] at ha hb
  exact encodeBEAux_injective 8 a b r1 r2 ha hb heq'

#print axioms u64be_prefix_free

theorem u64be_injective (a b : Nat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : u64be a = u64be b) :
    a = b :=
  (u64be_prefix_free a b [] [] ha hb (congrArg (fun l => l ++ []) heq)).1

#print axioms u64be_injective

def lp64 (bs : List Nat) : List Nat :=
  u64be bs.length ++ bs

theorem lp64_prefix_free (a b r1 r2 : List Nat)
    (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64)
    (heq : lp64 a ++ r1 = lp64 b ++ r2) :
    a = b ∧ r1 = r2 := by
  unfold lp64 at heq
  rw [list_append_assoc, list_append_assoc] at heq
  have hlen := u64be_prefix_free a.length b.length (a ++ r1) (b ++ r2) ha hb heq
  exact list_append_eq_of_length_eq a b r1 r2 hlen.1 hlen.2

#print axioms lp64_prefix_free

theorem lp64_injective (a b : List Nat)
    (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64)
    (heq : lp64 a = lp64 b) :
    a = b :=
  (lp64_prefix_free a b [] [] ha hb (congrArg (fun l => l ++ []) heq)).1

#print axioms lp64_injective

theorem lp64_pair_injective (a1 a2 b1 b2 : List Nat)
    (ha1 : a1.length < 2 ^ 64) (ha2 : a2.length < 2 ^ 64)
    (hb1 : b1.length < 2 ^ 64) (hb2 : b2.length < 2 ^ 64)
    (heq : lp64 a1 ++ lp64 a2 = lp64 b1 ++ lp64 b2) :
    a1 = b1 ∧ a2 = b2 := by
  have h1 := lp64_prefix_free a1 b1 (lp64 a2) (lp64 b2) ha1 hb1 heq
  exact ⟨h1.1, lp64_injective a2 b2 ha2 hb2 h1.2⟩

#print axioms lp64_pair_injective

end Spec.WireV3
