import Std.Tactic.BVDecide

namespace Spec.SLHDSA

-- =============================================================================
-- 1. FIPS 205 Section 4.2 ADRS (32-byte) & Section 11.2.1 Compressed ADRS (22-byte)
-- =============================================================================

def adrsBytes : Nat := 32
def adrsCompressedBytes : Nat := 22

def adrsTypeWOTSHash : UInt32 := 0
def adrsTypeWOTSPK : UInt32 := 1
def adrsTypeTree : UInt32 := 2
def adrsTypeFORSTree : UInt32 := 3
def adrsTypeFORSRoots : UInt32 := 4
def adrsTypeWOTSPRF : UInt32 := 5
def adrsTypeFORSPRF : UInt32 := 6

def be32Byte (v : UInt32) (idx : Nat) : UInt8 :=
  match idx with
  | 0 => (v >>> 24).toUInt8
  | 1 => (v >>> 16).toUInt8
  | 2 => (v >>> 8).toUInt8
  | _ => v.toUInt8

def be64Byte (v : UInt64) (idx : Nat) : UInt8 :=
  match idx with
  | 0 => (v >>> 56).toUInt8
  | 1 => (v >>> 48).toUInt8
  | 2 => (v >>> 40).toUInt8
  | 3 => (v >>> 32).toUInt8
  | 4 => (v >>> 24).toUInt8
  | 5 => (v >>> 16).toUInt8
  | 6 => (v >>> 8).toUInt8
  | _ => v.toUInt8

def fromBE32Bytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

def adrsSetLayer (a : Vector UInt8 32) (layer : UInt32) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if i.val < 4 then be32Byte layer i.val else a[i.val]

def adrsSetTree (a : Vector UInt8 32) (tree : UInt64) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if 4 ≤ i.val ∧ i.val < 8 then 0
    else if 8 ≤ i.val ∧ i.val < 16 then be64Byte tree (i.val - 8)
    else a[i.val]

def adrsSetTypeAndClear (a : Vector UInt8 32) (typ : UInt32) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if 16 ≤ i.val ∧ i.val < 20 then be32Byte typ (i.val - 16)
    else if 20 ≤ i.val then 0
    else a[i.val]

def adrsSetKeyPair (a : Vector UInt8 32) (kp : UInt32) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if 20 ≤ i.val ∧ i.val < 24 then be32Byte kp (i.val - 20)
    else a[i.val]

def adrsGetKeyPair (a : Vector UInt8 32) : UInt32 :=
  fromBE32Bytes a[20] a[21] a[22] a[23]

def adrsSetChainOrHeight (a : Vector UInt8 32) (val : UInt32) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if 24 ≤ i.val ∧ i.val < 28 then be32Byte val (i.val - 24)
    else a[i.val]

def adrsSetHashOrIndex (a : Vector UInt8 32) (val : UInt32) : Vector UInt8 32 :=
  Vector.ofFn fun i =>
    if 28 ≤ i.val ∧ i.val < 32 then be32Byte val (i.val - 28)
    else a[i.val]

def adrsCompressIndex (i : Nat) : Nat :=
  if i = 0 then 3
  else if i < 9 then i + 7
  else if i = 9 then 19
  else i + 10

theorem adrsCompressIndex_lt (i : Fin 22) : adrsCompressIndex i.val < 32 := by
  unfold adrsCompressIndex
  have hi := i.isLt
  split
  · omega
  · split
    · omega
    · split <;> omega

#print axioms adrsCompressIndex_lt

def adrsCompress (a : Vector UInt8 32) : Vector UInt8 22 :=
  Vector.ofFn fun i => a[adrsCompressIndex i.val]'(adrsCompressIndex_lt i)

-- Canonical FIPS 205 ADRS invariant for SHA-2 compressed addressing:
-- layer < 256 (bytes 0..2 zero), tree < 2^64 (bytes 4..7 zero), type < 256 (bytes 16..18 zero).
def isCanonicalADRS (a : Vector UInt8 32) : Prop :=
  a[0] = 0 ∧ a[1] = 0 ∧ a[2] = 0 ∧
  a[4] = 0 ∧ a[5] = 0 ∧ a[6] = 0 ∧ a[7] = 0 ∧
  a[16] = 0 ∧ a[17] = 0 ∧ a[18] = 0

private theorem u8_toUInt32_getLsbD (b : UInt8) (i : Nat) :
    b.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  simp only [UInt8.toUInt32, BitVec.getLsbD, UInt8.toNat]
  by_cases hi : i < 8
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem u32_toUInt8_getLsbD (v : UInt32) (i : Nat) :
    v.toUInt8.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
  simp only [UInt32.toUInt8, Nat.toUInt8, UInt8.ofNat, BitVec.ofNat, BitVec.getLsbD, UInt32.toNat]
  exact Nat.testBit_mod_two_pow v.toBitVec.toNat 8 i

private theorem u32_byte_shift_getLsbD (v k : UInt32) (n : Nat) (hkn : k.toNat = n) (hn : n < 32)
    (i : Nat) :
    ((v >>> k).toUInt8.toUInt32.toBitVec).getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD (n + i)) := by
  rw [u8_toUInt32_getLsbD, u32_toUInt8_getLsbD, UInt32.toBitVec_shiftRight]
  have hmod : (k.toBitVec % 32).toNat = n := by
    rw [BitVec.toNat_umod]
    change k.toNat % 32 = n
    rw [hkn]
    exact Nat.mod_eq_of_lt hn
  change (decide (i < 8) && (decide (i < 8) && (v.toBitVec >>> (k.toBitVec % 32).toNat).getLsbD i)) = _
  rw [BitVec.getLsbD_ushiftRight, hmod]
  cases decide (i < 8) <;> simp

private theorem u32_shl_getLsbD (x k : UInt32) (n : Nat) (hkn : k.toNat = n) (hn : n < 32)
    (i : Nat) :
    (x <<< k).toBitVec.getLsbD i =
      (decide (i < 32) && !decide (i < n) && x.toBitVec.getLsbD (i - n)) := by
  rw [UInt32.toBitVec_shiftLeft]
  have hmod : (k.toBitVec % 32).toNat = n := by
    rw [BitVec.toNat_umod]
    change k.toNat % 32 = n
    rw [hkn]
    exact Nat.mod_eq_of_lt hn
  change (x.toBitVec <<< (k.toBitVec % 32).toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft, hmod]

theorem fromBE32Bytes_be32Byte (v : UInt32) :
    fromBE32Bytes (be32Byte v 0) (be32Byte v 1) (be32Byte v 2) (be32Byte v 3) = v := by
  unfold fromBE32Bytes be32Byte
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
    u32_shl_getLsbD _ 8 8 rfl (by omega), u32_shl_getLsbD _ 16 16 rfl (by omega),
    u32_shl_getLsbD _ 24 24 rfl (by omega),
    u8_toUInt32_getLsbD, u32_toUInt8_getLsbD,
    u32_byte_shift_getLsbD _ 8 8 rfl (by omega), u32_byte_shift_getLsbD _ 16 16 rfl (by omega),
    u32_byte_shift_getLsbD _ 24 24 rfl (by omega)]
  by_cases h0 : i < 8
  · simp [hi, h0, show i < 16 by omega, show i < 24 by omega]
  · by_cases h1 : i < 16
    · have ha : 8 + (i - 8) = i := by omega
      simp [hi, h0, h1, show i - 8 < 8 by omega, ha, show i < 24 by omega]
    · by_cases h2 : i < 24
      · have ha : 16 + (i - 16) = i := by omega
        simp [hi, h0, h1, h2, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, ha]
      · have ha : 24 + (i - 24) = i := by omega
        simp [hi, h0, h1, h2, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
          show i - 24 < 8 by omega, ha]

#print axioms fromBE32Bytes_be32Byte

private theorem vec_getElem_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) :
    (Vector.ofFn f)[i] = f ⟨i, hi⟩ := by
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn f i _

theorem adrsGetKeyPair_setKeyPair (a : Vector UInt8 32) (kp : UInt32) :
    adrsGetKeyPair (adrsSetKeyPair a kp) = kp := by
  unfold adrsGetKeyPair adrsSetKeyPair
  rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
  exact fromBE32Bytes_be32Byte kp

#print axioms adrsGetKeyPair_setKeyPair

theorem adrsSetTypeAndClear_zeroes_tail (a : Vector UInt8 32) (typ : UInt32) (i : Fin 32)
    (hi : 20 ≤ i.val) :
    (adrsSetTypeAndClear a typ)[i.val] = 0 := by
  unfold adrsSetTypeAndClear
  rw [vec_getElem_ofFn]
  have h1 : ¬ (16 ≤ i.val ∧ i.val < 20) := by omega
  simp only [h1, hi, ↓reduceIte]

#print axioms adrsSetTypeAndClear_zeroes_tail

theorem adrsSetTypeAndClear_preserves_prefix (a : Vector UInt8 32) (typ : UInt32) (i : Fin 32)
    (hi : i.val < 16) :
    (adrsSetTypeAndClear a typ)[i.val] = a[i.val] := by
  unfold adrsSetTypeAndClear
  rw [vec_getElem_ofFn]
  have h1 : ¬ (16 ≤ i.val ∧ i.val < 20) := by omega
  have h2 : ¬ (20 ≤ i.val) := by omega
  simp only [h1, h2, ↓reduceIte]

#print axioms adrsSetTypeAndClear_preserves_prefix

theorem adrsCompress_injective_on_canonical (a b : Vector UInt8 32)
    (ha : isCanonicalADRS a) (hb : isCanonicalADRS b)
    (heq : adrsCompress a = adrsCompress b) :
    a = b := by
  have hget : ∀ k : Fin 22, a[adrsCompressIndex k.val]'(adrsCompressIndex_lt k) =
      b[adrsCompressIndex k.val]'(adrsCompressIndex_lt k) := by
    intro k
    have hk := congrArg (fun (v : Vector UInt8 22) => v[k.val]) heq
    dsimp only at hk
    unfold adrsCompress at hk
    rw [vec_getElem_ofFn, vec_getElem_ofFn] at hk
    exact hk
  cases a with
  | mk aa haa =>
    cases b with
    | mk ba hba =>
      congr 1
      apply Array.ext
      · omega
      · intro i hi1 hi2
        have hi32 : i < 32 := by omega
        change (Vector.mk aa haa)[i] = (Vector.mk ba hba)[i]
        rcases ha with ⟨ha0, ha1, ha2, ha4, ha5, ha6, ha7, ha16, ha17, ha18⟩
        rcases hb with ⟨hb0, hb1, hb2, hb4, hb5, hb6, hb7, hb16, hb17, hb18⟩
        by_cases h0 : i = 0
        · subst h0; rw [ha0, hb0]
        · by_cases h1 : i = 1
          · subst h1; rw [ha1, hb1]
          · by_cases h2 : i = 2
            · subst h2; rw [ha2, hb2]
            · by_cases h3 : i = 3
              · subst h3; exact hget ⟨0, by decide⟩
              · by_cases h4 : i = 4
                · subst h4; rw [ha4, hb4]
                · by_cases h5 : i = 5
                  · subst h5; rw [ha5, hb5]
                  · by_cases h6 : i = 6
                    · subst h6; rw [ha6, hb6]
                    · by_cases h7 : i = 7
                      · subst h7; rw [ha7, hb7]
                      · by_cases htree : i < 16
                        · have hk : i - 7 < 22 := by omega
                          have hidx : adrsCompressIndex (i - 7) = i := by
                            unfold adrsCompressIndex
                            have hne0 : i - 7 ≠ 0 := by omega
                            have hlt9 : i - 7 < 9 := by omega
                            simp only [hne0, hlt9, ↓reduceIte]
                            omega
                          have hg := hget ⟨i - 7, hk⟩
                          simpa only [hidx] using hg
                        · by_cases h16 : i = 16
                          · subst h16; rw [ha16, hb16]
                          · by_cases h17 : i = 17
                            · subst h17; rw [ha17, hb17]
                            · by_cases h18 : i = 18
                              · subst h18; rw [ha18, hb18]
                              · by_cases h19 : i = 19
                                · subst h19; exact hget ⟨9, by decide⟩
                                · have hk : i - 10 < 22 := by omega
                                  have hidx : adrsCompressIndex (i - 10) = i := by
                                    unfold adrsCompressIndex
                                    have hne0 : i - 10 ≠ 0 := by omega
                                    have hge9 : ¬ (i - 10 < 9) := by omega
                                    have hne9 : i - 10 ≠ 9 := by omega
                                    simp only [hne0, hge9, hne9, ↓reduceIte]
                                    omega
                                  have hg := hget ⟨i - 10, hk⟩
                                  simpa only [hidx] using hg

#print axioms adrsCompress_injective_on_canonical

-- =============================================================================
-- 2. FIPS 205 Section 5 WOTS+ (w = 16, lg_w = 4) Digits, Checksum, Chain Spans
-- =============================================================================

def wotsW : Nat := 16
def wotsLogW : Nat := 4
def wotsMaxDigit : Nat := 15
def maxHashN : Nat := 32
def maxWotsLen : Nat := 67

def wotsLen1 (n : Nat) : Nat := 2 * n
def wotsLen2 (_n : Nat) : Nat := 3
def wotsLen (n : Nat) : Nat := wotsLen1 n + wotsLen2 n

def wotsBase16MsgDigits : List UInt8 → List Nat
  | [] => []
  | b :: rest => (b.toNat / 16) :: (b.toNat % 16) :: wotsBase16MsgDigits rest

def wotsChecksum : List Nat → Nat
  | [] => 0
  | d :: rest => (15 - d) + wotsChecksum rest

def wotsChecksumDigits (csum : Nat) : List Nat :=
  [csum / 256, (csum / 16) % 16, csum % 16]

def wotsAllDigits (msg : List UInt8) : List Nat :=
  let d := wotsBase16MsgDigits msg
  d ++ wotsChecksumDigits (wotsChecksum d)

def wotsChainSpanValid (start steps : Nat) : Prop :=
  start + steps ≤ wotsMaxDigit

def wotsVerifySpan (digit : Nat) : Option (Nat × Nat) :=
  if digit ≤ wotsMaxDigit then some (digit, wotsMaxDigit - digit) else none

theorem wotsLen_values :
    wotsLen 16 = 35 ∧ wotsLen 24 = 51 ∧ wotsLen 32 = 67 ∧ wotsLen maxHashN = maxWotsLen := by
  unfold wotsLen wotsLen1 wotsLen2 maxHashN maxWotsLen
  decide

#print axioms wotsLen_values

theorem wotsBase16MsgDigits_length (msg : List UInt8) :
    (wotsBase16MsgDigits msg).length = wotsLen1 msg.length := by
  induction msg with
  | nil =>
    unfold wotsBase16MsgDigits wotsLen1
    rfl
  | cons b rest ih =>
    simp only [wotsBase16MsgDigits, List.length_cons, ih, wotsLen1]
    omega

#print axioms wotsBase16MsgDigits_length

theorem wotsAllDigits_length (msg : List UInt8) :
    (wotsAllDigits msg).length = wotsLen msg.length := by
  unfold wotsAllDigits wotsChecksumDigits wotsLen wotsLen2
  rw [List.length_append, wotsBase16MsgDigits_length]
  simp only [List.length_cons, List.length_nil]

#print axioms wotsAllDigits_length

theorem wotsChecksum_bound (msg : List UInt8) :
    wotsChecksum (wotsBase16MsgDigits msg) ≤ 30 * msg.length := by
  induction msg with
  | nil =>
    simp only [wotsBase16MsgDigits, wotsChecksum, List.length_nil]
    omega
  | cons b rest ih =>
    simp only [wotsBase16MsgDigits, wotsChecksum, List.length_cons]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    omega

#print axioms wotsChecksum_bound

theorem wotsChecksum_fits_three_nibbles (msg : List UInt8) (h : msg.length ≤ maxHashN) :
    wotsChecksum (wotsBase16MsgDigits msg) < 4096 := by
  have hb := wotsChecksum_bound msg
  unfold maxHashN at h
  omega

#print axioms wotsChecksum_fits_three_nibbles

theorem wotsChecksumDigits_reconstruct (csum : Nat) (h : csum < 4096) :
    let ds := wotsChecksumDigits csum
    ds.length = 3 ∧
    (∀ d : Nat, d ∈ ds → d < 16) ∧
    (csum / 256) * 256 + ((csum / 16) % 16) * 16 + (csum % 16) = csum := by
  unfold wotsChecksumDigits
  refine ⟨rfl, ?_, by omega⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> omega

#print axioms wotsChecksumDigits_reconstruct

theorem wotsAllDigits_lt_16 (msg : List UInt8) (h : msg.length ≤ maxHashN) :
    ∀ d : Nat, d ∈ wotsAllDigits msg → d < 16 := by
  unfold wotsAllDigits
  intro d hd
  rw [List.mem_append] at hd
  cases hd with
  | inl hmsg =>
    clear h
    induction msg with
    | nil => simp [wotsBase16MsgDigits] at hmsg
    | cons b rest ih =>
      simp only [wotsBase16MsgDigits, List.mem_cons] at hmsg
      have hb : b.toNat < 256 := b.toBitVec.isLt
      rcases hmsg with rfl | rfl | hrest
      · omega
      · omega
      · exact ih hrest
  | inr hcs =>
    have hlt := wotsChecksum_fits_three_nibbles msg h
    exact (wotsChecksumDigits_reconstruct (wotsChecksum (wotsBase16MsgDigits msg)) hlt).2.1 d hcs

#print axioms wotsAllDigits_lt_16

theorem wotsVerifySpan_completes_chain (digit : Nat) (h : digit ≤ wotsMaxDigit) :
    ∃ start steps : Nat,
      wotsVerifySpan digit = some (start, steps) ∧
      start = digit ∧ start + steps = wotsMaxDigit ∧ wotsChainSpanValid start steps := by
  refine ⟨digit, wotsMaxDigit - digit, ?_, rfl, by omega, ?_⟩
  · unfold wotsVerifySpan
    simp only [h, ↓reduceIte]
  · unfold wotsChainSpanValid
    omega

#print axioms wotsVerifySpan_completes_chain

-- =============================================================================
-- 3. FIPS 205 Table 2: All 12 Parameter Sets & FORS / Hypertree / XMSS Layouts
-- =============================================================================

structure Params where
  name : String
  isSHAKE : Bool
  n : Nat
  h : Nat
  d : Nat
  hp : Nat
  a : Nat
  k : Nat
  m : Nat
  sigSize : Nat
  deriving DecidableEq, Repr

structure DigestLayout where
  kaBytes : Nat
  treeBits : Nat
  treeBytes : Nat
  leafBits : Nat
  leafBytes : Nat
  deriving DecidableEq, Repr

structure SigLayout where
  rOff : Nat
  forsOff : Nat
  forsSize : Nat
  htOff : Nat
  htSize : Nat
  layerSize : Nat
  wotsLenVal : Nat
  treeStride : Nat
  deriving DecidableEq, Repr

def ceilDiv8 (bits : Nat) : Nat :=
  (bits + 7) / 8

def validHashN (n : Nat) : Bool :=
  (n == 16) || (n == 24) || (n == 32)

def validDims (p : Params) : Bool :=
  validHashN p.n &&
  decide (63 ≤ p.h) && decide (p.h ≤ 68) &&
  decide (7 ≤ p.d) && decide (p.d ≤ 22) &&
  decide (3 ≤ p.hp) && decide (p.hp ≤ 9) &&
  decide (p.d * p.hp = p.h)

def validFORS (p : Params) : Bool :=
  decide (6 ≤ p.a) && decide (p.a ≤ 14) &&
  decide (14 ≤ p.k) && decide (p.k ≤ 35) &&
  decide (30 ≤ p.m) && decide (p.m ≤ 49) &&
  decide (ceilDiv8 (p.k * p.a) + ceilDiv8 (p.h - p.hp) + ceilDiv8 p.hp = p.m)

def expectedSigSize (p : Params) : Nat :=
  p.n + p.k * (1 + p.a) * p.n + p.d * (wotsLen p.n + p.hp) * p.n

def validParams (p : Params) : Bool :=
  validDims p &&
  validFORS p &&
  decide (p.h - p.hp ≤ 64) &&
  decide (wotsLen p.n ≤ maxWotsLen) &&
  decide (p.sigSize = expectedSigSize p)

def computeDigestLayout (p : Params) : DigestLayout :=
  let treeBits := p.h - p.hp
  { kaBytes := ceilDiv8 (p.k * p.a)
    treeBits := treeBits
    treeBytes := ceilDiv8 treeBits
    leafBits := p.hp
    leafBytes := ceilDiv8 p.hp }

def computeSigLayout (p : Params) : SigLayout :=
  let wLen := wotsLen p.n
  let stride := (1 + p.a) * p.n
  let forsSize := p.k * stride
  let layerSize := (wLen + p.hp) * p.n
  let htSize := p.d * layerSize
  { rOff := 0
    forsOff := p.n
    forsSize := forsSize
    htOff := p.n + forsSize
    htSize := htSize
    layerSize := layerSize
    wotsLenVal := wLen
    treeStride := stride }

def forsTreeBounds (p : Params) (treeIdx : Nat) : Nat × Nat :=
  let stride := (1 + p.a) * p.n
  (treeIdx * stride, treeIdx * stride + stride)

def forsAuthBounds (p : Params) (treeBase height : Nat) : Nat × Nat :=
  let lo := treeBase + (1 + height) * p.n
  (lo, lo + p.n)

def htLayerBounds (p : Params) (layer : Nat) : Nat × Nat :=
  let layerSize := (wotsLen p.n + p.hp) * p.n
  (layer * layerSize, layer * layerSize + layerSize)

def xmssAuthBounds (p : Params) (height : Nat) : Nat × Nat :=
  let authOff := wotsLen p.n * p.n
  let lo := authOff + height * p.n
  (lo, lo + p.n)

-- All 12 official FIPS 205 Table 2 parameter sets.
def paramsSHA2_128s : Params :=
  { name := "SLH-DSA-SHA2-128s", isSHAKE := false, n := 16, h := 63, d := 7, hp := 9, a := 12, k := 14, m := 30, sigSize := 7856 }
def paramsSHA2_128f : Params :=
  { name := "SLH-DSA-SHA2-128f", isSHAKE := false, n := 16, h := 66, d := 22, hp := 3, a := 6, k := 33, m := 34, sigSize := 17088 }
def paramsSHA2_192s : Params :=
  { name := "SLH-DSA-SHA2-192s", isSHAKE := false, n := 24, h := 63, d := 7, hp := 9, a := 14, k := 17, m := 39, sigSize := 16224 }
def paramsSHA2_192f : Params :=
  { name := "SLH-DSA-SHA2-192f", isSHAKE := false, n := 24, h := 66, d := 22, hp := 3, a := 8, k := 33, m := 42, sigSize := 35664 }
def paramsSHA2_256s : Params :=
  { name := "SLH-DSA-SHA2-256s", isSHAKE := false, n := 32, h := 64, d := 8, hp := 8, a := 14, k := 22, m := 47, sigSize := 29792 }
def paramsSHA2_256f : Params :=
  { name := "SLH-DSA-SHA2-256f", isSHAKE := false, n := 32, h := 68, d := 17, hp := 4, a := 9, k := 35, m := 49, sigSize := 49856 }
def paramsSHAKE_128s : Params :=
  { name := "SLH-DSA-SHAKE-128s", isSHAKE := true, n := 16, h := 63, d := 7, hp := 9, a := 12, k := 14, m := 30, sigSize := 7856 }
def paramsSHAKE_128f : Params :=
  { name := "SLH-DSA-SHAKE-128f", isSHAKE := true, n := 16, h := 66, d := 22, hp := 3, a := 6, k := 33, m := 34, sigSize := 17088 }
def paramsSHAKE_192s : Params :=
  { name := "SLH-DSA-SHAKE-192s", isSHAKE := true, n := 24, h := 63, d := 7, hp := 9, a := 14, k := 17, m := 39, sigSize := 16224 }
def paramsSHAKE_192f : Params :=
  { name := "SLH-DSA-SHAKE-192f", isSHAKE := true, n := 24, h := 66, d := 22, hp := 3, a := 8, k := 33, m := 42, sigSize := 35664 }
def paramsSHAKE_256s : Params :=
  { name := "SLH-DSA-SHAKE-256s", isSHAKE := true, n := 32, h := 64, d := 8, hp := 8, a := 14, k := 22, m := 47, sigSize := 29792 }
def paramsSHAKE_256f : Params :=
  { name := "SLH-DSA-SHAKE-256f", isSHAKE := true, n := 32, h := 68, d := 17, hp := 4, a := 9, k := 35, m := 49, sigSize := 49856 }

def allFIPS205Params : List Params :=
  [paramsSHA2_128s, paramsSHA2_128f, paramsSHA2_192s, paramsSHA2_192f, paramsSHA2_256s, paramsSHA2_256f,
   paramsSHAKE_128s, paramsSHAKE_128f, paramsSHAKE_192s, paramsSHAKE_192f, paramsSHAKE_256s, paramsSHAKE_256f]

theorem all_12_fips205_params_valid :
    allFIPS205Params.length = 12 ∧ allFIPS205Params.all validParams = true := by
  decide

#print axioms all_12_fips205_params_valid

theorem sigLayout_exact_partition (p : Params) (hp : validParams p = true) :
    let lay := computeSigLayout p
    lay.rOff = 0 ∧
    lay.forsOff = p.n ∧
    lay.htOff = p.n + lay.forsSize ∧
    lay.htOff + lay.htSize = p.sigSize := by
  unfold validParams expectedSigSize at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hsig : p.sigSize = p.n + p.k * (1 + p.a) * p.n + p.d * (wotsLen p.n + p.hp) * p.n := hp.2
  unfold computeSigLayout
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [hsig, Nat.mul_assoc p.k (1 + p.a) p.n, Nat.mul_assoc p.d (wotsLen p.n + p.hp) p.n]

#print axioms sigLayout_exact_partition

theorem digestLayout_exact_sum (p : Params) (hp : validParams p = true) :
    let lay := computeDigestLayout p
    lay.kaBytes + lay.treeBytes + lay.leafBytes = p.m ∧ lay.treeBits ≤ 64 := by
  unfold validParams validFORS at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  unfold computeDigestLayout
  exact ⟨hp.1.1.1.2.2, hp.1.1.2⟩

#print axioms digestLayout_exact_sum

theorem forsTreeBounds_inbounds_and_ordered (p : Params) (i j : Nat) (hij : i < j) (hj : j < p.k) :
    let bi := forsTreeBounds p i
    let bj := forsTreeBounds p j
    let lay := computeSigLayout p
    bi.2 ≤ bj.1 ∧ bj.2 ≤ lay.forsSize := by
  unfold forsTreeBounds computeSigLayout
  dsimp only
  have h1 : i * ((1 + p.a) * p.n) + (1 + p.a) * p.n = (i + 1) * ((1 + p.a) * p.n) :=
    (Nat.succ_mul i ((1 + p.a) * p.n)).symm
  have h2 : (i + 1) * ((1 + p.a) * p.n) ≤ j * ((1 + p.a) * p.n) :=
    Nat.mul_le_mul_right ((1 + p.a) * p.n) (by omega)
  have h3 : j * ((1 + p.a) * p.n) + (1 + p.a) * p.n = (j + 1) * ((1 + p.a) * p.n) :=
    (Nat.succ_mul j ((1 + p.a) * p.n)).symm
  have h4 : (j + 1) * ((1 + p.a) * p.n) ≤ p.k * ((1 + p.a) * p.n) :=
    Nat.mul_le_mul_right ((1 + p.a) * p.n) (by omega)
  rw [h1, h3]
  exact ⟨h2, h4⟩

#print axioms forsTreeBounds_inbounds_and_ordered

theorem htLayerBounds_inbounds_and_ordered (p : Params) (i j : Nat) (hij : i < j) (hj : j < p.d) :
    let bi := htLayerBounds p i
    let bj := htLayerBounds p j
    let lay := computeSigLayout p
    bi.2 ≤ bj.1 ∧ bj.2 ≤ lay.htSize := by
  unfold htLayerBounds computeSigLayout
  dsimp only
  have h1 : i * ((wotsLen p.n + p.hp) * p.n) + (wotsLen p.n + p.hp) * p.n =
      (i + 1) * ((wotsLen p.n + p.hp) * p.n) :=
    (Nat.succ_mul i ((wotsLen p.n + p.hp) * p.n)).symm
  have h2 : (i + 1) * ((wotsLen p.n + p.hp) * p.n) ≤ j * ((wotsLen p.n + p.hp) * p.n) :=
    Nat.mul_le_mul_right ((wotsLen p.n + p.hp) * p.n) (by omega)
  have h3 : j * ((wotsLen p.n + p.hp) * p.n) + (wotsLen p.n + p.hp) * p.n =
      (j + 1) * ((wotsLen p.n + p.hp) * p.n) :=
    (Nat.succ_mul j ((wotsLen p.n + p.hp) * p.n)).symm
  have h4 : (j + 1) * ((wotsLen p.n + p.hp) * p.n) ≤ p.d * ((wotsLen p.n + p.hp) * p.n) :=
    Nat.mul_le_mul_right ((wotsLen p.n + p.hp) * p.n) (by omega)
  rw [h1, h3]
  exact ⟨h2, h4⟩

#print axioms htLayerBounds_inbounds_and_ordered

theorem xmssAuthBounds_in_layer (p : Params) (height : Nat) (hh : height < p.hp) :
    let b := xmssAuthBounds p height
    let lay := computeSigLayout p
    wotsLen p.n * p.n ≤ b.1 ∧ b.2 ≤ lay.layerSize := by
  unfold xmssAuthBounds computeSigLayout
  dsimp only
  have h1 : (wotsLen p.n + p.hp) * p.n = wotsLen p.n * p.n + p.hp * p.n :=
    Nat.add_mul (wotsLen p.n) p.hp p.n
  have h2 : height * p.n + p.n = (height + 1) * p.n := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (height + 1) * p.n ≤ p.hp * p.n := Nat.mul_le_mul_right p.n (by omega)
  exact ⟨by omega, by omega⟩

#print axioms xmssAuthBounds_in_layer

theorem forsAuthBounds_in_tree (p : Params) (treeBase height : Nat) (hh : height < p.a) :
    let b := forsAuthBounds p treeBase height
    let lay := computeSigLayout p
    treeBase + p.n ≤ b.1 ∧ b.2 ≤ treeBase + lay.treeStride := by
  unfold forsAuthBounds computeSigLayout
  dsimp only
  have h1 : (1 + height) * p.n = p.n + height * p.n := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : (1 + height) * p.n + p.n = (1 + (height + 1)) * p.n := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
    omega
  have h3 : (1 + (height + 1)) * p.n ≤ (1 + p.a) * p.n := Nat.mul_le_mul_right p.n (by omega)
  exact ⟨by omega, by omega⟩

#print axioms forsAuthBounds_in_tree

end Spec.SLHDSA
