set_option autoImplicit false

namespace Spec.StatefulHBS

-- =============================================================================
-- 0. Pure Arithmetic and Base-B Digit Representation Lemmas
-- =============================================================================

/-- Big-endian base-256 polynomial evaluation of the first `k` bytes of `b`. -/
def decodeBEBytes (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => decodeBEBytes b k * 256 + b k

/-- Byte at big-endian index `i` (0 = most significant) in a `k`-byte encoding of `v`. -/
def encodeBEByte (v k i : Nat) : Nat :=
  (v / 256 ^ (k - 1 - i)) % 256

private theorem nat_div_lt_of_lt_mul {x y k : Nat} (h : x < y * k) : x / k < y := by
  have hdm : k * (x / k) + x % k = x := Nat.div_add_mod x k
  by_cases hlt : x / k < y
  · exact hlt
  · have hge : y ≤ x / k := by omega
    have hmul : y * k ≤ (x / k) * k := Nat.mul_le_mul hge (Nat.le_refl k)
    rw [Nat.mul_comm k (x / k)] at hdm
    omega

private theorem pow_pos_of_pos (base : Nat) (hb : 0 < base) (k : Nat) : 0 < base ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

theorem decodeBEBytes_lt_pow (b : Nat → Nat) (k : Nat)
    (hb : ∀ i : Nat, i < k → b i < 256) :
    decodeBEBytes b k < 256 ^ k := by
  induction k with
  | zero =>
    unfold decodeBEBytes
    decide
  | succ m ih =>
    unfold decodeBEBytes
    have hm : decodeBEBytes b m < 256 ^ m := ih (fun i hi => hb i (by omega))
    have hlast : b m < 256 := hb m (by omega)
    have hle : (decodeBEBytes b m + 1) * 256 ≤ 256 ^ m * 256 :=
      Nat.mul_le_mul (by omega) (Nat.le_refl 256)
    rw [Nat.add_mul, Nat.one_mul] at hle
    rw [Nat.pow_succ]
    omega

#print axioms Spec.StatefulHBS.decodeBEBytes_lt_pow

private theorem decodeBEBytes_congr (b1 b2 : Nat → Nat) (k : Nat)
    (h : ∀ i : Nat, i < k → b1 i = b2 i) :
    decodeBEBytes b1 k = decodeBEBytes b2 k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold decodeBEBytes
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem decodeBEBytes_encodeBEByte (v k : Nat) (hv : v < 256 ^ k) :
    decodeBEBytes (encodeBEByte v k) k = v := by
  induction k generalizing v with
  | zero =>
    unfold decodeBEBytes
    have h0 : 256 ^ 0 = 1 := rfl
    omega
  | succ m ih =>
    unfold decodeBEBytes
    have hvDiv : v / 256 < 256 ^ m := by
      rw [Nat.pow_succ] at hv
      exact nat_div_lt_of_lt_mul hv
    have hcongr : decodeBEBytes (encodeBEByte v (m + 1)) m =
        decodeBEBytes (encodeBEByte (v / 256) m) m := by
      apply decodeBEBytes_congr
      intro i hi
      unfold encodeBEByte
      have hsub : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm (256 ^ (m - 1 - i)) 256, ← Nat.div_div_eq_div_mul]
    rw [hcongr, ih (v / 256) hvDiv]
    unfold encodeBEByte
    have hsub0 : m + 1 - 1 - m = 0 := by omega
    rw [hsub0, Nat.pow_zero, Nat.div_one]
    have hdm := Nat.div_add_mod v 256
    rw [Nat.mul_comm] at hdm
    exact hdm

#print axioms Spec.StatefulHBS.decodeBEBytes_encodeBEByte

/-- Fundamental base-B digit comparison lemma: if `c2 < c1 < B^k` for radix `B >= 2`,
    there exists a digit position `pos < k` where the `pos`-th base-B digit of `c2`
    is strictly smaller than the `pos`-th base-B digit of `c1`. -/
theorem baseB_lt_exists_digit_lt (B : Nat) (hB : 2 ≤ B) :
    ∀ (k c1 c2 : Nat), c2 < c1 → c1 < B ^ k →
      ∃ pos : Nat, pos < k ∧ (c2 / B ^ pos) % B < (c1 / B ^ pos) % B
  | 0, c1, c2, hlt, hbound => by
    have h0 : B ^ 0 = 1 := rfl
    omega
  | k + 1, c1, c2, hlt, hbound => by
    have hBpos : 0 < B := by omega
    have hdm1 : B * (c1 / B) + c1 % B = c1 := Nat.div_add_mod c1 B
    have hdm2 : B * (c2 / B) + c2 % B = c2 := Nat.div_add_mod c2 B
    have hmod1 : c1 % B < B := Nat.mod_lt c1 hBpos
    have hmod2 : c2 % B < B := Nat.mod_lt c2 hBpos
    by_cases hq : c2 / B < c1 / B
    · have hc1div : c1 / B < B ^ k := by
        rw [Nat.pow_succ] at hbound
        exact nat_div_lt_of_lt_mul hbound
      have ⟨pos, hposLt, hdig⟩ := baseB_lt_exists_digit_lt B hB k (c1 / B) (c2 / B) hq hc1div
      refine ⟨pos + 1, by omega, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (B ^ pos) B, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact hdig
    · have hqEq : c2 / B = c1 / B := by
        by_cases hgt : c1 / B < c2 / B
        · have hle : (c1 / B + 1) * B ≤ (c2 / B) * B :=
            Nat.mul_le_mul (by omega) (Nat.le_refl B)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c1 / B) B, Nat.mul_comm (c2 / B) B] at hle
          omega
        · omega
      refine ⟨0, by omega, ?_⟩
      rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
      rw [hqEq] at hdm2
      omega

#print axioms Spec.StatefulHBS.baseB_lt_exists_digit_lt

-- =============================================================================
-- 1. RFC 8554 LMS / HSS Independent Specification
-- =============================================================================

/-- RFC 8554 supported hash output sizes `m in {24, 32}` (SHA-256/192 and SHA-256). -/
def validLMSHashM (m : Nat) : Bool :=
  m == 24 || m == 32

/-- RFC 8554 supported Winternitz widths `w in {1, 2, 4, 8}`. -/
def validLMSW (w : Nat) : Bool :=
  w == 1 || w == 2 || w == 4 || w == 8

/-- Maximum Winternitz digit `2^w - 1` for valid `w`, or `0` otherwise. -/
def lmsMaxDigit (w : Nat) : Nat :=
  if validLMSW w then 2 ^ w - 1 else 0

/-- Number of `w`-bit digits packed per byte (`8 / w`) for valid `w`, or `0` otherwise. -/
def lmsElemsPerByte (w : Nat) : Nat :=
  if validLMSW w then 8 / w else 0

/-- Verification chain span `(start, remSteps)` from a message/checksum digit `digit <= 2^w - 1`. -/
def lmsChainVerifySpan (digit w : Nat) : Option (Nat × Nat) :=
  if validLMSW w && decide (digit ≤ lmsMaxDigit w) then
    some (digit, lmsMaxDigit w - digit)
  else
    none

/-- Split a Winternitz digit index `idx` into `(byteIdx, lane)` for width `w`. -/
def lmsIndexSplit (idx w : Nat) : Option (Nat × Nat) :=
  if validLMSW w then
    let epb := 8 / w
    some (idx / epb, idx % epb)
  else
    none

/-- RFC 8554 Section 3.1.3 byte-level digit extraction `coef` for lane `0 <= lane < 8/w`:
    `(byte / 2^(8 - w*(lane + 1))) mod 2^w`. -/
def lmsByteDigit (byte lane w : Nat) : Nat :=
  (byte / 2 ^ (8 - w * (lane + 1))) % (2 ^ w)

/-- RFC 8554 Section 3.1.3 `coef(S, i, w)` over a byte function `msg` of length `msgLen`. -/
def lmsCoef (msg : Nat → Nat) (msgLen idx w : Nat) : Option Nat :=
  match lmsIndexSplit idx w with
  | none => none
  | some (byteIdx, lane) =>
    if byteIdx < msgLen ∧ msg byteIdx < 256 then
      some (lmsByteDigit (msg byteIdx) lane w)
    else
      none

/-- Raw Winternitz checksum `sum_{i=0}^{u-1} (maxD - digits(i))`. -/
def rawChecksumSum (digits : Nat → Nat) (maxD : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rawChecksumSum digits maxD k + (maxD - digits k)

/-- RFC 8554 Section 4.4 raw Winternitz checksum over an `m`-byte digest. -/
def lmsRawChecksum (msg : Nat → Nat) (m w : Nat) : Nat :=
  let epb := 8 / w
  rawChecksumSum (fun i => lmsByteDigit (msg (i / epb)) (i % epb) w) (2 ^ w - 1) (m * epb)

/-- RFC 8554 Section 4.4 left-shifted 16-bit checksum `(sum * 2^ls) mod 2^16`. -/
def lmsScaleChecksum (sum ls : Nat) : Nat :=
  (sum * 2 ^ ls) % 65536

/-- RFC 8554 Section 4.4 full checksum specification returning `none` on invalid parameters. -/
def lmsChecksum (msg : Nat → Nat) (msgLen m w ls : Nat) : Option Nat :=
  if validLMSHashM m && validLMSW w && decide (ls ≤ 15) && decide (m ≤ msgLen) then
    some (lmsScaleChecksum (lmsRawChecksum msg m w) ls)
  else
    none

/-- RFC 8554 Section 5 1-indexed binary heap Merkle authentication step from `nodeIdx`. -/
def lmsAuthStep (nodeIdx leaves : Nat) : Option (Nat × Nat × Bool) :=
  if 2 ≤ leaves ∧ leaves ≤ 33554432 ∧ 2 ≤ nodeIdx ∧ nodeIdx < 2 * leaves then
    let parent := nodeIdx / 2
    if nodeIdx % 2 = 1 then
      some (nodeIdx - 1, parent, true)
    else
      some (nodeIdx + 1, parent, false)
  else
    none

/-- RFC 8554 parameter dimensions for single-tree LMS or multi-level HSS. -/
structure LMSDimsSpec where
  lmsType : Nat
  otsType : Nat
  levels : Nat
  m : Nat
  h : Nat
  w : Nat
  p : Nat
  ls : Nat
  deriving Repr, DecidableEq

def validLMSDims (d : LMSDimsSpec) : Bool :=
  validLMSHashM d.m &&
  decide (1 ≤ d.h) && decide (d.h ≤ 25) &&
  decide (1 ≤ d.levels) && decide (d.levels ≤ 8) &&
  decide (d.h * d.levels ≤ 63) &&
  decide (0 < d.lmsType) && decide (0 < d.otsType) &&
  validLMSW d.w &&
  decide (1 ≤ d.p) && decide (d.p ≤ 67) &&
  decide (d.ls ≤ 15)

/-- RFC 8554 Section 5.3 single-tree LMS public key size `24 + m` bytes. -/
def lmsSinglePKSize (m : Nat) : Nat := 24 + m

/-- RFC 8554 Section 5.4 single-tree LMS signature size `4 + (4 + m + p*m) + 4 + h*m`. -/
def lmsSingleSigSize (m h p : Nat) : Nat :=
  12 + m + p * m + h * m

/-- RFC 8554 / HSS `(pkSize, singlePKSize, singleSigSize, fullSigSize)`. -/
def lmsSizes (d : LMSDimsSpec) : Option (Nat × Nat × Nat × Nat) :=
  if validLMSDims d then
    let spk := lmsSinglePKSize d.m
    let ssig := lmsSingleSigSize d.m d.h d.p
    if d.levels == 1 then
      some (spk, spk, ssig, ssig)
    else
      let pkSize := 4 + spk
      let fullSig := 4 + (d.levels - 1) * (ssig + spk) + ssig
      some (pkSize, spk, ssig, fullSig)
  else
    none

/-- RFC 8554 Section 6 HSS signed-public-key level bounds `(sigLo, sigHi, pkLo, pkHi)`. -/
def lmsHSSLevelBounds (d : LMSDimsSpec) (level : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if validLMSDims d && decide (1 < d.levels) && decide (level < d.levels - 1) then
    let spk := lmsSinglePKSize d.m
    let ssig := lmsSingleSigSize d.m d.h d.p
    let stride := ssig + spk
    let sigLo := 4 + level * stride
    let sigHi := sigLo + ssig
    let pkLo := sigHi
    let pkHi := pkLo + spk
    some (sigLo, sigHi, pkLo, pkHi)
  else
    none

/-- RFC 8554 single-tree signature field offsets `(cOff, otsOff, otsEnd, lmsTypeOff, authOff, authEnd)`. -/
def lmsSingleTreeSigLayout (d : LMSDimsSpec) (sigLen pkLen q leaves : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if validLMSDims d && decide (2 ≤ leaves) && decide (leaves ≤ 33554432) && decide (q < leaves) then
    let spk := lmsSinglePKSize d.m
    let ssig := lmsSingleSigSize d.m d.h d.p
    if pkLen == spk && sigLen == ssig then
      let cOff := 8
      let otsOff := cOff + d.m
      let otsEnd := otsOff + d.p * d.m
      let lmsTypeOff := otsEnd
      let authOff := lmsTypeOff + 4
      let authEnd := authOff + d.h * d.m
      some (cOff, otsOff, otsEnd, lmsTypeOff, authOff, authEnd)
    else
      none
  else
    none

/-- Flat Merkle node table slice bounds `[idx * m, (idx + 1) * m)` within `nodeLen`. -/
def lmsNodeSliceBounds (nodeLen idx m : Nat) : Option (Nat × Nat) :=
  if validLMSHashM m && decide (m ≤ nodeLen) && decide (idx ≤ (nodeLen - m) / m) then
    some (idx * m, idx * m + m)
  else
    none

/-- Tree leaf count `2^h` and 32-bit-safe node buffer byte size `2 * 2^h * m`. -/
def lmsTreeBufferBytes (h m : Nat) : Option (Nat × Nat) :=
  if 1 ≤ h ∧ h ≤ 25 ∧ validLMSHashM m = true then
    let leaves := 2 ^ h
    if m = 32 ∧ 33554431 < leaves then
      none
    else
      some (leaves, 2 * leaves * m)
  else
    none

theorem lmsByteDigit_lt (byte lane w : Nat) :
    lmsByteDigit byte lane w < 2 ^ w := by
  unfold lmsByteDigit
  exact Nat.mod_lt _ (pow_pos_of_pos 2 (by decide) w)

#print axioms Spec.StatefulHBS.lmsByteDigit_lt

theorem lmsChainVerifySpan_total (digit w start rem : Nat)
    (h : lmsChainVerifySpan digit w = some (start, rem)) :
    validLMSW w = true ∧ start = digit ∧ start + rem = 2 ^ w - 1 ∧ start ≤ 2 ^ w - 1 := by
  unfold lmsChainVerifySpan at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hw := hcond.1
    have hd := hcond.2
    unfold lmsMaxDigit at hd h
    rw [if_pos hw] at hd h
    injection h with hpair
    have hs : start = digit := (congrArg Prod.fst hpair).symm
    have hr : rem = 2 ^ w - 1 - digit := (congrArg Prod.snd hpair).symm
    exact ⟨hw, hs, by omega, by omega⟩
  · cases h

#print axioms Spec.StatefulHBS.lmsChainVerifySpan_total

theorem rawChecksumSum_le_max (digits : Nat → Nat) (maxD : Nat) :
    ∀ u : Nat, rawChecksumSum digits maxD u ≤ u * maxD
  | 0 => by
    unfold rawChecksumSum
    omega
  | k + 1 => by
    unfold rawChecksumSum
    have ih := rawChecksumSum_le_max digits maxD k
    rw [Nat.add_mul, Nat.one_mul]
    omega

#print axioms Spec.StatefulHBS.rawChecksumSum_le_max

theorem rawChecksumSum_le_antitone (d1 d2 : Nat → Nat) (maxD : Nat) :
    ∀ u : Nat, (∀ i : Nat, i < u → d1 i ≤ d2 i) →
      rawChecksumSum d2 maxD u ≤ rawChecksumSum d1 maxD u
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    unfold rawChecksumSum
    have ih := rawChecksumSum_le_antitone d1 d2 maxD k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    omega

#print axioms Spec.StatefulHBS.rawChecksumSum_le_antitone

/-- Core Winternitz anti-forgery monotonicity theorem (RFC 8554 / RFC 8391):
    if every message digit of `d2` is at least that of `d1` (and bounded by `maxD`)
    with at least one digit strictly greater, then the raw checksum strictly decreases. -/
theorem rawChecksumSum_strict_antitone (d1 d2 : Nat → Nat) (maxD : Nat) :
    ∀ u : Nat,
      (∀ i : Nat, i < u → d1 i ≤ d2 i ∧ d2 i ≤ maxD) →
      (∃ j : Nat, j < u ∧ d1 j < d2 j) →
      rawChecksumSum d2 maxD u < rawChecksumSum d1 maxD u
  | 0, _, ⟨j, hj, _⟩ => by omega
  | k + 1, hle, ⟨j, hj, hlt⟩ => by
    unfold rawChecksumSum
    by_cases hjk : j = k
    · subst hjk
      have hprefix := rawChecksumSum_le_antitone d1 d2 maxD j (fun i hi => (hle i (by omega)).1)
      have htop := hle j (by omega)
      omega
    · have ih := rawChecksumSum_strict_antitone d1 d2 maxD k
        (fun i hi => hle i (by omega)) ⟨j, by omega, hlt⟩
      have htop := hle k (by omega)
      omega

#print axioms Spec.StatefulHBS.rawChecksumSum_strict_antitone

theorem lmsRawChecksum_lt_u16 (msg : Nat → Nat) (m w : Nat)
    (hm : validLMSHashM m = true) (hw : validLMSW w = true) :
    lmsRawChecksum msg m w ≤ m * (8 / w) * (2 ^ w - 1) ∧
    lmsRawChecksum msg m w < 65536 := by
  unfold lmsRawChecksum
  have hle := rawChecksumSum_le_max
    (fun i => lmsByteDigit (msg (i / (8 / w))) (i % (8 / w)) w) (2 ^ w - 1) (m * (8 / w))
  have hcap : m * (8 / w) * (2 ^ w - 1) < 65536 := by
    unfold validLMSHashM at hm
    unfold validLMSW at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hm hw
    rcases hm with rfl | rfl <;>
    rcases hw with ((rfl | rfl) | rfl) | rfl <;>
    decide
  exact ⟨hle, Nat.lt_of_le_of_lt hle hcap⟩

#print axioms Spec.StatefulHBS.lmsRawChecksum_lt_u16

/-- RFC 8554 LM-OTS Winternitz anti-forgery invariant: advancing any message digit
    without retreating others strictly reduces the raw checksum and strictly reduces
    at least one base-`2^w` checksum digit within 16 bits. -/
theorem lmsRawChecksum_antiforgery (msg1 msg2 : Nat → Nat) (m w : Nat)
    (hm : validLMSHashM m = true) (hw : validLMSW w = true)
    (hle : ∀ i : Nat, i < m * (8 / w) →
      lmsByteDigit (msg1 (i / (8 / w))) (i % (8 / w)) w ≤
      lmsByteDigit (msg2 (i / (8 / w))) (i % (8 / w)) w)
    (hstrict : ∃ j : Nat, j < m * (8 / w) ∧
      lmsByteDigit (msg1 (j / (8 / w))) (j % (8 / w)) w <
      lmsByteDigit (msg2 (j / (8 / w))) (j % (8 / w)) w) :
    lmsRawChecksum msg2 m w < lmsRawChecksum msg1 m w ∧
    ∃ pos : Nat, pos < 16 / w ∧
      (lmsRawChecksum msg2 m w / (2 ^ w) ^ pos) % (2 ^ w) <
      (lmsRawChecksum msg1 m w / (2 ^ w) ^ pos) % (2 ^ w) := by
  have h2ge : 2 ≤ 2 ^ w := by
    unfold validLMSW at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide
  have hpow16 : (2 ^ w) ^ (16 / w) = 65536 := by
    unfold validLMSW at hw
    simp only [Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide
  have hbound : ∀ i : Nat, i < m * (8 / w) →
      lmsByteDigit (msg1 (i / (8 / w))) (i % (8 / w)) w ≤
        lmsByteDigit (msg2 (i / (8 / w))) (i % (8 / w)) w ∧
      lmsByteDigit (msg2 (i / (8 / w))) (i % (8 / w)) w ≤ 2 ^ w - 1 := by
    intro i hi
    have hlt := lmsByteDigit_lt (msg2 (i / (8 / w))) (i % (8 / w)) w
    exact ⟨hle i hi, by omega⟩
  have hlt : lmsRawChecksum msg2 m w < lmsRawChecksum msg1 m w := by
    unfold lmsRawChecksum
    exact rawChecksumSum_strict_antitone _ _ (2 ^ w - 1) (m * (8 / w)) hbound hstrict
  have hc1lt : lmsRawChecksum msg1 m w < (2 ^ w) ^ (16 / w) := by
    rw [hpow16]
    exact (lmsRawChecksum_lt_u16 msg1 m w hm hw).2
  exact ⟨hlt, baseB_lt_exists_digit_lt (2 ^ w) h2ge (16 / w)
    (lmsRawChecksum msg1 m w) (lmsRawChecksum msg2 m w) hlt hc1lt⟩

#print axioms Spec.StatefulHBS.lmsRawChecksum_antiforgery

theorem lmsAuthStep_invariants (nodeIdx leaves sib parent : Nat) (isRight : Bool)
    (h : lmsAuthStep nodeIdx leaves = some (sib, parent, isRight)) :
    2 ≤ sib ∧ sib < 2 * leaves ∧ sib ≠ nodeIdx ∧
    sib / 2 = parent ∧ 1 ≤ parent ∧ parent < nodeIdx ∧
    lmsAuthStep sib leaves = some (nodeIdx, parent, !isRight) := by
  unfold lmsAuthStep at h
  split at h
  · rename_i hcond
    rcases hcond with ⟨hl1, hl2, hn1, hn2⟩
    split at h
    · rename_i hodd
      injection h with hpair
      have hs : sib = nodeIdx - 1 := (congrArg Prod.fst hpair).symm
      have hp : parent = nodeIdx / 2 := (congrArg (fun x => x.2.1) hpair).symm
      have hr : isRight = true := (congrArg (fun x => x.2.2) hpair).symm
      subst hs; subst hp; subst hr
      have hbounds : 2 ≤ nodeIdx - 1 ∧ nodeIdx - 1 < 2 * leaves := by omega
      have hne : nodeIdx - 1 ≠ nodeIdx := by omega
      have hdiv : (nodeIdx - 1) / 2 = nodeIdx / 2 := by omega
      have hpar : 1 ≤ nodeIdx / 2 ∧ nodeIdx / 2 < nodeIdx := by omega
      have hinv : lmsAuthStep (nodeIdx - 1) leaves = some (nodeIdx, nodeIdx / 2, false) := by
        unfold lmsAuthStep
        rw [if_pos ⟨hl1, hl2, hbounds.1, hbounds.2⟩]
        have heven : ¬ ((nodeIdx - 1) % 2 = 1) := by omega
        rw [if_neg heven]
        have hadd : nodeIdx - 1 + 1 = nodeIdx := by omega
        rw [hadd, hdiv]
      exact ⟨hbounds.1, hbounds.2, hne, hdiv, hpar.1, hpar.2, hinv⟩
    · rename_i heven
      injection h with hpair
      have hs : sib = nodeIdx + 1 := (congrArg Prod.fst hpair).symm
      have hp : parent = nodeIdx / 2 := (congrArg (fun x => x.2.1) hpair).symm
      have hr : isRight = false := (congrArg (fun x => x.2.2) hpair).symm
      subst hs; subst hp; subst hr
      have hbounds : 2 ≤ nodeIdx + 1 ∧ nodeIdx + 1 < 2 * leaves := by omega
      have hne : nodeIdx + 1 ≠ nodeIdx := by omega
      have hdiv : (nodeIdx + 1) / 2 = nodeIdx / 2 := by omega
      have hpar : 1 ≤ nodeIdx / 2 ∧ nodeIdx / 2 < nodeIdx := by omega
      have hinv : lmsAuthStep (nodeIdx + 1) leaves = some (nodeIdx, nodeIdx / 2, true) := by
        unfold lmsAuthStep
        rw [if_pos ⟨hl1, hl2, hbounds.1, hbounds.2⟩]
        have hodd : (nodeIdx + 1) % 2 = 1 := by omega
        rw [if_pos hodd]
        have hsub : nodeIdx + 1 - 1 = nodeIdx := by omega
        rw [hsub, hdiv]
      exact ⟨hbounds.1, hbounds.2, hne, hdiv, hpar.1, hpar.2, hinv⟩
  · cases h

#print axioms Spec.StatefulHBS.lmsAuthStep_invariants

theorem lmsTreeBufferBytes_safe_i32 (h m leaves totalBytes : Nat)
    (hs : lmsTreeBufferBytes h m = some (leaves, totalBytes)) :
    1 ≤ h ∧ h ≤ 25 ∧ validLMSHashM m = true ∧
    leaves = 2 ^ h ∧ 2 ≤ leaves ∧ leaves ≤ 33554432 ∧
    totalBytes = 2 * leaves * m ∧ totalBytes ≤ 2147483647 := by
  unfold lmsTreeBufferBytes at hs
  split at hs
  · rename_i hcond
    rcases hcond with ⟨hh1, hh2, hm⟩
    dsimp only at hs
    split at hs
    · cases hs
    · rename_i hcap
      injection hs with hpair
      have hl : leaves = 2 ^ h := (congrArg Prod.fst hpair).symm
      have ht : totalBytes = 2 * 2 ^ h * m := (congrArg Prod.snd hpair).symm
      subst hl; subst ht
      have h2ge : 2 ≤ 2 ^ h := by
        have h1 : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh1
        exact h1
      have h2le : 2 ^ h ≤ 33554432 := by
        have h1 : 2 ^ h ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) hh2
        exact Nat.le_trans h1 (by decide)
      have htot : 2 * 2 ^ h * m ≤ 2147483647 := by
        unfold validLMSHashM at hm
        simp only [Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with rfl | rfl
        · omega
        · have hle32 : 2 ^ h ≤ 33554431 := by
            by_cases hgt : 33554431 < 2 ^ h
            · exact absurd ⟨rfl, hgt⟩ hcap
            · omega
          omega
      exact ⟨hh1, hh2, hm, rfl, h2ge, h2le, rfl, htot⟩
  · cases hs

#print axioms Spec.StatefulHBS.lmsTreeBufferBytes_safe_i32

theorem lmsHSSLevelBounds_invariants (d : LMSDimsSpec) (level sigLo sigHi pkLo pkHi : Nat)
    (hb : lmsHSSLevelBounds d level = some (sigLo, sigHi, pkLo, pkHi)) :
    ∃ pkSize singlePK singleSig fullSig : Nat,
      lmsSizes d = some (pkSize, singlePK, singleSig, fullSig) ∧
      4 ≤ sigLo ∧ sigLo < sigHi ∧ sigHi = pkLo ∧ pkLo < pkHi ∧
      pkHi + singleSig ≤ fullSig := by
  unfold lmsHSSLevelBounds at hb
  split at hb
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hd, hlv⟩, hlt⟩
    injection hb with hpair
    have h1 : sigLo = 4 + level * (lmsSingleSigSize d.m d.h d.p + lmsSinglePKSize d.m) :=
      (congrArg Prod.fst hpair).symm
    have h2 : sigHi = sigLo + lmsSingleSigSize d.m d.h d.p := by
      rw [h1]; exact (congrArg (fun x => x.2.1) hpair).symm
    have h3 : pkLo = sigHi := by
      rw [h2, h1]; exact (congrArg (fun x => x.2.2.1) hpair).symm
    have h4 : pkHi = pkLo + lmsSinglePKSize d.m := by
      rw [h3, h2, h1]; exact (congrArg (fun x => x.2.2.2) hpair).symm
    have hne1 : (d.levels == 1) = false := beq_false_of_ne (by omega)
    have hsz : lmsSizes d = some (4 + lmsSinglePKSize d.m, lmsSinglePKSize d.m,
        lmsSingleSigSize d.m d.h d.p,
        4 + (d.levels - 1) * (lmsSingleSigSize d.m d.h d.p + lmsSinglePKSize d.m) +
          lmsSingleSigSize d.m d.h d.p) := by
      unfold lmsSizes
      rw [if_pos hd, if_neg (by rw [hne1]; decide)]
    refine ⟨4 + lmsSinglePKSize d.m, lmsSinglePKSize d.m, lmsSingleSigSize d.m d.h d.p,
      4 + (d.levels - 1) * (lmsSingleSigSize d.m d.h d.p + lmsSinglePKSize d.m) +
        lmsSingleSigSize d.m d.h d.p, hsz, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [h2]; unfold lmsSingleSigSize; omega
    · exact h3.symm
    · rw [h4]; unfold lmsSinglePKSize; omega
    · have hmul : (level + 1) * (lmsSingleSigSize d.m d.h d.p + lmsSinglePKSize d.m) ≤
          (d.levels - 1) * (lmsSingleSigSize d.m d.h d.p + lmsSinglePKSize d.m) :=
        Nat.mul_le_mul (by omega) (Nat.le_refl _)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  · cases hb

#print axioms Spec.StatefulHBS.lmsHSSLevelBounds_invariants

theorem lmsSingleTreeSigLayout_invariants (d : LMSDimsSpec) (sigLen pkLen q leaves : Nat)
    (cOff otsOff otsEnd lmsTypeOff authOff authEnd : Nat)
    (h : lmsSingleTreeSigLayout d sigLen pkLen q leaves =
      some (cOff, otsOff, otsEnd, lmsTypeOff, authOff, authEnd)) :
    cOff = 8 ∧ cOff < otsOff ∧ otsOff < otsEnd ∧ otsEnd = lmsTypeOff ∧
    lmsTypeOff + 4 = authOff ∧ authOff < authEnd ∧ authEnd = sigLen := by
  unfold lmsSingleTreeSigLayout at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨⟨hd, _⟩, _⟩, _⟩
    dsimp only at h
    split at h
    · rename_i h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      unfold validLMSDims at hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      have hmPos : 0 < d.m := by
        have hm := hd.1.1.1.1.1.1.1.1.1.1.1
        unfold validLMSHashM at hm
        simp only [Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with hm24 | hm32 <;> omega
      have hhPos : 1 ≤ d.h := hd.1.1.1.1.1.1.1.1.1.1.2
      have hpPos : 1 ≤ d.p := hd.1.1.2
      injection h with hpair
      have hc : cOff = 8 := (congrArg Prod.fst hpair).symm
      have ho1 : otsOff = 8 + d.m := (congrArg (fun x => x.2.1) hpair).symm
      have ho2 : otsEnd = 8 + d.m + d.p * d.m := (congrArg (fun x => x.2.2.1) hpair).symm
      have hlt : lmsTypeOff = 8 + d.m + d.p * d.m := (congrArg (fun x => x.2.2.2.1) hpair).symm
      have ha1 : authOff = 8 + d.m + d.p * d.m + 4 := (congrArg (fun x => x.2.2.2.2.1) hpair).symm
      have ha2 : authEnd = 8 + d.m + d.p * d.m + 4 + d.h * d.m :=
        (congrArg (fun x => x.2.2.2.2.2) hpair).symm
      have hpm : 0 < d.p * d.m := Nat.mul_pos (by omega) hmPos
      have hhm : 0 < d.h * d.m := Nat.mul_pos (by omega) hmPos
      have hsig := h2.2
      unfold lmsSingleSigSize at hsig
      refine ⟨hc, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · cases h
  · cases h

#print axioms Spec.StatefulHBS.lmsSingleTreeSigLayout_invariants

theorem lmsNodeSliceBounds_disjoint (nodeLen idx1 idx2 m lo1 hi1 lo2 hi2 : Nat)
    (h1 : lmsNodeSliceBounds nodeLen idx1 m = some (lo1, hi1))
    (h2 : lmsNodeSliceBounds nodeLen idx2 m = some (lo2, hi2))
    (hne : idx1 ≠ idx2) :
    hi1 ≤ nodeLen ∧ hi2 ≤ nodeLen ∧ (hi1 ≤ lo2 ∨ hi2 ≤ lo1) := by
  unfold lmsNodeSliceBounds at h1 h2
  split at h1
  · rename_i hc1
    split at h2
    · rename_i hc2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
      have hmPos : 0 < m := by
        have hm := hc1.1.1
        unfold validLMSHashM at hm
        simp only [Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with rfl | rfl <;> decide
      injection h1 with hp1
      injection h2 with hp2
      have hlo1 : lo1 = idx1 * m := (congrArg Prod.fst hp1).symm
      have hhi1 : hi1 = idx1 * m + m := (congrArg Prod.snd hp1).symm
      have hlo2 : lo2 = idx2 * m := (congrArg Prod.fst hp2).symm
      have hhi2 : hi2 = idx2 * m + m := (congrArg Prod.snd hp2).symm
      have hdm := Nat.div_add_mod (nodeLen - m) m
      have hbd1 : idx1 * m ≤ nodeLen - m := by
        have hmul := Nat.mul_le_mul hc1.2 (Nat.le_refl m)
        rw [Nat.mul_comm m ((nodeLen - m) / m)] at hdm
        omega
      have hbd2 : idx2 * m ≤ nodeLen - m := by
        have hmul := Nat.mul_le_mul hc2.2 (Nat.le_refl m)
        rw [Nat.mul_comm m ((nodeLen - m) / m)] at hdm
        omega
      refine ⟨by omega, by omega, ?_⟩
      by_cases hlt : idx1 < idx2
      · left
        have hmul := Nat.mul_le_mul (show idx1 + 1 ≤ idx2 by omega) (Nat.le_refl m)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · right
        have hmul := Nat.mul_le_mul (show idx2 + 1 ≤ idx1 by omega) (Nat.le_refl m)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
    · cases h2
  · cases h1

#print axioms Spec.StatefulHBS.lmsNodeSliceBounds_disjoint

-- =============================================================================
-- 2. RFC 8391 XMSS / XMSS^MT Independent Specification
-- =============================================================================

/-- RFC 8391 parameter dimensions for XMSS and XMSS^MT (SHA2/SHAKE with n = 32, w = 16). -/
structure XMSSDimsSpec where
  oid : Nat
  isMT : Bool
  n : Nat
  w : Nat
  otsLen : Nat
  fullH : Nat
  layers : Nat
  treeH : Nat
  idxBytes : Nat
  deriving Repr, DecidableEq

def validXMSSBaseDims (d : XMSSDimsSpec) : Bool :=
  decide (0 < d.oid) && (d.n == 32) && (d.w == 16) && (d.otsLen == 67)

def validXMSSTreeDims (d : XMSSDimsSpec) : Bool :=
  decide (1 ≤ d.treeH) && decide (d.treeH ≤ 20) &&
  decide (1 ≤ d.layers) && decide (d.layers ≤ 12) &&
  (d.fullH == d.treeH * d.layers) && decide (d.fullH ≤ 60)

def validXMSSDims (d : XMSSDimsSpec) : Bool :=
  validXMSSBaseDims d && validXMSSTreeDims d &&
  decide (1 ≤ d.idxBytes) && decide (d.idxBytes ≤ 8) &&
  (((!d.isMT) && (d.layers == 1)) || (d.isMT && decide (2 ≤ d.layers)))

/-- RFC 8391 `(pkSize, otsBytes, authBytes, layerBytes, sigSize)`. -/
def xmssSizes (d : XMSSDimsSpec) : Option (Nat × Nat × Nat × Nat × Nat) :=
  if validXMSSDims d then
    let pkSize := 4 + 2 * d.n
    let otsBytes := d.otsLen * d.n
    let authBytes := d.treeH * d.n
    let layerBytes := otsBytes + authBytes
    let sigSize := d.idxBytes + d.n + d.layers * layerBytes
    some (pkSize, otsBytes, authBytes, layerBytes, sigSize)
  else
    none

/-- RFC 8391 per-layer signature bounds `(otsLo, otsHi, authLo, authHi)`. -/
def xmssLayerSliceBounds (d : XMSSDimsSpec) (layer : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if validXMSSDims d && decide (layer < d.layers) then
    let otsBytes := d.otsLen * d.n
    let authBytes := d.treeH * d.n
    let layerBytes := otsBytes + authBytes
    let base := d.idxBytes + d.n
    let otsLo := base + layer * layerBytes
    let otsHi := otsLo + otsBytes
    let authLo := otsHi
    let authHi := authLo + authBytes
    some (otsLo, otsHi, authLo, authHi)
  else
    none

/-- RFC 8391 Section 2.6 `base_w` message nibble `k < 64` for `w = 16`, 32-byte digest. -/
def xmssMsgDigit (msg : Nat → Nat) (k : Nat) : Nat :=
  let v := msg (k / 2) % 256
  if k % 2 = 0 then v / 16 else v % 16

/-- RFC 8391 WOTS+ raw checksum `sum_{i=0}^{63} (15 - msgDigit(i))`. -/
def xmssRawChecksum (msg : Nat → Nat) : Nat :=
  rawChecksumSum (xmssMsgDigit msg) 15 64

/-- RFC 8391 WOTS+ full 67-digit base-16 chain length vector (64 message + 3 checksum digits). -/
def xmssBaseW16Digit (msg : Nat → Nat) (k : Nat) : Nat :=
  if k < 64 then
    xmssMsgDigit msg k
  else if k = 64 then
    xmssRawChecksum msg / 256
  else if k = 65 then
    (xmssRawChecksum msg / 16) % 16
  else if k = 66 then
    xmssRawChecksum msg % 16
  else
    0

/-- RFC 8391 WOTS+ chain span validation `start + steps <= 15`. -/
def xmssWOTSChainSpan (start steps : Nat) : Option Nat :=
  if start + steps ≤ 15 then some (start + steps) else none

/-- RFC 8391 WOTS+ verification span `(digit, 15 - digit)` for `digit <= 15`. -/
def xmssWOTSVerifySpan (digit : Nat) : Option (Nat × Nat) :=
  if digit ≤ 15 then some (digit, 15 - digit) else none

/-- RFC 8391 Section 4.1.5 L-tree compression step for `2 <= lLen <= 67`. -/
def xmssLTreeStep (lLen : Nat) : Option (Nat × Bool × Nat) :=
  if 2 ≤ lLen ∧ lLen ≤ 67 then
    let pairs := lLen / 2
    let hasOdd := lLen % 2 == 1
    let nextLen := if hasOdd then pairs + 1 else pairs
    some (pairs, hasOdd, nextLen)
  else
    none

/-- RFC 8391 subtree leaf and total node count `(2^treeH, 2 * 2^treeH)` for `1 <= treeH <= 20`. -/
def xmssSubtreeNodeCount (treeH : Nat) : Option (Nat × Nat) :=
  if 1 ≤ treeH ∧ treeH ≤ 20 then
    let leaves := 2 ^ treeH
    some (leaves, 2 * leaves)
  else
    none

/-- RFC 8391 1-indexed binary heap parent/children step. -/
def xmssSubtreeParent (levelSize idx totalNodes : Nat) : Option (Nat × Nat × Nat) :=
  if 1 ≤ levelSize ∧ idx < levelSize ∧ 4 * levelSize ≤ totalNodes then
    let parent := levelSize + idx
    some (parent, 2 * parent, 2 * parent + 1)
  else
    none

/-- RFC 8391 authentication-path sibling/parent step. -/
def xmssAuthSibling (nodeIdx totalNodes : Nat) : Option (Nat × Nat × Bool) :=
  if 4 ≤ totalNodes ∧ totalNodes % 2 = 0 ∧ 2 ≤ nodeIdx ∧ nodeIdx < totalNodes then
    let parent := nodeIdx / 2
    if nodeIdx % 2 = 1 then
      some (nodeIdx - 1, parent, true)
    else
      some (nodeIdx + 1, parent, false)
  else
    none

/-- RFC 8391 Section 4.2.4 multi-tree coordinate decomposition
    `(leafIdx, nextTreeIdx) = (curTreeIdx mod 2^treeH, curTreeIdx / 2^treeH)`. -/
def xmssStepTreeCoord (curTreeIdx treeH : Nat) : Option (Nat × Nat) :=
  if 1 ≤ treeH ∧ treeH ≤ 20 then
    some (curTreeIdx % 2 ^ treeH, curTreeIdx / 2 ^ treeH)
  else
    none

/-- RFC 8391 public key header validation: 68 bytes starting with big-endian `expectedOID`. -/
def xmssValidatePKHeader (enc : Nat → Nat) (encLen expectedOID : Nat) : Bool :=
  (encLen == 68) && (decodeBEBytes enc 4 == expectedOID)

/-- RFC 8391 signature prefix validation and decoding (`idx || r` before layer payloads). -/
def xmssDecodeSigPrefix (sig : Nat → Nat) (sigLen : Nat) (d : XMSSDimsSpec) (maxSigs : Nat) :
    Option ((Nat → Nat) × Nat × Nat) :=
  match xmssSizes d with
  | none => none
  | some (_, _, _, _, expectedSigSize) =>
    if maxSigs = 0 ∨ sigLen ≠ expectedSigSize then
      none
    else
      let parsed := decodeBEBytes sig d.idxBytes
      if maxSigs ≤ parsed then
        none
      else
        some (fun i => if i < 32 then sig (d.idxBytes + i) else 0, parsed, d.idxBytes + d.n)

theorem xmssDecodeSigPrefix_roundtrip (d : XMSSDimsSpec) (idx maxSigs : Nat) (r : Nat → Nat)
    (hd : validXMSSDims d = true) (hidx : idx < maxSigs) (hfit : idx < 256 ^ d.idxBytes) :
    let sigBuf : Nat → Nat := fun i =>
      if i < d.idxBytes then encodeBEByte idx d.idxBytes i
      else if i < d.idxBytes + 32 then r (i - d.idxBytes)
      else 0
    ∃ pkSize otsBytes authBytes layerBytes sigSize : Nat,
      xmssSizes d = some (pkSize, otsBytes, authBytes, layerBytes, sigSize) ∧
      ∃ rOut : Nat → Nat,
        xmssDecodeSigPrefix sigBuf sigSize d maxSigs = some (rOut, idx, d.idxBytes + 32) ∧
        ∀ i : Nat, i < 32 → rOut i = r i := by
  dsimp only
  have hn : d.n = 32 := by
    unfold validXMSSDims validXMSSBaseDims at hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact hd.1.1.1.1.1.1.2
  have hsz : xmssSizes d = some (4 + 2 * d.n, d.otsLen * d.n, d.treeH * d.n,
      d.otsLen * d.n + d.treeH * d.n,
      d.idxBytes + d.n + d.layers * (d.otsLen * d.n + d.treeH * d.n)) := by
    unfold xmssSizes
    rw [if_pos hd]
  let sigSize := d.idxBytes + d.n + d.layers * (d.otsLen * d.n + d.treeH * d.n)
  refine ⟨4 + 2 * d.n, d.otsLen * d.n, d.treeH * d.n, d.otsLen * d.n + d.treeH * d.n, sigSize, hsz, ?_⟩
  let sigBuf : Nat → Nat := fun i =>
    if i < d.idxBytes then encodeBEByte idx d.idxBytes i
    else if i < d.idxBytes + 32 then r (i - d.idxBytes)
    else 0
  have hdec : decodeBEBytes sigBuf d.idxBytes = idx := by
    have hcongr : decodeBEBytes sigBuf d.idxBytes = decodeBEBytes (encodeBEByte idx d.idxBytes) d.idxBytes := by
      apply decodeBEBytes_congr
      intro i hi
      dsimp only [sigBuf]
      rw [if_pos hi]
    rw [hcongr]
    exact decodeBEBytes_encodeBEByte idx d.idxBytes hfit
  refine ⟨fun i => if i < 32 then sigBuf (d.idxBytes + i) else 0, ?_, ?_⟩
  · unfold xmssDecodeSigPrefix
    rw [hsz]
    dsimp only
    have hnot1 : ¬ (maxSigs = 0 ∨ sigSize ≠ sigSize) := by omega
    change (if maxSigs = 0 ∨ sigSize ≠ sigSize then none else _) = _
    rw [if_neg hnot1]
    change (if maxSigs ≤ decodeBEBytes sigBuf d.idxBytes then none else _) = _
    rw [hdec]
    have hnot2 : ¬ (maxSigs ≤ idx) := by omega
    rw [if_neg hnot2, hn]
  · intro i hi
    dsimp only [sigBuf]
    rw [if_pos hi]
    have h1 : ¬ (d.idxBytes + i < d.idxBytes) := by omega
    have h2 : d.idxBytes + i < d.idxBytes + 32 := by omega
    have hsub : d.idxBytes + i - d.idxBytes = i := by omega
    rw [if_neg h1, if_pos h2, hsub]

#print axioms Spec.StatefulHBS.xmssDecodeSigPrefix_roundtrip

theorem xmssRawChecksum_le_960 (msg : Nat → Nat) :
    xmssRawChecksum msg ≤ 960 := by
  unfold xmssRawChecksum
  have h := rawChecksumSum_le_max (xmssMsgDigit msg) 15 64
  omega

#print axioms Spec.StatefulHBS.xmssRawChecksum_le_960

theorem xmssBaseW16_bounds_and_checksum_exact (msg : Nat → Nat) :
    xmssBaseW16Digit msg 64 * 256 + xmssBaseW16Digit msg 65 * 16 + xmssBaseW16Digit msg 66 =
      xmssRawChecksum msg ∧
    xmssBaseW16Digit msg 64 ≤ 3 ∧
    ∀ k : Nat, k < 67 → xmssBaseW16Digit msg k ≤ 15 := by
  have h960 := xmssRawChecksum_le_960 msg
  have hc0 : xmssBaseW16Digit msg 64 = xmssRawChecksum msg / 256 := rfl
  have hc1 : xmssBaseW16Digit msg 65 = (xmssRawChecksum msg / 16) % 16 := rfl
  have hc2 : xmssBaseW16Digit msg 66 = xmssRawChecksum msg % 16 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc0, hc1, hc2]
    omega
  · rw [hc0]
    omega
  · intro k hk
    unfold xmssBaseW16Digit
    by_cases h64 : k < 64
    · rw [if_pos h64]
      unfold xmssMsgDigit
      dsimp only
      have hmod : msg (k / 2) % 256 < 256 := Nat.mod_lt _ (by decide)
      split <;> omega
    · rw [if_neg h64]
      by_cases he64 : k = 64
      · rw [if_pos he64]; omega
      · rw [if_neg he64]
        by_cases he65 : k = 65
        · rw [if_pos he65]; omega
        · rw [if_neg he65]
          by_cases he66 : k = 66
          · rw [if_pos he66]; omega
          · omega

#print axioms Spec.StatefulHBS.xmssBaseW16_bounds_and_checksum_exact

/-- RFC 8391 WOTS+ anti-forgery theorem: advancing at least one message nibble without
    decreasing any other strictly lowers the checksum and therefore strictly lowers at
    least one of the 3 checksum chain lengths at positions 64, 65, or 66. -/
theorem xmssBaseW16_antiforgery (m1 m2 : Nat → Nat)
    (hle : ∀ i : Nat, i < 64 → xmssMsgDigit m1 i ≤ xmssMsgDigit m2 i)
    (hstrict : ∃ j : Nat, j < 64 ∧ xmssMsgDigit m1 j < xmssMsgDigit m2 j) :
    xmssRawChecksum m2 < xmssRawChecksum m1 ∧
    ∃ k : Nat, (k = 64 ∨ k = 65 ∨ k = 66) ∧
      xmssBaseW16Digit m2 k < xmssBaseW16Digit m1 k := by
  have hbound : ∀ i : Nat, i < 64 → xmssMsgDigit m1 i ≤ xmssMsgDigit m2 i ∧ xmssMsgDigit m2 i ≤ 15 := by
    intro i hi
    refine ⟨hle i hi, ?_⟩
    unfold xmssMsgDigit
    dsimp only
    have hmod : m2 (i / 2) % 256 < 256 := Nat.mod_lt _ (by decide)
    split <;> omega
  have hlt : xmssRawChecksum m2 < xmssRawChecksum m1 :=
    rawChecksumSum_strict_antitone (xmssMsgDigit m1) (xmssMsgDigit m2) 15 64 hbound hstrict
  have h1lt : xmssRawChecksum m1 < 16 ^ 3 := by
    have h960 := xmssRawChecksum_le_960 m1
    omega
  have ⟨pos, hposLt, hdig⟩ := baseB_lt_exists_digit_lt 16 (by decide) 3
    (xmssRawChecksum m1) (xmssRawChecksum m2) hlt h1lt
  refine ⟨hlt, ?_⟩
  match pos, hposLt with
  | 0, _ =>
    refine ⟨66, Or.inr (Or.inr rfl), ?_⟩
    simpa only [xmssBaseW16Digit, Nat.pow_zero, Nat.div_one] using hdig
  | 1, _ =>
    refine ⟨65, Or.inr (Or.inl rfl), ?_⟩
    simpa only [xmssBaseW16Digit, Nat.pow_one] using hdig
  | 2, _ =>
    refine ⟨64, Or.inl rfl, ?_⟩
    have h960_1 := xmssRawChecksum_le_960 m1
    have h960_2 := xmssRawChecksum_le_960 m2
    have h16_2 : (16 : Nat) ^ 2 = 256 := rfl
    rw [h16_2] at hdig
    have hm1 : (xmssRawChecksum m1 / 256) % 16 = xmssRawChecksum m1 / 256 :=
      Nat.mod_eq_of_lt (by omega)
    have hm2 : (xmssRawChecksum m2 / 256) % 16 = xmssRawChecksum m2 / 256 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hdig
    exact hdig

#print axioms Spec.StatefulHBS.xmssBaseW16_antiforgery

theorem xmssWOTSVerifySpan_endpoint (digit start steps : Nat)
    (h : xmssWOTSVerifySpan digit = some (start, steps)) :
    start = digit ∧ start + steps = 15 ∧ xmssWOTSChainSpan start steps = some 15 := by
  unfold xmssWOTSVerifySpan at h
  split at h
  · rename_i hd
    injection h with hpair
    have hs : start = digit := (congrArg Prod.fst hpair).symm
    have ht : steps = 15 - digit := (congrArg Prod.snd hpair).symm
    have hsum : start + steps = 15 := by omega
    refine ⟨hs, hsum, ?_⟩
    unfold xmssWOTSChainSpan
    rw [hsum]
    decide
  · cases h

#print axioms Spec.StatefulHBS.xmssWOTSVerifySpan_endpoint

theorem xmssLTreeStep_decreases (lLen pairs nextLen : Nat) (hasOdd : Bool)
    (h : xmssLTreeStep lLen = some (pairs, hasOdd, nextLen)) :
    1 ≤ nextLen ∧ nextLen < lLen ∧
    2 * pairs + (if hasOdd then 1 else 0) = lLen := by
  unfold xmssLTreeStep at h
  split at h
  · rename_i hc
    dsimp only at h
    injection h with hpair
    have hp : pairs = lLen / 2 := (congrArg Prod.fst hpair).symm
    have ho : hasOdd = (lLen % 2 == 1) := (congrArg (fun x => x.2.1) hpair).symm
    have hn : nextLen = (if (lLen % 2 == 1) then lLen / 2 + 1 else lLen / 2) :=
      (congrArg (fun x => x.2.2) hpair).symm
    subst hp; subst ho; subst hn
    by_cases hodd : lLen % 2 = 1
    · have hbeq : (lLen % 2 == 1) = true := beq_iff_eq.mpr hodd
      rw [hbeq]
      simp only [↓reduceIte]
      omega
    · have hbeq : (lLen % 2 == 1) = false := beq_false_of_ne hodd
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · cases h

#print axioms Spec.StatefulHBS.xmssLTreeStep_decreases

theorem xmssSubtreeParent_invariants (levelSize idx totalNodes parent left right : Nat)
    (h : xmssSubtreeParent levelSize idx totalNodes = some (parent, left, right)) :
    1 ≤ parent ∧ left < right ∧ right < totalNodes ∧
    left / 2 = parent ∧ right / 2 = parent := by
  unfold xmssSubtreeParent at h
  split at h
  · rename_i hc
    dsimp only at h
    injection h with hpair
    have hp : parent = levelSize + idx := (congrArg Prod.fst hpair).symm
    have hl : left = 2 * (levelSize + idx) := (congrArg (fun x => x.2.1) hpair).symm
    have hr : right = 2 * (levelSize + idx) + 1 := (congrArg (fun x => x.2.2) hpair).symm
    omega
  · cases h

#print axioms Spec.StatefulHBS.xmssSubtreeParent_invariants

theorem xmssAuthSibling_involution (nodeIdx totalNodes sib parent : Nat) (isRight : Bool)
    (h : xmssAuthSibling nodeIdx totalNodes = some (sib, parent, isRight)) :
    2 ≤ sib ∧ sib < totalNodes ∧ sib ≠ nodeIdx ∧
    sib / 2 = parent ∧ 1 ≤ parent ∧ parent < nodeIdx ∧
    xmssAuthSibling sib totalNodes = some (nodeIdx, parent, !isRight) := by
  unfold xmssAuthSibling at h
  split at h
  · rename_i hc
    rcases hc with ⟨ht1, ht2, hn1, hn2⟩
    split at h
    · rename_i hodd
      injection h with hpair
      have hs : sib = nodeIdx - 1 := (congrArg Prod.fst hpair).symm
      have hp : parent = nodeIdx / 2 := (congrArg (fun x => x.2.1) hpair).symm
      have hr : isRight = true := (congrArg (fun x => x.2.2) hpair).symm
      subst hs; subst hp; subst hr
      have hb : 2 ≤ nodeIdx - 1 ∧ nodeIdx - 1 < totalNodes := by omega
      have hdiv : (nodeIdx - 1) / 2 = nodeIdx / 2 := by omega
      have hinv : xmssAuthSibling (nodeIdx - 1) totalNodes = some (nodeIdx, nodeIdx / 2, false) := by
        unfold xmssAuthSibling
        rw [if_pos ⟨ht1, ht2, hb.1, hb.2⟩]
        have hev : ¬ ((nodeIdx - 1) % 2 = 1) := by omega
        rw [if_neg hev]
        have hadd : nodeIdx - 1 + 1 = nodeIdx := by omega
        rw [hadd, hdiv]
      exact ⟨hb.1, hb.2, by omega, hdiv, by omega, by omega, hinv⟩
    · rename_i hev
      injection h with hpair
      have hs : sib = nodeIdx + 1 := (congrArg Prod.fst hpair).symm
      have hp : parent = nodeIdx / 2 := (congrArg (fun x => x.2.1) hpair).symm
      have hr : isRight = false := (congrArg (fun x => x.2.2) hpair).symm
      subst hs; subst hp; subst hr
      have hb : 2 ≤ nodeIdx + 1 ∧ nodeIdx + 1 < totalNodes := by omega
      have hdiv : (nodeIdx + 1) / 2 = nodeIdx / 2 := by omega
      have hinv : xmssAuthSibling (nodeIdx + 1) totalNodes = some (nodeIdx, nodeIdx / 2, true) := by
        unfold xmssAuthSibling
        rw [if_pos ⟨ht1, ht2, hb.1, hb.2⟩]
        have hodd : (nodeIdx + 1) % 2 = 1 := by omega
        rw [if_pos hodd]
        have hsub : nodeIdx + 1 - 1 = nodeIdx := by omega
        rw [hsub, hdiv]
      exact ⟨hb.1, hb.2, by omega, hdiv, by omega, by omega, hinv⟩
  · cases h

#print axioms Spec.StatefulHBS.xmssAuthSibling_involution

theorem xmssStepTreeCoord_recombine (curTreeIdx treeH leafIdx nextTreeIdx : Nat)
    (h : xmssStepTreeCoord curTreeIdx treeH = some (leafIdx, nextTreeIdx)) :
    1 ≤ treeH ∧ treeH ≤ 20 ∧
    leafIdx < 2 ^ treeH ∧
    nextTreeIdx * 2 ^ treeH + leafIdx = curTreeIdx := by
  unfold xmssStepTreeCoord at h
  split at h
  · rename_i hc
    injection h with hpair
    have hl : leafIdx = curTreeIdx % 2 ^ treeH := (congrArg Prod.fst hpair).symm
    have hn : nextTreeIdx = curTreeIdx / 2 ^ treeH := (congrArg Prod.snd hpair).symm
    subst hl; subst hn
    have hpos : 0 < 2 ^ treeH := pow_pos_of_pos 2 (by decide) treeH
    have hlt : curTreeIdx % 2 ^ treeH < 2 ^ treeH := Nat.mod_lt curTreeIdx hpos
    have hdm := Nat.div_add_mod curTreeIdx (2 ^ treeH)
    rw [Nat.mul_comm] at hdm
    exact ⟨hc.1, hc.2, hlt, hdm⟩
  · cases h

#print axioms Spec.StatefulHBS.xmssStepTreeCoord_recombine

theorem xmssLayerSliceBounds_invariants (d : XMSSDimsSpec) (layer otsLo otsHi authLo authHi : Nat)
    (h : xmssLayerSliceBounds d layer = some (otsLo, otsHi, authLo, authHi)) :
    ∃ pkSize otsBytes authBytes layerBytes sigSize : Nat,
      xmssSizes d = some (pkSize, otsBytes, authBytes, layerBytes, sigSize) ∧
      pkSize = 68 ∧
      d.idxBytes + d.n ≤ otsLo ∧ otsLo < otsHi ∧ otsHi = authLo ∧
      authLo < authHi ∧ authHi ≤ sigSize := by
  unfold xmssLayerSliceBounds at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hd, hlt⟩
    injection h with hpair
    have h1 : otsLo = d.idxBytes + d.n + layer * (d.otsLen * d.n + d.treeH * d.n) :=
      (congrArg Prod.fst hpair).symm
    have h2 : otsHi = otsLo + d.otsLen * d.n := by
      rw [h1]; exact (congrArg (fun x => x.2.1) hpair).symm
    have h3 : authLo = otsHi := by
      rw [h2, h1]; exact (congrArg (fun x => x.2.2.1) hpair).symm
    have h4 : authHi = authLo + d.treeH * d.n := by
      rw [h3, h2, h1]; exact (congrArg (fun x => x.2.2.2) hpair).symm
    have hsz : xmssSizes d = some (4 + 2 * d.n, d.otsLen * d.n, d.treeH * d.n,
        d.otsLen * d.n + d.treeH * d.n,
        d.idxBytes + d.n + d.layers * (d.otsLen * d.n + d.treeH * d.n)) := by
      unfold xmssSizes
      rw [if_pos hd]
    unfold validXMSSDims validXMSSBaseDims validXMSSTreeDims at hd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    have hn : d.n = 32 := hd.1.1.1.1.1.1.2
    have hots : d.otsLen = 67 := hd.1.1.1.1.2
    have hth : 1 ≤ d.treeH := hd.1.1.1.2.1.1.1.1.1
    refine ⟨4 + 2 * d.n, d.otsLen * d.n, d.treeH * d.n, d.otsLen * d.n + d.treeH * d.n,
      d.idxBytes + d.n + d.layers * (d.otsLen * d.n + d.treeH * d.n), hsz, by omega,
      by omega, ?_, h3.symm, ?_, ?_⟩
    · rw [h2, hn, hots]; omega
    · have hpos : 0 < d.treeH * d.n := Nat.mul_pos (by omega) (by omega)
      omega
    · have hmul : (layer + 1) * (d.otsLen * d.n + d.treeH * d.n) ≤
          d.layers * (d.otsLen * d.n + d.treeH * d.n) :=
        Nat.mul_le_mul (by omega) (Nat.le_refl _)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  · cases h

#print axioms Spec.StatefulHBS.xmssLayerSliceBounds_invariants

-- =============================================================================
-- 3. Stateful Key Range Lease, Monotonic Reservation, Splitting & Blob Header
-- =============================================================================

def u64MaxNat : Nat := 18446744073709551615

/-- Abstract monotonic index range and lease state for one-time signature safety. -/
structure RangeStateSpec where
  nextIndex : Nat
  maxIndex : Nat
  leaseEpoch : Nat
  leaseLo : Nat
  leaseHi : Nat
  hasLease : Bool
  initialized : Bool
  deriving Repr, DecidableEq

def emptyRangeState : RangeStateSpec :=
  { nextIndex := 0, maxIndex := 0, leaseEpoch := 0, leaseLo := 0, leaseHi := 0,
    hasLease := false, initialized := false }

def validRangeState (st : RangeStateSpec) : Bool :=
  !st.initialized || decide (st.nextIndex ≤ st.maxIndex)

def remainingCapacity (st : RangeStateSpec) : Nat :=
  st.maxIndex - st.nextIndex

def initRangeState (startIndex maxIndex : Nat) : RangeStateSpec × Bool :=
  if maxIndex < startIndex then
    (emptyRangeState, false)
  else
    ({ nextIndex := startIndex, maxIndex := maxIndex, leaseEpoch := 0,
       leaseLo := 0, leaseHi := 0, hasLease := false, initialized := true }, true)

def currentRangeState (st : RangeStateSpec) : Nat × Nat × Bool :=
  if !st.initialized then
    (0, 0, false)
  else
    (st.nextIndex, st.maxIndex, true)

def leaseMatches (st : RangeStateSpec) (reqLo reqHi : Nat) : Bool :=
  st.initialized && st.hasLease && (st.leaseLo == reqLo) && (st.leaseHi == reqHi)

def acquireLeaseState (st : RangeStateSpec) (newLo newHi : Nat) :
    RangeStateSpec × Nat × Bool :=
  if !st.initialized then
    (st, 0, false)
  else if u64MaxNat ≤ st.leaseEpoch then
    (st, 0, false)
  else
    let nextEpoch := st.leaseEpoch + 1
    ({ st with leaseEpoch := nextEpoch, leaseLo := newLo, leaseHi := newHi, hasLease := true },
     nextEpoch, true)

def reserveRangeState (st : RangeStateSpec) (reqLo reqHi count : Nat) :
    RangeStateSpec × Nat × Nat × Bool :=
  if !leaseMatches st reqLo reqHi then
    (st, 0, 0, false)
  else if count = 0 ∨ st.maxIndex < st.nextIndex ∨ st.maxIndex - st.nextIndex < count then
    (st, 0, 0, false)
  else
    ({ st with nextIndex := st.nextIndex + count }, st.nextIndex, st.leaseEpoch, true)

def splitRangeState (parent : RangeStateSpec) (reqLo reqHi splitCount : Nat) :
    RangeStateSpec × RangeStateSpec × Bool :=
  if !leaseMatches parent reqLo reqHi then
    (parent, emptyRangeState, false)
  else if splitCount = 0 ∨ parent.maxIndex < parent.nextIndex ∨
      parent.maxIndex - parent.nextIndex < splitCount then
    (parent, emptyRangeState, false)
  else
    let newParentMax := parent.maxIndex - splitCount
    let newParent := { parent with maxIndex := newParentMax }
    let child := { nextIndex := newParentMax, maxIndex := parent.maxIndex,
                   leaseEpoch := 0, leaseLo := 0, leaseHi := 0,
                   hasLease := false, initialized := true }
    (newParent, child, true)

theorem initRangeState_valid (startIndex maxIndex : Nat) :
    let (st, ok) := initRangeState startIndex maxIndex
    (ok = true ↔ startIndex ≤ maxIndex) ∧
    (ok = true → validRangeState st = true ∧ st.initialized = true ∧
      st.hasLease = false ∧ st.leaseEpoch = 0 ∧
      st.nextIndex = startIndex ∧ st.maxIndex = maxIndex) := by
  unfold initRangeState
  by_cases h : maxIndex < startIndex
  · rw [if_pos h]
    dsimp only
    refine ⟨⟨fun hc => (by cases hc), fun hle => (by omega)⟩, fun hc => (by cases hc)⟩
  · rw [if_neg h]
    dsimp only
    have hle : startIndex ≤ maxIndex := by omega
    refine ⟨⟨fun _ => hle, fun _ => rfl⟩, fun _ => ?_⟩
    unfold validRangeState
    simp [hle]

#print axioms Spec.StatefulHBS.initRangeState_valid

theorem acquireLeaseState_epoch_strict_mono (st next : RangeStateSpec)
    (newLo newHi epoch : Nat)
    (h : acquireLeaseState st newLo newHi = (next, epoch, true)) :
    st.initialized = true ∧ st.leaseEpoch < u64MaxNat ∧
    epoch = st.leaseEpoch + 1 ∧ next.leaseEpoch = epoch ∧
    st.leaseEpoch < next.leaseEpoch ∧ next.leaseEpoch ≤ u64MaxNat ∧
    next.nextIndex = st.nextIndex ∧ next.maxIndex = st.maxIndex ∧
    next.hasLease = true ∧ next.initialized = true ∧
    leaseMatches next newLo newHi = true ∧
    (validRangeState st = true → validRangeState next = true) := by
  unfold acquireLeaseState at h
  by_cases hinit : (!st.initialized) = true
  · rw [if_pos hinit] at h
    injection h with _ h2
    have hfalse : false = true := congrArg Prod.snd h2
    cases hfalse
  · rw [if_neg hinit] at h
    have hsInit : st.initialized = true := by
      cases h0 : st.initialized
      · rw [h0] at hinit; exact absurd rfl hinit
      · rfl
    by_cases hmax : u64MaxNat ≤ st.leaseEpoch
    · rw [if_pos hmax] at h
      injection h with _ h2
      have hfalse : false = true := congrArg Prod.snd h2
      cases hfalse
    · rw [if_neg hmax] at h
      injection h with hnext hrest
      have hep : epoch = st.leaseEpoch + 1 := (congrArg Prod.fst hrest).symm
      subst hnext; subst hep
      dsimp only
      refine ⟨hsInit, by omega, rfl, rfl, by omega, by omega, rfl, rfl, rfl, hsInit, ?_, ?_⟩
      · unfold leaseMatches
        simp [hsInit]
      · intro hv
        unfold validRangeState at hv ⊢
        exact hv

#print axioms Spec.StatefulHBS.acquireLeaseState_epoch_strict_mono

theorem reserveRangeState_mono_and_exhaustion (st next : RangeStateSpec)
    (reqLo reqHi count start epoch : Nat) :
    (reserveRangeState st reqLo reqHi count = (next, start, epoch, true) →
      leaseMatches st reqLo reqHi = true ∧
      0 < count ∧ start = st.nextIndex ∧
      next.nextIndex = st.nextIndex + count ∧
      st.nextIndex < next.nextIndex ∧
      next.nextIndex ≤ st.maxIndex ∧
      next.maxIndex = st.maxIndex ∧
      epoch = st.leaseEpoch ∧
      validRangeState next = true ∧
      remainingCapacity next + count = remainingCapacity st) ∧
    ((st.nextIndex = st.maxIndex ∨ count = 0) →
      reserveRangeState st reqLo reqHi count = (st, 0, 0, false)) := by
  constructor
  · intro h
    unfold reserveRangeState at h
    by_cases hlm : (!leaseMatches st reqLo reqHi) = true
    · rw [if_pos hlm] at h
      injection h with _ h2
      have hfalse : false = true := congrArg (fun x => x.2.2) h2
      cases hfalse
    · rw [if_neg hlm] at h
      have hmatch : leaseMatches st reqLo reqHi = true := by
        cases hm : leaseMatches st reqLo reqHi
        · rw [hm] at hlm; exact absurd rfl hlm
        · rfl
      by_cases hbad : count = 0 ∨ st.maxIndex < st.nextIndex ∨ st.maxIndex - st.nextIndex < count
      · rw [if_pos hbad] at h
        injection h with _ h2
        have hfalse : false = true := congrArg (fun x => x.2.2) h2
        cases hfalse
      · rw [if_neg hbad] at h
        injection h with hnext hrest
        have hst : start = st.nextIndex := (congrArg Prod.fst hrest).symm
        have hep : epoch = st.leaseEpoch := (congrArg (fun x => x.2.1) hrest).symm
        subst hnext; subst hst; subst hep
        dsimp only
        have hcPos : 0 < count := by omega
        have hle : st.nextIndex + count ≤ st.maxIndex := by omega
        have hv : validRangeState { st with nextIndex := st.nextIndex + count } = true := by
          unfold validRangeState
          simp [hle]
        have hcap : remainingCapacity { st with nextIndex := st.nextIndex + count } + count =
            remainingCapacity st := by
          unfold remainingCapacity
          dsimp only
          omega
        exact ⟨hmatch, hcPos, rfl, rfl, by omega, hle, rfl, rfl, hv, hcap⟩
  · intro hexh
    unfold reserveRangeState
    by_cases hlm : (!leaseMatches st reqLo reqHi) = true
    · rw [if_pos hlm]
    · rw [if_neg hlm]
      have hbad : count = 0 ∨ st.maxIndex < st.nextIndex ∨ st.maxIndex - st.nextIndex < count := by
        rcases hexh with heq | hz
        · by_cases hc0 : count = 0
          · exact Or.inl hc0
          · exact Or.inr (Or.inr (by omega))
        · exact Or.inl hz
      rw [if_pos hbad]

#print axioms Spec.StatefulHBS.reserveRangeState_mono_and_exhaustion

/-- Sequential one-time signature index disjointness: any two successful reservations
    (even with an intervening lease acquisition) allocate strictly disjoint index intervals. -/
theorem reserveRangeState_sequential_disjoint
    (s0 s1 s1' s2 : RangeStateSpec)
    (lo1 hi1 c1 start1 ep1 lo2 hi2 c2 start2 ep2 : Nat)
    (hres1 : reserveRangeState s0 lo1 hi1 c1 = (s1, start1, ep1, true))
    (hstep : s1'.nextIndex = s1.nextIndex)
    (hres2 : reserveRangeState s1' lo2 hi2 c2 = (s2, start2, ep2, true)) :
    start1 + c1 ≤ start2 ∧
    ∀ i j : Nat, start1 ≤ i ∧ i < start1 + c1 → start2 ≤ j ∧ j < start2 + c2 → i < j := by
  have h1 := (reserveRangeState_mono_and_exhaustion s0 s1 lo1 hi1 c1 start1 ep1).1 hres1
  have h2 := (reserveRangeState_mono_and_exhaustion s1' s2 lo2 hi2 c2 start2 ep2).1 hres2
  have hdisj : start1 + c1 ≤ start2 := by omega
  refine ⟨hdisj, ?_⟩
  intro i j hi hj
  omega

#print axioms Spec.StatefulHBS.reserveRangeState_sequential_disjoint

/-- Range-splitting disjointness and capacity conservation: splitting a range into
    `(newParent, child)` strictly partitions `[parent.nextIndex, parent.maxIndex)` with
    zero overlapping indices and exact capacity sum. -/
theorem splitRangeState_disjoint_partition
    (parent newParent child : RangeStateSpec) (reqLo reqHi splitCount : Nat)
    (h : splitRangeState parent reqLo reqHi splitCount = (newParent, child, true)) :
    leaseMatches parent reqLo reqHi = true ∧
    0 < splitCount ∧
    validRangeState newParent = true ∧ validRangeState child = true ∧
    newParent.initialized = true ∧ child.initialized = true ∧
    newParent.nextIndex = parent.nextIndex ∧
    newParent.maxIndex = parent.maxIndex - splitCount ∧
    child.nextIndex = newParent.maxIndex ∧
    child.maxIndex = parent.maxIndex ∧
    child.hasLease = false ∧ child.leaseEpoch = 0 ∧
    remainingCapacity newParent + remainingCapacity child = remainingCapacity parent ∧
    ∀ i j : Nat,
      newParent.nextIndex ≤ i ∧ i < newParent.maxIndex →
      child.nextIndex ≤ j ∧ j < child.maxIndex → i < j := by
  unfold splitRangeState at h
  by_cases hlm : (!leaseMatches parent reqLo reqHi) = true
  · rw [if_pos hlm] at h
    injection h with _ h2
    have hfalse : false = true := congrArg Prod.snd h2
    cases hfalse
  · rw [if_neg hlm] at h
    have hmatch : leaseMatches parent reqLo reqHi = true := by
      cases hm : leaseMatches parent reqLo reqHi
      · rw [hm] at hlm; exact absurd rfl hlm
      · rfl
    have hpInit : parent.initialized = true := by
      unfold leaseMatches at hmatch
      simp only [Bool.and_eq_true] at hmatch
      exact hmatch.1.1.1
    by_cases hbad : splitCount = 0 ∨ parent.maxIndex < parent.nextIndex ∨
        parent.maxIndex - parent.nextIndex < splitCount
    · rw [if_pos hbad] at h
      injection h with _ h2
      have hfalse : false = true := congrArg Prod.snd h2
      cases hfalse
    · rw [if_neg hbad] at h
      injection h with hnp hrest
      have hch : child = { nextIndex := parent.maxIndex - splitCount, maxIndex := parent.maxIndex,
                           leaseEpoch := 0, leaseLo := 0, leaseHi := 0,
                           hasLease := false, initialized := true } :=
        (congrArg Prod.fst hrest).symm
      subst hnp; subst hch
      have hvp : validRangeState { parent with maxIndex := parent.maxIndex - splitCount } = true := by
        unfold validRangeState
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      have hvc : validRangeState { nextIndex := parent.maxIndex - splitCount, maxIndex := parent.maxIndex,
                                   leaseEpoch := 0, leaseLo := 0, leaseHi := 0,
                                   hasLease := false, initialized := true } = true := by
        unfold validRangeState
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      have hcap : remainingCapacity { parent with maxIndex := parent.maxIndex - splitCount } +
          remainingCapacity { nextIndex := parent.maxIndex - splitCount, maxIndex := parent.maxIndex,
                              leaseEpoch := 0, leaseLo := 0, leaseHi := 0,
                              hasLease := false, initialized := true } =
          remainingCapacity parent := by
        unfold remainingCapacity
        dsimp only
        omega
      refine ⟨hmatch, by omega, hvp, hvc, hpInit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcap, ?_⟩
      intro i j hi hj
      dsimp only at hi hj
      omega

#print axioms Spec.StatefulHBS.splitRangeState_disjoint_partition

-- =============================================================================
-- 4. Authenticated Stateful Key Blob Header Layout Specification
-- =============================================================================

def schemeLMSNat : Nat := 49
def schemeXMSSNat : Nat := 50
def wrapKeySizeNat : Nat := 32
def blobAADSizeNat : Nat := 43
def blobHeaderSizeNat : Nat := 55
def blobTagSizeNat : Nat := 16
def blobMinTotalSizeNat : Nat := 72
def blobMaxPTSizeNat : Nat := 1048576
def blobVersionNat : Nat := 1
def blobMagic0Nat : Nat := 71  -- 'G'
def blobMagic1Nat : Nat := 80  -- 'P'
def blobMagic2Nat : Nat := 81  -- 'Q'
def blobMagic3Nat : Nat := 83  -- 'S'

def blobErrOKNat : Nat := 0
def blobErrInvalidInputNat : Nat := 1
def blobErrInvalidKeyNat : Nat := 2
def blobErrOpenFailedNat : Nat := 3
def blobErrSuiteMismatchNat : Nat := 4

def validBlobScheme (schemeID : Nat) : Bool :=
  schemeID == schemeLMSNat || schemeID == schemeXMSSNat

def validWrapKeyLen (n : Nat) : Bool :=
  n == wrapKeySizeNat

def encodeBE16 (v : Nat) : Nat × Nat :=
  ((v / 256) % 256, v % 256)

def decodeBE16 (b0 b1 : Nat) : Nat :=
  b0 * 256 + b1

def encodeBE32 (v : Nat) : Nat × Nat × Nat × Nat :=
  ((v / 16777216) % 256, (v / 65536) % 256, (v / 256) % 256, v % 256)

def decodeBE32 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 * 16777216 + b1 * 65536 + b2 * 256 + b3

def computeBlobSealLayout (wrapKeyLen ptLen schemeID : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  if !validWrapKeyLen wrapKeyLen || !validBlobScheme schemeID then
    (0, 0, 0, 0, blobErrInvalidInputNat)
  else if ptLen = 0 ∨ blobMaxPTSizeNat < ptLen then
    (0, 0, 0, 0, blobErrInvalidInputNat)
  else
    let ctLen := ptLen + blobTagSizeNat
    let totalLen := blobHeaderSizeNat + ctLen
    (totalLen, blobAADSizeNat, blobHeaderSizeNat, ctLen, blobErrOKNat)

def hasBlobMagicAndVersion (buf : Nat → Nat) (len : Nat) : Bool :=
  decide (5 ≤ len) &&
  (buf 0 == blobMagic0Nat) && (buf 1 == blobMagic1Nat) &&
  (buf 2 == blobMagic2Nat) && (buf 3 == blobMagic3Nat) &&
  (buf 4 == blobVersionNat)

def encodeBlobHeaderByte (schemeID paramID : Nat) (keyID nonce : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then blobMagic0Nat
  else if i = 1 then blobMagic1Nat
  else if i = 2 then blobMagic2Nat
  else if i = 3 then blobMagic3Nat
  else if i = 4 then blobVersionNat
  else if i = 5 then (encodeBE16 schemeID).1
  else if i = 6 then (encodeBE16 schemeID).2
  else if i = 7 then (encodeBE32 paramID).1
  else if i = 8 then (encodeBE32 paramID).2.1
  else if i = 9 then (encodeBE32 paramID).2.2.1
  else if i = 10 then (encodeBE32 paramID).2.2.2
  else if 11 ≤ i ∧ i < 43 then keyID (i - 11)
  else if 43 ≤ i ∧ i < 55 then nonce (i - 43)
  else 0

def parseBlobHeaderSpec (buf : Nat → Nat) (len wrapKeyLen expectedScheme : Nat) :
    (Nat → Nat) × Nat × Nat × Nat × Nat × Nat × Nat :=
  if !validWrapKeyLen wrapKeyLen then
    (fun _ => 0, 0, 0, 0, 0, 0, blobErrInvalidKeyNat)
  else if len < blobMinTotalSizeNat ∨ !hasBlobMagicAndVersion buf len then
    (fun _ => 0, 0, 0, 0, 0, 0, blobErrOpenFailedNat)
  else
    let gotScheme := decodeBE16 (buf 5) (buf 6)
    if gotScheme ≠ expectedScheme then
      (fun _ => 0, 0, 0, 0, 0, 0, blobErrSuiteMismatchNat)
    else
      let paramID := decodeBE32 (buf 7) (buf 8) (buf 9) (buf 10)
      let keyID := fun i => if i < 32 then buf (11 + i) else 0
      (keyID, paramID, blobAADSizeNat, blobAADSizeNat, blobHeaderSizeNat, blobHeaderSizeNat, blobErrOKNat)

theorem decodeBE16_encodeBE16 (v : Nat) (hv : v < 65536) :
    let (b0, b1) := encodeBE16 v
    b0 < 256 ∧ b1 < 256 ∧ decodeBE16 b0 b1 = v := by
  unfold encodeBE16 decodeBE16
  dsimp only
  omega

#print axioms Spec.StatefulHBS.decodeBE16_encodeBE16

theorem decodeBE32_encodeBE32 (v : Nat) (hv : v < 4294967296) :
    let (b0, b1, b2, b3) := encodeBE32 v
    b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ decodeBE32 b0 b1 b2 b3 = v := by
  unfold encodeBE32 decodeBE32
  dsimp only
  omega

#print axioms Spec.StatefulHBS.decodeBE32_encodeBE32

theorem computeBlobSealLayout_invariants (wrapKeyLen ptLen schemeID : Nat) :
    let (totalLen, aadEnd, ctOff, ctLen, err) := computeBlobSealLayout wrapKeyLen ptLen schemeID
    (err = blobErrOKNat ↔
      wrapKeyLen = wrapKeySizeNat ∧ validBlobScheme schemeID = true ∧
      1 ≤ ptLen ∧ ptLen ≤ blobMaxPTSizeNat) ∧
    (err = blobErrOKNat →
      totalLen = blobHeaderSizeNat + ptLen + blobTagSizeNat ∧
      blobMinTotalSizeNat ≤ totalLen ∧
      aadEnd = blobAADSizeNat ∧ ctOff = blobHeaderSizeNat ∧
      ctLen = ptLen + blobTagSizeNat) := by
  unfold computeBlobSealLayout
  by_cases h1 : (!validWrapKeyLen wrapKeyLen || !validBlobScheme schemeID) = true
  · rw [if_pos h1]
    dsimp only
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    refine ⟨⟨fun hc => by unfold blobErrInvalidInputNat blobErrOKNat at hc; omega, ?_⟩,
      fun hc => by unfold blobErrInvalidInputNat blobErrOKNat at hc; omega⟩
    rintro ⟨hwk, hsc, _, _⟩
    rcases h1 with hwkF | hscF
    · unfold validWrapKeyLen at hwkF
      rw [hwk] at hwkF
      have ht : (wrapKeySizeNat == wrapKeySizeNat) = true := by decide
      rw [ht] at hwkF
      cases hwkF
    · rw [hsc] at hscF; cases hscF
  · rw [if_neg h1]
    have hwk : validWrapKeyLen wrapKeyLen = true := by
      cases h : validWrapKeyLen wrapKeyLen
      · exact absurd (by simp [h]) h1
      · rfl
    have hsc : validBlobScheme schemeID = true := by
      cases h : validBlobScheme schemeID
      · exact absurd (by simp [h]) h1
      · rfl
    have hwkEq : wrapKeyLen = wrapKeySizeNat := by
      unfold validWrapKeyLen at hwk
      exact beq_iff_eq.mp hwk
    by_cases h2 : ptLen = 0 ∨ blobMaxPTSizeNat < ptLen
    · rw [if_pos h2]
      dsimp only
      refine ⟨⟨fun hc => by unfold blobErrInvalidInputNat blobErrOKNat at hc; omega, ?_⟩,
        fun hc => by unfold blobErrInvalidInputNat blobErrOKNat at hc; omega⟩
      rintro ⟨_, _, hp1, hp2⟩
      omega
    · rw [if_neg h2]
      dsimp only
      refine ⟨⟨fun _ => ⟨hwkEq, hsc, by omega, by omega⟩, fun _ => rfl⟩, fun _ => ?_⟩
      unfold blobHeaderSizeNat blobTagSizeNat blobMinTotalSizeNat blobAADSizeNat
      omega

#print axioms Spec.StatefulHBS.computeBlobSealLayout_invariants

theorem parseBlobHeaderSpec_roundtrip (schemeID paramID len : Nat) (keyID nonce : Nat → Nat)
    (hs : schemeID < 65536) (hp : paramID < 4294967296) (hlen : blobMinTotalSizeNat ≤ len) :
    let buf := encodeBlobHeaderByte schemeID paramID keyID nonce
    let (outKey, outParam, aadEnd, nonceOff, nonceEnd, ctOff, err) :=
      parseBlobHeaderSpec buf len wrapKeySizeNat schemeID
    err = blobErrOKNat ∧ outParam = paramID ∧
    (∀ i : Nat, i < 32 → outKey i = keyID i) ∧
    aadEnd = blobAADSizeNat ∧ nonceOff = blobAADSizeNat ∧
    nonceEnd = blobHeaderSizeNat ∧ ctOff = blobHeaderSizeNat ∧
    (∀ otherScheme : Nat, otherScheme ≠ schemeID →
      (parseBlobHeaderSpec buf len wrapKeySizeNat otherScheme).2.2.2.2.2.2 =
        blobErrSuiteMismatchNat) ∧
    (∀ badKeyLen : Nat, badKeyLen ≠ wrapKeySizeNat →
      (parseBlobHeaderSpec buf len badKeyLen schemeID).2.2.2.2.2.2 =
        blobErrInvalidKeyNat) := by
  dsimp only
  have hmagic : hasBlobMagicAndVersion (encodeBlobHeaderByte schemeID paramID keyID nonce) len = true := by
    unfold blobMinTotalSizeNat at hlen
    unfold hasBlobMagicAndVersion encodeBlobHeaderByte
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨by omega, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hsch : decodeBE16 (encodeBlobHeaderByte schemeID paramID keyID nonce 5)
      (encodeBlobHeaderByte schemeID paramID keyID nonce 6) = schemeID := by
    have h := (decodeBE16_encodeBE16 schemeID hs).2.2
    simpa only [encodeBlobHeaderByte] using h
  have hpar : decodeBE32 (encodeBlobHeaderByte schemeID paramID keyID nonce 7)
      (encodeBlobHeaderByte schemeID paramID keyID nonce 8)
      (encodeBlobHeaderByte schemeID paramID keyID nonce 9)
      (encodeBlobHeaderByte schemeID paramID keyID nonce 10) = paramID := by
    have h := (decodeBE32_encodeBE32 paramID hp).2.2.2.2
    simpa only [encodeBlobHeaderByte] using h
  have hwkOk : (!validWrapKeyLen wrapKeySizeNat) = false := by decide
  have hlenOk : ¬ (len < blobMinTotalSizeNat ∨
      (!hasBlobMagicAndVersion (encodeBlobHeaderByte schemeID paramID keyID nonce) len) = true) := by
    rw [hmagic]
    intro hc
    rcases hc with hlt | hf
    · omega
    · cases hf
  have hparseOK : parseBlobHeaderSpec (encodeBlobHeaderByte schemeID paramID keyID nonce)
      len wrapKeySizeNat schemeID =
      (fun i => if i < 32 then encodeBlobHeaderByte schemeID paramID keyID nonce (11 + i) else 0,
       paramID, blobAADSizeNat, blobAADSizeNat, blobHeaderSizeNat, blobHeaderSizeNat, blobErrOKNat) := by
    unfold parseBlobHeaderSpec
    rw [hwkOk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg hlenOk]
    rw [hsch, if_neg (fun h => h rfl), hpar]
  rw [hparseOK]
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    change (if i < 32 then encodeBlobHeaderByte schemeID paramID keyID nonce (11 + i) else 0) = keyID i
    rw [if_pos hi]
    unfold encodeBlobHeaderByte
    have hc1 : 11 + i ≠ 0 ∧ 11 + i ≠ 1 ∧ 11 + i ≠ 2 ∧ 11 + i ≠ 3 ∧ 11 + i ≠ 4 ∧
        11 + i ≠ 5 ∧ 11 + i ≠ 6 ∧ 11 + i ≠ 7 ∧ 11 + i ≠ 8 ∧ 11 + i ≠ 9 ∧ 11 + i ≠ 10 := by omega
    have hc2 : 11 ≤ 11 + i ∧ 11 + i < 43 := by omega
    have hsub : 11 + i - 11 = i := by omega
    simp only [hc1, hc2, hsub, and_self, ↓reduceIte]
  · intro otherScheme hne
    unfold parseBlobHeaderSpec
    rw [hwkOk]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_neg hlenOk]
    rw [hsch, if_pos (Ne.symm hne)]
  · intro badKeyLen hne
    unfold parseBlobHeaderSpec
    have hbad : (!validWrapKeyLen badKeyLen) = true := by
      unfold validWrapKeyLen
      rw [beq_false_of_ne hne]
      rfl
    rw [if_pos hbad]

#print axioms Spec.StatefulHBS.parseBlobHeaderSpec_roundtrip

end Spec.StatefulHBS
