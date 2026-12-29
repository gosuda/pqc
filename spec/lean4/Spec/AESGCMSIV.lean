import Std.Tactic.BVDecide

namespace Spec.AESGCMSIV

-- =============================================================================
-- 1. RFC 8452 AES-256-GCM-SIV Parameter Constants
-- =============================================================================

def gcmsivKeyBytes : Nat := 32
def gcmsivNonceBytes : Nat := 12
def gcmsivTagBytes : Nat := 16
def gcmsivBlockBytes : Nat := 16
def gcmsivSubKeyBlocks : Nat := 6
def gcmsivMaxBytes : Nat := 2 ^ 36

-- =============================================================================
-- 2. RFC 8452 Section 3: GF(2^128) POLYVAL Polynomial Multiplication & Update
-- =============================================================================

-- In RFC 8452 little-endian 128-bit representation, x^(-1) mod (x^128 + x^127 + x^126 + x^121 + 1)
-- has upper 64 bits 0xE100000000000000 and lower 64 bits 0.
def polyvalInvX128 : BitVec 128 :=
  (BitVec.ofNat 64 0xE100000000000000).zeroExtend 128 <<< 64

-- Single LSB-first POLYVAL multiplication step: z' = (z xor (bit ? a : 0)) * x^(-1) in GF(2^128).
def polyvalMulStep128 (z a : BitVec 128) (bit : Bool) : BitVec 128 :=
  let t := if bit then z ^^^ a else z
  if (t &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1 then
    (t >>> 1) ^^^ polyvalInvX128
  else
    t >>> 1

-- Iterated n-bit POLYVAL multiplication consuming the lowest n bits of b.
def polyvalMulBits : Nat → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128
  | 0, z, _, _ => z
  | k + 1, z, a, b =>
    let bit := (b &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1
    polyvalMulBits k (polyvalMulStep128 z a bit) a (b >>> 1)

-- Full 128-bit POLYVAL field multiplication: dot(a, b) = a * b * x^(-128) in GF(2^128).
def polyvalMul128 (a b : BitVec 128) : BitVec 128 :=
  polyvalMulBits 128 (BitVec.ofNat 128 0) a b

-- Single-block POLYVAL state update: S_{i+1} = dot(S_i xor X_i, H).
def polyvalUpdateBlock128 (h s blk : BitVec 128) : BitVec 128 :=
  polyvalMul128 (s ^^^ blk) h

theorem polyvalMulStep128_zero (a : BitVec 128) :
    polyvalMulStep128 (BitVec.ofNat 128 0) a false = BitVec.ofNat 128 0 := by
  unfold polyvalMulStep128 polyvalInvX128
  bv_decide

#print axioms Spec.AESGCMSIV.polyvalMulStep128_zero

theorem polyvalMulStep128_linear (z1 z2 a1 a2 : BitVec 128) (bit : Bool) :
    polyvalMulStep128 (z1 ^^^ z2) (a1 ^^^ a2) bit =
      polyvalMulStep128 z1 a1 bit ^^^ polyvalMulStep128 z2 a2 bit := by
  cases bit <;> (unfold polyvalMulStep128 polyvalInvX128; bv_decide)

#print axioms Spec.AESGCMSIV.polyvalMulStep128_linear

theorem polyvalMulStep128_invX_one (a : BitVec 128) :
    polyvalMulStep128 (BitVec.ofNat 128 1) a false = polyvalInvX128 := by
  unfold polyvalMulStep128 polyvalInvX128
  bv_decide

#print axioms Spec.AESGCMSIV.polyvalMulStep128_invX_one

private theorem polyvalMulBits_zero_left :
    ∀ (n : Nat) (b : BitVec 128),
      polyvalMulBits n (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) b = BitVec.ofNat 128 0
  | 0, _ => rfl
  | k + 1, b => by
    unfold polyvalMulBits
    dsimp only
    have hstep : polyvalMulStep128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 0)
        ((b &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1) = BitVec.ofNat 128 0 := by
      cases ((b &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1) <;>
        (unfold polyvalMulStep128 polyvalInvX128; bv_decide)
    rw [hstep]
    exact polyvalMulBits_zero_left k (b >>> 1)

theorem polyvalMul128_zero_left (b : BitVec 128) :
    polyvalMul128 (BitVec.ofNat 128 0) b = BitVec.ofNat 128 0 := by
  unfold polyvalMul128
  exact polyvalMulBits_zero_left 128 b

#print axioms Spec.AESGCMSIV.polyvalMul128_zero_left

private theorem polyvalMulBits_zero_right :
    ∀ (n : Nat) (a : BitVec 128),
      polyvalMulBits n (BitVec.ofNat 128 0) a (BitVec.ofNat 128 0) = BitVec.ofNat 128 0
  | 0, _ => rfl
  | k + 1, a => by
    unfold polyvalMulBits
    dsimp only
    have hb : ((BitVec.ofNat 128 0 &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1) = false := by
      decide
    have hsh : BitVec.ofNat 128 0 >>> 1 = BitVec.ofNat 128 0 := by decide
    rw [hb, hsh, polyvalMulStep128_zero]
    exact polyvalMulBits_zero_right k a

theorem polyvalMul128_zero_right (a : BitVec 128) :
    polyvalMul128 a (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  unfold polyvalMul128
  exact polyvalMulBits_zero_right 128 a

#print axioms Spec.AESGCMSIV.polyvalMul128_zero_right

private theorem polyvalMulBits_linear :
    ∀ (n : Nat) (z1 z2 a1 a2 b : BitVec 128),
      polyvalMulBits n (z1 ^^^ z2) (a1 ^^^ a2) b =
        polyvalMulBits n z1 a1 b ^^^ polyvalMulBits n z2 a2 b
  | 0, _, _, _, _, _ => rfl
  | k + 1, z1, z2, a1, a2, b => by
    unfold polyvalMulBits
    dsimp only
    rw [polyvalMulStep128_linear]
    exact polyvalMulBits_linear k _ _ a1 a2 (b >>> 1)

theorem polyvalMul128_xor_left (a1 a2 b : BitVec 128) :
    polyvalMul128 (a1 ^^^ a2) b = polyvalMul128 a1 b ^^^ polyvalMul128 a2 b := by
  unfold polyvalMul128
  have hz : BitVec.ofNat 128 0 = BitVec.ofNat 128 0 ^^^ BitVec.ofNat 128 0 := by decide
  rw [hz]
  exact polyvalMulBits_linear 128 (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) a1 a2 b

#print axioms Spec.AESGCMSIV.polyvalMul128_xor_left

theorem polyvalUpdateBlock128_split (h s blk : BitVec 128) :
    polyvalUpdateBlock128 h s blk = polyvalMul128 s h ^^^ polyvalMul128 blk h := by
  unfold polyvalUpdateBlock128
  exact polyvalMul128_xor_left s blk h

#print axioms Spec.AESGCMSIV.polyvalUpdateBlock128_split

-- Official RFC 8452 Appendix A POLYVAL test vector (little-endian 128-bit encoding):
-- H  = 25629347589242761d31f826ba4b757b
-- X1 = 4f4f95668c83dfb6401762bb2d01a262
-- X2 = d1a24ddd2721d006bbe45f20d3c9f362
-- POLYVAL(H, X1, X2) = f7a3b47b846119fae5b7866cf5e5b77e
-- Splitting theorem: consuming m + n bits equals consuming m bits then n bits.
theorem polyvalMulBits_add (m n : Nat) (z a b : BitVec 128) :
    polyvalMulBits (m + n) z a b =
      polyvalMulBits n (polyvalMulBits m z a b) a (b >>> m) := by
  induction m generalizing z b with
  | zero =>
    have h0 : 0 + n = n := Nat.zero_add n
    have hs : b >>> 0 = b := by bv_decide
    rw [h0, hs]
    rfl
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    change polyvalMulBits (k + n) (polyvalMulStep128 z a ((b &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1))
        a (b >>> 1) =
      polyvalMulBits n
        (polyvalMulBits k (polyvalMulStep128 z a ((b &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1))
          a (b >>> 1))
        a (b >>> (k + 1))
    rw [ih (polyvalMulStep128 z a ((b &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1)) (b >>> 1)]
    have hsh : (b >>> 1) >>> k = b >>> (k + 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_ushiftRight]
      have hidx : 1 + (k + i) = k + 1 + i := by omega
      rw [hidx]
    rw [hsh]

#print axioms Spec.AESGCMSIV.polyvalMulBits_add

-- Official RFC 8452 Appendix A POLYVAL test vector (little-endian 128-bit encoding):
-- H  = 25629347589242761d31f826ba4b757b
-- X1 = 4f4f95668c83dfb6401762bb2d01a262
-- X2 = d1a24ddd2721d006bbe45f20d3c9f362
-- POLYVAL(H, X1, X2) = f7a3b47b846119fae5b7866cf5e5b77e
theorem polyvalUpdateBlock128_rfc8452_kat :
    let h  := BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225
    let x1 := BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f
    let x2 := BitVec.ofNat 128 0x62f3c9d3205fe4bb06d02127dd4da2d1
    let want := BitVec.ofNat 128 0x7eb7e5f56c86b7e5fa1961847bb4a3f7
    polyvalUpdateBlock128 h (polyvalUpdateBlock128 h (BitVec.ofNat 128 0) x1) x2 = want := by
  dsimp only
  unfold polyvalUpdateBlock128 polyvalMul128
  have hx1 : BitVec.ofNat 128 0 ^^^ BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f =
      BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f := by bv_decide
  rw [hx1]
  have hblk1 : polyvalMulBits 128 (BitVec.ofNat 128 0)
      (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
      (BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225) =
      BitVec.ofNat 128 0x776d08511501169c9850ff3745c6dace := by
    have ha0 : polyvalMulBits 16 (BitVec.ofNat 128 0)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        (BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225) =
        BitVec.ofNat 128 0x2a415e06a2ee39be185519c4718bfecd := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha1 : polyvalMulBits 16 (BitVec.ofNat 128 0x2a415e06a2ee39be185519c4718bfecd)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        (BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) =
        BitVec.ofNat 128 0x7491c0cb778ec3d63a983f65df3140f8 := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha2 : polyvalMulBits 16 (BitVec.ofNat 128 0x7491c0cb778ec3d63a983f65df3140f8)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        ((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) =
        BitVec.ofNat 128 0x80c0e7a7cd622cc00c9ad0851537fe51 := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha3 : polyvalMulBits 16 (BitVec.ofNat 128 0x80c0e7a7cd622cc00c9ad0851537fe51)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        (((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) =
        BitVec.ofNat 128 0x83c89f7e410bc91c61dbff664ecdac23 := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha4 : polyvalMulBits 16 (BitVec.ofNat 128 0x83c89f7e410bc91c61dbff664ecdac23)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        ((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) =
        BitVec.ofNat 128 0x01c526e4c0327b5b105000b490a387a1 := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha5 : polyvalMulBits 16 (BitVec.ofNat 128 0x01c526e4c0327b5b105000b490a387a1)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        (((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) =
        BitVec.ofNat 128 0x84f9cd169fa1a654b858f9fdd532264a := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha6 : polyvalMulBits 16 (BitVec.ofNat 128 0x84f9cd169fa1a654b858f9fdd532264a)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        ((((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) =
        BitVec.ofNat 128 0x06ed758c125f6a4ee74cc6a983c59b90 := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    have ha7 : polyvalMulBits 16 (BitVec.ofNat 128 0x06ed758c125f6a4ee74cc6a983c59b90)
        (BitVec.ofNat 128 0x62a2012dbb621740b6df838c66954f4f)
        (((((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) =
        BitVec.ofNat 128 0x776d08511501169c9850ff3745c6dace := by
      simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
    change polyvalMulBits (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))) _ _ _ = _
    rw [polyvalMulBits_add, ha0, polyvalMulBits_add, ha1, polyvalMulBits_add, ha2,
      polyvalMulBits_add, ha3, polyvalMulBits_add, ha4, polyvalMulBits_add, ha5,
      polyvalMulBits_add, ha6, ha7]
  rw [hblk1]
  have hx2 : BitVec.ofNat 128 0x776d08511501169c9850ff3745c6dace ^^^
      BitVec.ofNat 128 0x62f3c9d3205fe4bb06d02127dd4da2d1 =
      BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f := by bv_decide
  rw [hx2]
  have hb0 : polyvalMulBits 16 (BitVec.ofNat 128 0)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      (BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225) =
      BitVec.ofNat 128 0xe0d4e3ee385a94d22507196270434c3d := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb1 : polyvalMulBits 16 (BitVec.ofNat 128 0xe0d4e3ee385a94d22507196270434c3d)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      (BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) =
      BitVec.ofNat 128 0x8dabf8df7b8cb978a2759b7ac7ff7aba := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb2 : polyvalMulBits 16 (BitVec.ofNat 128 0x8dabf8df7b8cb978a2759b7ac7ff7aba)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      ((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) =
      BitVec.ofNat 128 0x5c8aca5bb1f0f8fd7a4f7d1c6a2db4b3 := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb3 : polyvalMulBits 16 (BitVec.ofNat 128 0x5c8aca5bb1f0f8fd7a4f7d1c6a2db4b3)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      (((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) =
      BitVec.ofNat 128 0x8aef88cacdc4c732298ac41a1af34470 := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb4 : polyvalMulBits 16 (BitVec.ofNat 128 0x8aef88cacdc4c732298ac41a1af34470)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      ((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) =
      BitVec.ofNat 128 0xfd4ae0f9bcb9bd6de36847ff79c4ff43 := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb5 : polyvalMulBits 16 (BitVec.ofNat 128 0xfd4ae0f9bcb9bd6de36847ff79c4ff43)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      (((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) =
      BitVec.ofNat 128 0x1b091bed2f0e08d2f264d62668491736 := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb6 : polyvalMulBits 16 (BitVec.ofNat 128 0x1b091bed2f0e08d2f264d62668491736)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      ((((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) =
      BitVec.ofNat 128 0xc2929cb867251602bb13f30c229a592f := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  have hb7 : polyvalMulBits 16 (BitVec.ofNat 128 0xc2929cb867251602bb13f30c229a592f)
      (BitVec.ofNat 128 0x159ec182355ef2279e80de10988b781f)
      (((((((BitVec.ofNat 128 0x7b754bba26f8311d7642925847936225 >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) >>> 16) =
      BitVec.ofNat 128 0x7eb7e5f56c86b7e5fa1961847bb4a3f7 := by
    simp only [polyvalMulBits, polyvalMulStep128, polyvalInvX128]; bv_decide
  change polyvalMulBits (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))) _ _ _ = _
  rw [polyvalMulBits_add, hb0, polyvalMulBits_add, hb1, polyvalMulBits_add, hb2,
    polyvalMulBits_add, hb3, polyvalMulBits_add, hb4, polyvalMulBits_add, hb5,
    polyvalMulBits_add, hb6, hb7]

#print axioms Spec.AESGCMSIV.polyvalUpdateBlock128_rfc8452_kat

-- =============================================================================
-- 3. RFC 8452 Tag Preimage Masking & 32-Bit Counter Block Bit-31 Clamping
-- =============================================================================

-- Bit 127 of the 128-bit little-endian block corresponds to bit 7 of byte 15
-- (equivalently bit 31 of the top 32-bit counter word).
def bit127Mask : BitVec 128 := BitVec.ofNat 128 1 <<< 127
def clearBit127Mask : BitVec 128 := ~~~bit127Mask

-- RFC 8452 Section 4 tag preimage: XOR low 96 bits with nonce, clear MSB (bit 127).
def gcmsivMaskTag128 (polyvalOut : BitVec 128) (nonce96 : BitVec 96) : BitVec 128 :=
  (polyvalOut ^^^ nonce96.zeroExtend 128) &&& clearBit127Mask

-- RFC 8452 Section 4 initial counter block: set bit 127 = 1 (bit 31 of last 32-bit word).
def gcmsivInitCounter128 (tag : BitVec 128) : BitVec 128 :=
  tag ||| bit127Mask

-- RFC 8452 Section 4 counter increment: add 1 mod 2^32 to low 32-bit LE word, leaving bits 32..127 fixed.
def gcmsivIncCounter128 (ctr : BitVec 128) : BitVec 128 :=
  let low32 : BitVec 32 := ctr.truncate 32 + BitVec.ofNat 32 1
  let upperMask : BitVec 128 := ~~~(BitVec.ofNat 128 0xFFFFFFFF)
  (ctr &&& upperMask) ||| low32.zeroExtend 128

theorem gcmsivMaskTag128_bit127_zero (polyvalOut : BitVec 128) (nonce96 : BitVec 96) :
    (gcmsivMaskTag128 polyvalOut nonce96 &&& bit127Mask) = BitVec.ofNat 128 0 := by
  unfold gcmsivMaskTag128 clearBit127Mask
  unfold bit127Mask
  bv_decide

#print axioms Spec.AESGCMSIV.gcmsivMaskTag128_bit127_zero

theorem gcmsivInitCounter128_bit127_one (tag : BitVec 128) :
    (gcmsivInitCounter128 tag &&& bit127Mask) = bit127Mask := by
  unfold gcmsivInitCounter128 bit127Mask
  bv_decide

#print axioms Spec.AESGCMSIV.gcmsivInitCounter128_bit127_one

-- Fundamental RFC 8452 AES input domain separation: no tag preimage ever equals any CTR block.
theorem gcmsiv_domain_separation_tag_vs_counter
    (polyvalOut tag : BitVec 128) (nonce96 : BitVec 96) :
    gcmsivMaskTag128 polyvalOut nonce96 ≠ gcmsivInitCounter128 tag := by
  unfold gcmsivMaskTag128 gcmsivInitCounter128 clearBit127Mask
  unfold bit127Mask
  bv_decide

#print axioms Spec.AESGCMSIV.gcmsiv_domain_separation_tag_vs_counter

theorem gcmsivIncCounter128_preserves_upper96 (ctr : BitVec 128) :
    (gcmsivIncCounter128 ctr >>> 32) = (ctr >>> 32) ∧
      (gcmsivIncCounter128 ctr).truncate 32 = ctr.truncate 32 + BitVec.ofNat 32 1 := by
  unfold gcmsivIncCounter128
  bv_decide

#print axioms Spec.AESGCMSIV.gcmsivIncCounter128_preserves_upper96

theorem gcmsivIncCounter128_preserves_clamped_bit127 (ctr : BitVec 128)
    (hClamp : (ctr &&& bit127Mask) = bit127Mask) :
    (gcmsivIncCounter128 ctr &&& bit127Mask) = bit127Mask := by
  unfold gcmsivIncCounter128
  unfold bit127Mask at hClamp ⊢
  bv_decide

#print axioms Spec.AESGCMSIV.gcmsivIncCounter128_preserves_clamped_bit127

theorem gcmsivIncCounter128_wrap_low32 (upper96 : BitVec 96) :
    let ctr := (upper96.zeroExtend 128 <<< 32) ||| BitVec.ofNat 128 0xFFFFFFFF
    gcmsivIncCounter128 ctr = (upper96.zeroExtend 128 <<< 32) := by
  unfold gcmsivIncCounter128
  bv_decide

#print axioms Spec.AESGCMSIV.gcmsivIncCounter128_wrap_low32

-- =============================================================================
-- 4. RFC 8452 Length Block, KDF Input Blocks, and Bounds
-- =============================================================================

-- RFC 8452 Section 4 length block: LE64(aadBits) || LE64(ptBits).
def gcmsivLengthBlock128 (aadBytes ptBytes : Nat) : BitVec 128 :=
  let aadBits := BitVec.ofNat 64 (aadBytes * 8)
  let ptBits := BitVec.ofNat 64 (ptBytes * 8)
  aadBits.zeroExtend 128 ||| (ptBits.zeroExtend 128 <<< 64)

-- RFC 8452 Section 4 KDF block for counter ctr in 0..5: LE32(ctr) || nonce96.
def gcmsivKDFBlock128 (nonce96 : BitVec 96) (ctr : Nat) : BitVec 128 :=
  (BitVec.ofNat 32 ctr).zeroExtend 128 ||| (nonce96.zeroExtend 128 <<< 32)

theorem gcmsivKDFBlock128_injective (n1 n2 : BitVec 96) (c1 c2 : Nat)
    (hc1 : c1 < gcmsivSubKeyBlocks) (hc2 : c2 < gcmsivSubKeyBlocks)
    (heq : gcmsivKDFBlock128 n1 c1 = gcmsivKDFBlock128 n2 c2) :
    n1 = n2 ∧ c1 = c2 := by
  unfold gcmsivKDFBlock128 at heq
  unfold gcmsivSubKeyBlocks at hc1 hc2
  have h1 : BitVec.ofNat 32 c1 = BitVec.ofNat 32 c2 ∧ n1 = n2 := by
    bv_decide
  refine ⟨h1.2, ?_⟩
  have hnat := congrArg BitVec.toNat h1.1
  simp only [BitVec.toNat_ofNat] at hnat
  omega

#print axioms Spec.AESGCMSIV.gcmsivKDFBlock128_injective

theorem gcmsivLengthBlock128_no_bitlen_overflow (aadBytes ptBytes : Nat)
    (ha : aadBytes ≤ gcmsivMaxBytes) (hp : ptBytes ≤ gcmsivMaxBytes) :
    aadBytes * 8 < 2 ^ 64 ∧ ptBytes * 8 < 2 ^ 64 ∧
      (gcmsivLengthBlock128 aadBytes ptBytes).truncate 64 = BitVec.ofNat 64 (aadBytes * 8) ∧
      (gcmsivLengthBlock128 aadBytes ptBytes >>> 64).truncate 64 = BitVec.ofNat 64 (ptBytes * 8) := by
  unfold gcmsivMaxBytes at ha hp
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold gcmsivLengthBlock128
    bv_decide
  · unfold gcmsivLengthBlock128
    bv_decide

#print axioms Spec.AESGCMSIV.gcmsivLengthBlock128_no_bitlen_overflow

def gcmsivOpenSplitSpec (ctTagLen : Nat) : Option Nat :=
  if ctTagLen < gcmsivTagBytes then none
  else
    let ptLen := ctTagLen - gcmsivTagBytes
    if ptLen > gcmsivMaxBytes then none
    else some ptLen

theorem gcmsivOpenSplitSpec_roundtrip (ptLen : Nat) (h : ptLen ≤ gcmsivMaxBytes) :
    gcmsivOpenSplitSpec (ptLen + gcmsivTagBytes) = some ptLen := by
  unfold gcmsivOpenSplitSpec gcmsivTagBytes
  unfold gcmsivMaxBytes at h ⊢
  have h1 : ¬ (ptLen + 16 < 16) := by omega
  have h2 : ¬ (ptLen > 2 ^ 36) := by omega
  have h3 : ptLen + 16 - 16 = ptLen := by omega
  simp only [h1, ↓reduceIte, h3, h2]

#print axioms Spec.AESGCMSIV.gcmsivOpenSplitSpec_roundtrip

end Spec.AESGCMSIV
