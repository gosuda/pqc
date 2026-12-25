import Std.Tactic.BVDecide

namespace Spec

def mlkemQ : Int := 3329
def mlkemQInv : BitVec 16 := BitVec.ofNat 16 62209 -- -3327 mod 2^16 == 3329^-1 mod 2^16

-- ML-KEM Montgomery reduction: given a in [-2^15*q, 2^15*q), returns r = a * 2^-16 mod q in (-q, q).
def montgomeryReduce (a : BitVec 32) : BitVec 16 :=
  let a16 : BitVec 16 := a.truncate 16
  let t : BitVec 16 := a16 * mlkemQInv
  let t32 : BitVec 32 := t.signExtend 32
  let prod : BitVec 32 := t32 * (BitVec.ofNat 32 3329)
  let diff : BitVec 32 := a - prod
  (diff.sshiftRight 16).truncate 16

-- ML-KEM Barrett reduction: given a in [-2^15, 2^15), returns r congruent to a mod q in [-q/2, q/2].
def barrettReduce (a : BitVec 16) : BitVec 16 :=
  let v : BitVec 32 := BitVec.ofNat 32 20159
  let a32 : BitVec 32 := a.signExtend 32
  let bias : BitVec 32 := (BitVec.ofNat 32 1) <<< 25
  let t : BitVec 32 := (v * a32 + bias).sshiftRight 26
  (a32 - t * (BitVec.ofNat 32 3329)).truncate 16

-- FIPS 203 Compress_4: maps x in [0, q) to floor((16 * x + q/2) / q) mod 16 without division.
-- Uses zero-overflow uint32 Barrett multiplier 40317 >> 27 (max product 2,213,927,421 < 2^32).
def compress4 (x : BitVec 16) : BitVec 8 :=
  let x32 : BitVec 32 := x.zeroExtend 32
  let d : BitVec 32 := (x32 <<< 4) + (BitVec.ofNat 32 1665)
  let q : BitVec 32 := (d * (BitVec.ofNat 32 40317)) >>> 27
  (q &&& (BitVec.ofNat 32 15)).truncate 8

def compress4Reference (x : BitVec 16) : BitVec 8 :=
  let x32 : BitVec 32 := x.zeroExtend 32
  let q : BitVec 32 := (x32 * (BitVec.ofNat 32 32) + (BitVec.ofNat 32 3329)) / (BitVec.ofNat 32 6658)
  (q &&& (BitVec.ofNat 32 15)).truncate 8

-- Constant-time 8-word GF(2) row XOR block (basis for McEliece and HQC bit-matrix ops).
def gf2XorBlock8 (dst src : Vector (BitVec 64) 8) : Vector (BitVec 64) 8 :=
  Vector.ofFn fun i => dst.get i ^^^ src.get i

def rotl64 (x : BitVec 64) (n : Nat) : BitVec 64 :=
  BitVec.rotateLeft x n

-- Full 5x5 lane Keccak-f[1600] single round specification (FIPS 202 Section 3.2).
def keccakF1600Round (a : Vector (BitVec 64) 25) (rc : BitVec 64) : Vector (BitVec 64) 25 :=
  let c0 := a[0] ^^^ a[5] ^^^ a[10] ^^^ a[15] ^^^ a[20]
  let c1 := a[1] ^^^ a[6] ^^^ a[11] ^^^ a[16] ^^^ a[21]
  let c2 := a[2] ^^^ a[7] ^^^ a[12] ^^^ a[17] ^^^ a[22]
  let c3 := a[3] ^^^ a[8] ^^^ a[13] ^^^ a[18] ^^^ a[23]
  let c4 := a[4] ^^^ a[9] ^^^ a[14] ^^^ a[19] ^^^ a[24]
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  let b0 := a[0] ^^^ d0
  let b10 := rotl64 (a[1] ^^^ d1) 1
  let b20 := rotl64 (a[2] ^^^ d2) 62
  let b5 := rotl64 (a[3] ^^^ d3) 28
  let b15 := rotl64 (a[4] ^^^ d4) 27
  let b16 := rotl64 (a[5] ^^^ d0) 36
  let b1 := rotl64 (a[6] ^^^ d1) 44
  let b11 := rotl64 (a[7] ^^^ d2) 6
  let b21 := rotl64 (a[8] ^^^ d3) 55
  let b6 := rotl64 (a[9] ^^^ d4) 20
  let b7 := rotl64 (a[10] ^^^ d0) 3
  let b17 := rotl64 (a[11] ^^^ d1) 10
  let b2 := rotl64 (a[12] ^^^ d2) 43
  let b12 := rotl64 (a[13] ^^^ d3) 25
  let b22 := rotl64 (a[14] ^^^ d4) 39
  let b23 := rotl64 (a[15] ^^^ d0) 41
  let b8 := rotl64 (a[16] ^^^ d1) 45
  let b18 := rotl64 (a[17] ^^^ d2) 15
  let b3 := rotl64 (a[18] ^^^ d3) 21
  let b13 := rotl64 (a[19] ^^^ d4) 8
  let b14 := rotl64 (a[20] ^^^ d0) 18
  let b24 := rotl64 (a[21] ^^^ d1) 2
  let b9 := rotl64 (a[22] ^^^ d2) 61
  let b19 := rotl64 (a[23] ^^^ d3) 56
  let b4 := rotl64 (a[24] ^^^ d4) 14
  Vector.mk #[
    b0 ^^^ (BitVec.not b1 &&& b2) ^^^ rc, b1 ^^^ (BitVec.not b2 &&& b3), b2 ^^^ (BitVec.not b3 &&& b4), b3 ^^^ (BitVec.not b4 &&& b0), b4 ^^^ (BitVec.not b0 &&& b1),
    b5 ^^^ (BitVec.not b6 &&& b7), b6 ^^^ (BitVec.not b7 &&& b8), b7 ^^^ (BitVec.not b8 &&& b9), b8 ^^^ (BitVec.not b9 &&& b5), b9 ^^^ (BitVec.not b5 &&& b6),
    b10 ^^^ (BitVec.not b11 &&& b12), b11 ^^^ (BitVec.not b12 &&& b13), b12 ^^^ (BitVec.not b13 &&& b14), b13 ^^^ (BitVec.not b14 &&& b10), b14 ^^^ (BitVec.not b10 &&& b11),
    b15 ^^^ (BitVec.not b16 &&& b17), b16 ^^^ (BitVec.not b17 &&& b18), b17 ^^^ (BitVec.not b18 &&& b19), b18 ^^^ (BitVec.not b19 &&& b15), b19 ^^^ (BitVec.not b15 &&& b16),
    b20 ^^^ (BitVec.not b21 &&& b22), b21 ^^^ (BitVec.not b22 &&& b23), b22 ^^^ (BitVec.not b23 &&& b24), b23 ^^^ (BitVec.not b24 &&& b20), b24 ^^^ (BitVec.not b20 &&& b21)
  ] rfl

theorem montgomeryReduce_correct (a : BitVec 32)
    (hlo : BitVec.sle (BitVec.ofInt 32 (-109084672)) a)
    (hhi : BitVec.slt a (BitVec.ofNat 32 109084672)) :
    let r := montgomeryReduce a
    let r64 := r.signExtend 64
    let a64 := a.signExtend 64
    BitVec.slt (BitVec.ofInt 16 (-3329)) r &&
    BitVec.slt r (BitVec.ofNat 16 3329) &&
    (BitVec.srem (r64 * (BitVec.ofNat 64 65536) - a64) (BitVec.ofNat 64 3329) == BitVec.ofNat 64 0) := by
  bv_decide

theorem barrettReduce_correct (a : BitVec 16) :
    let r := barrettReduce a
    let r32 := r.signExtend 32
    let a32 := a.signExtend 32
    BitVec.sle (BitVec.ofInt 16 (-1664)) r &&
    BitVec.sle r (BitVec.ofNat 16 1664) &&
    (BitVec.srem (a32 - r32) (BitVec.ofNat 32 3329) == BitVec.ofNat 32 0) := by
  bv_decide

theorem compress4_correct (x : BitVec 16) (hx : BitVec.ult x (BitVec.ofNat 16 3329)) :
    BitVec.ult (compress4 x) (BitVec.ofNat 8 16) &&
    (compress4 x == compress4Reference x) := by
  bv_decide

theorem gf2XorBlock8_involution (dst src : Vector (BitVec 64) 8) :
    gf2XorBlock8 (gf2XorBlock8 dst src) src = dst := by
  ext i hi
  simp [gf2XorBlock8]
  bv_decide

theorem keccakF1600Round_zero_state (rc : BitVec 64) :
    (keccakF1600Round (Vector.replicate 25 (BitVec.ofNat 64 0)) rc)[0] = rc := by
  simp [keccakF1600Round, rotl64]

theorem keccakF1600Round_two_round_diffusion :
    let r1 := keccakF1600Round (Vector.replicate 25 (BitVec.ofNat 64 0)) (BitVec.ofNat 64 1)
    let r2 := keccakF1600Round r1 (BitVec.ofNat 64 32898)
    r2[1] != BitVec.ofNat 64 0 && r2[10] != BitVec.ofNat 64 0 := by
  decide

#print axioms montgomeryReduce_correct
#print axioms barrettReduce_correct
#print axioms compress4_correct
#print axioms gf2XorBlock8_involution
#print axioms keccakF1600Round_zero_state
#print axioms keccakF1600Round_two_round_diffusion

end Spec
