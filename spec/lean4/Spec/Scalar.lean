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

-- ML-KEM canonical reduction to [0, q-1] from any int16.
def mlkemCanonicalize (a : BitVec 16) : BitVec 16 :=
  let a32 : BitVec 32 := a.signExtend 32
  let t : BitVec 32 := ((BitVec.ofNat 32 20159) * a32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
  let r : BitVec 32 := a32 - t * (BitVec.ofNat 32 3329)
  let canon : BitVec 32 := r + (r.sshiftRight 31 &&& (BitVec.ofNat 32 3329))
  canon.truncate 16

-- FIPS 203 Compress_1 / Decompress_1.
def compress1 (x : BitVec 16) : BitVec 8 :=
  let d : BitVec 32 := (x.zeroExtend 32 <<< 1) + (BitVec.ofNat 32 1665)
  (((d * (BitVec.ofNat 32 40317)) >>> 27) &&& (BitVec.ofNat 32 1)).truncate 8

def compress1Reference (x : BitVec 16) : BitVec 8 :=
  let x32 : BitVec 32 := x.zeroExtend 32
  (((x32 * (BitVec.ofNat 32 4) + (BitVec.ofNat 32 3329)) / (BitVec.ofNat 32 6658)) &&& (BitVec.ofNat 32 1)).truncate 8

def decompress1 (y : BitVec 8) : BitVec 16 :=
  (y.zeroExtend 16 &&& (BitVec.ofNat 16 1)) * (BitVec.ofNat 16 1665)

def decompress1Reference (y : BitVec 8) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329) * (BitVec.ofNat 32 2) + (BitVec.ofNat 32 2)) / (BitVec.ofNat 32 4))).truncate 16

-- FIPS 203 Compress_4 / Decompress_4.
def compress4 (x : BitVec 16) : BitVec 8 :=
  let x32 : BitVec 32 := x.zeroExtend 32
  let d : BitVec 32 := (x32 <<< 4) + (BitVec.ofNat 32 1665)
  let q : BitVec 32 := (d * (BitVec.ofNat 32 40317)) >>> 27
  (q &&& (BitVec.ofNat 32 15)).truncate 8

def compress4Reference (x : BitVec 16) : BitVec 8 :=
  let x32 : BitVec 32 := x.zeroExtend 32
  let q : BitVec 32 := (x32 * (BitVec.ofNat 32 32) + (BitVec.ofNat 32 3329)) / (BitVec.ofNat 32 6658)
  (q &&& (BitVec.ofNat 32 15)).truncate 8

def decompress4 (y : BitVec 8) : BitVec 16 :=
  let y32 : BitVec 32 := y.zeroExtend 32
  (((y32 * (BitVec.ofNat 32 3329)) + (BitVec.ofNat 32 8)) >>> 4).truncate 16

def decompress4Reference (y : BitVec 8) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329) * (BitVec.ofNat 32 2) + (BitVec.ofNat 32 16)) / (BitVec.ofNat 32 32))).truncate 16

-- FIPS 203 Compress_5 / Decompress_5.
def compress5 (x : BitVec 16) : BitVec 8 :=
  let d : BitVec 64 := (x.zeroExtend 64 <<< 5) + (BitVec.ofNat 64 1665)
  (((d * (BitVec.ofNat 64 80635)) >>> 28) &&& (BitVec.ofNat 64 31)).truncate 8

def compress5Reference (x : BitVec 16) : BitVec 8 :=
  let x64 : BitVec 64 := x.zeroExtend 64
  (((x64 * (BitVec.ofNat 64 64) + (BitVec.ofNat 64 3329)) / (BitVec.ofNat 64 6658)) &&& (BitVec.ofNat 64 31)).truncate 8

def decompress5 (y : BitVec 8) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329)) + (BitVec.ofNat 32 16)) >>> 5).truncate 16

def decompress5Reference (y : BitVec 8) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329) * (BitVec.ofNat 32 2) + (BitVec.ofNat 32 32)) / (BitVec.ofNat 32 64))).truncate 16

-- FIPS 203 Compress_10 / Decompress_10.
def compress10 (x : BitVec 16) : BitVec 16 :=
  let x64 : BitVec 64 := x.zeroExtend 64
  let d : BitVec 64 := (x64 <<< 10) + (BitVec.ofNat 64 1665)
  let q : BitVec 64 := (d * (BitVec.ofNat 64 1290167)) >>> 32
  (q &&& (BitVec.ofNat 64 1023)).truncate 16

def compress10Reference (x : BitVec 16) : BitVec 16 :=
  let x64 : BitVec 64 := x.zeroExtend 64
  let q : BitVec 64 := (x64 * (BitVec.ofNat 64 2048) + (BitVec.ofNat 64 3329)) / (BitVec.ofNat 64 6658)
  (q &&& (BitVec.ofNat 64 1023)).truncate 16

def decompress10 (y : BitVec 16) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329)) + (BitVec.ofNat 32 512)) >>> 10).truncate 16

def decompress10Reference (y : BitVec 16) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329) * (BitVec.ofNat 32 2) + (BitVec.ofNat 32 1024)) / (BitVec.ofNat 32 2048))).truncate 16

-- FIPS 203 Compress_11 / Decompress_11.
def compress11 (x : BitVec 16) : BitVec 16 :=
  let d : BitVec 64 := (x.zeroExtend 64 <<< 11) + (BitVec.ofNat 64 1665)
  (((d * (BitVec.ofNat 64 5160669)) >>> 34) &&& (BitVec.ofNat 64 2047)).truncate 16

def compress11Reference (x : BitVec 16) : BitVec 16 :=
  let x64 : BitVec 64 := x.zeroExtend 64
  (((x64 * (BitVec.ofNat 64 4096) + (BitVec.ofNat 64 3329)) / (BitVec.ofNat 64 6658)) &&& (BitVec.ofNat 64 2047)).truncate 16

def decompress11 (y : BitVec 16) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329)) + (BitVec.ofNat 32 1024)) >>> 11).truncate 16

def decompress11Reference (y : BitVec 16) : BitVec 16 :=
  (((y.zeroExtend 32 * (BitVec.ofNat 32 3329) * (BitVec.ofNat 32 2) + (BitVec.ofNat 32 2048)) / (BitVec.ofNat 32 4096))).truncate 16

-- FIPS 204 ML-DSA Montgomery reduction: q = 8380417, qinv = 58728449 = q^-1 mod 2^32.
-- Precondition: -2^31 * q <= a < 2^31 * q (i.e. [-17996808470921216, 17996808470921215]).
def mldsaMontgomeryReduce (a : BitVec 64) : BitVec 32 :=
  let a32 : BitVec 32 := a.truncate 32
  let t : BitVec 32 := a32 * (BitVec.ofNat 32 58728449)
  let t64 : BitVec 64 := t.signExtend 64
  let diff : BitVec 64 := a - t64 * (BitVec.ofNat 64 8380417)
  (diff.sshiftRight 32).truncate 32

-- FIPS 204 ML-DSA centered reduction mod 8380417 for a in [-2^31, 2143289343].
-- Exact image: [-6283009, 6283008] (minimum -6283009 attained at a = -2143289344).
def mldsaReduce32 (a : BitVec 32) : BitVec 32 :=
  let t : BitVec 32 := (a + ((BitVec.ofNat 32 1) <<< 22)).sshiftRight 23
  (a.signExtend 64 - t.signExtend 64 * (BitVec.ofNat 64 8380417)).truncate 32

-- FIPS 204 ML-DSA canonical reduction to [0, q-1] for a in [-2^31, 2143289343].
def mldsaFreeze (a : BitVec 32) : BitVec 32 :=
  let t : BitVec 32 := (a + ((BitVec.ofNat 32 1) <<< 22)).sshiftRight 23
  let r : BitVec 64 := a.signExtend 64 - t.signExtend 64 * (BitVec.ofNat 64 8380417)
  let canon : BitVec 64 := r + (r.sshiftRight 63 &&& (BitVec.ofNat 64 8380417))
  canon.truncate 32

-- FIPS 204 Power2Round packed as (uint64(a1) << 32) | uint64(uint32(a0)).
def mldsaPower2RoundPacked (a : BitVec 32) : BitVec 64 :=
  let a1 : BitVec 32 := (a + (BitVec.ofNat 32 4095)) >>> 13
  let a0 : BitVec 64 := a.zeroExtend 64 - (a1.zeroExtend 64 <<< 13)
  (a1.zeroExtend 64 <<< 32) ||| (a0.truncate 32).zeroExtend 64

-- FIPS 204 Algorithm 36 exact reference specification for Decompose(r, gamma2) in 32-bit arithmetic.
def mldsaDecomposeReference (r : BitVec 32) (gamma2 : BitVec 32) : BitVec 64 :=
  let twoG : BitVec 32 := gamma2 <<< 1
  let rem : BitVec 32 := r % twoG
  let r0Base : BitVec 32 := if BitVec.ult gamma2 rem then rem - twoG else rem
  let diff : BitVec 32 := r - r0Base
  if diff == BitVec.ofNat 32 8380416 then
    let r0Wrap : BitVec 32 := r0Base - (BitVec.ofNat 32 1)
    r0Wrap.zeroExtend 64
  else
    let r1 : BitVec 32 := diff / twoG
    (r1.zeroExtend 64 <<< 32) ||| r0Base.zeroExtend 64

-- FIPS 204 Decompose (gamma2 = 95232) packed as (uint64(r1) << 32) | uint64(uint32(r0)).
def mldsaDecompose95232Packed (r : BitVec 32) : BitVec 64 :=
  let r64 : BitVec 64 := r.zeroExtend 64
  let t0 : BitVec 64 := (r64 + (BitVec.ofNat 64 127)).sshiftRight 7
  let a1raw : BitVec 64 := (t0 * (BitVec.ofNat 64 11275) + ((BitVec.ofNat 64 1) <<< 23)).sshiftRight 24
  let wmask : BitVec 64 := ((BitVec.ofNat 64 43) - a1raw).sshiftRight 63
  let a1 : BitVec 64 := a1raw ^^^ (wmask &&& a1raw)
  let a0raw : BitVec 64 := r64 - a1 * (BitVec.ofNat 64 190464)
  let qmask : BitVec 64 := ((BitVec.ofNat 64 4190208) - a0raw).sshiftRight 63
  let a0 : BitVec 64 := a0raw - (qmask &&& (BitVec.ofNat 64 8380417))
  (a1 <<< 32) ||| (a0.truncate 32).zeroExtend 64

-- FIPS 204 Decompose (gamma2 = 261888) packed as (uint64(r1) << 32) | uint64(uint32(r0)).
def mldsaDecompose261888Packed (r : BitVec 32) : BitVec 64 :=
  let r64 : BitVec 64 := r.zeroExtend 64
  let t0 : BitVec 64 := (r64 + (BitVec.ofNat 64 127)).sshiftRight 7
  let a1 : BitVec 64 := ((t0 * (BitVec.ofNat 64 1025) + ((BitVec.ofNat 64 1) <<< 21)).sshiftRight 22) &&& (BitVec.ofNat 64 15)
  let a0raw : BitVec 64 := r64 - a1 * (BitVec.ofNat 64 523776)
  let qmask : BitVec 64 := ((BitVec.ofNat 64 4190208) - a0raw).sshiftRight 63
  let a0 : BitVec 64 := a0raw - (qmask &&& (BitVec.ofNat 64 8380417))
  (a1 <<< 32) ||| (a0.truncate 32).zeroExtend 64

-- FIPS 204 Algorithm 40 exact reference specification for UseHint(h, r, gamma2, m).
def mldsaUseHintReference (hint : BitVec 8) (r : BitVec 32) (gamma2 m : BitVec 32) : BitVec 32 :=
  let p := mldsaDecomposeReference r gamma2
  let r1 : BitVec 32 := (p >>> 32).truncate 32
  let r0 : BitVec 32 := p.truncate 32
  if (hint &&& BitVec.ofNat 8 1) == BitVec.ofNat 8 0 then
    r1
  else if BitVec.slt (BitVec.ofNat 32 0) r0 then
    (r1 + BitVec.ofNat 32 1) % m
  else
    (r1 + m - BitVec.ofNat 32 1) % m

-- FIPS 204 UseHint (gamma2 = 95232).
def mldsaUseHint95232 (hint : BitVec 8) (r : BitVec 32) : BitVec 32 :=
  let p := mldsaDecompose95232Packed r
  let a1 : BitVec 64 := (p >>> 32)
  let a0 : BitVec 64 := (p.truncate 32).signExtend 64
  let posMask : BitVec 64 := ((BitVec.ofNat 64 0) - a0).sshiftRight 63
  let notPos : BitVec 64 := posMask ^^^ (BitVec.ofInt 64 (-1))
  let inc0 : BitVec 64 := a1 + (BitVec.ofNat 64 1)
  let incM : BitVec 64 := ((BitVec.ofNat 64 43) - inc0).sshiftRight 63
  let inc : BitVec 64 := inc0 ^^^ (incM &&& inc0)
  let dec0 : BitVec 64 := a1 - (BitVec.ofNat 64 1)
  let dec : BitVec 64 := dec0 + (dec0.sshiftRight 63 &&& (BitVec.ofNat 64 44))
  let adj : BitVec 64 := (inc &&& posMask) ||| (dec &&& notPos)
  let hBit : BitVec 64 := hint.zeroExtend 64 &&& (BitVec.ofNat 64 1)
  let hMask : BitVec 64 := (BitVec.ofNat 64 0) - hBit
  let notH : BitVec 64 := hMask ^^^ (BitVec.ofInt 64 (-1))
  ((adj &&& hMask) ||| (a1 &&& notH)).truncate 32

-- FIPS 204 UseHint (gamma2 = 261888).
def mldsaUseHint261888 (hint : BitVec 8) (r : BitVec 32) : BitVec 32 :=
  let p := mldsaDecompose261888Packed r
  let a1 : BitVec 64 := (p >>> 32)
  let a0 : BitVec 64 := (p.truncate 32).signExtend 64
  let posMask : BitVec 64 := ((BitVec.ofNat 64 0) - a0).sshiftRight 63
  let notPos : BitVec 64 := posMask ^^^ (BitVec.ofInt 64 (-1))
  let inc : BitVec 64 := (a1 + (BitVec.ofNat 64 1)) &&& (BitVec.ofNat 64 15)
  let dec : BitVec 64 := (a1 - (BitVec.ofNat 64 1)) &&& (BitVec.ofNat 64 15)
  let adj : BitVec 64 := (inc &&& posMask) ||| (dec &&& notPos)
  let hBit : BitVec 64 := hint.zeroExtend 64 &&& (BitVec.ofNat 64 1)
  let hMask : BitVec 64 := (BitVec.ofNat 64 0) - hBit
  let notH : BitVec 64 := hMask ^^^ (BitVec.ofInt 64 (-1))
  ((adj &&& hMask) ||| (a1 &&& notH)).truncate 32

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
    let r32 := r.signExtend 32
    let t32 := ((a.truncate 16) * mlkemQInv).signExtend 32
    BitVec.slt (BitVec.ofInt 16 (-3329)) r &&
    BitVec.slt r (BitVec.ofNat 16 3329) &&
    ((r32 <<< 16) - a == -(t32 * (BitVec.ofNat 32 3329))) := by
  simp only [montgomeryReduce, mlkemQInv]
  bv_decide

theorem barrettReduce_correct (a : BitVec 16) :
    let r := barrettReduce a
    let r32 := r.signExtend 32
    let a32 := a.signExtend 32
    let t := ((BitVec.ofNat 32 20159) * a32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
    BitVec.sle (BitVec.ofInt 16 (-1664)) r &&
    BitVec.sle r (BitVec.ofNat 16 1664) &&
    (a32 - r32 == t * (BitVec.ofNat 32 3329)) := by
  simp only [barrettReduce]
  bv_decide

theorem mlkemCanonicalize_correct (a : BitVec 16) :
    let r := mlkemCanonicalize a
    let r32 := r.zeroExtend 32
    let a32 := a.signExtend 32
    let t := ((BitVec.ofNat 32 20159) * a32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
    BitVec.ult r (BitVec.ofNat 16 3329) &&
    ((a32 - r32 == t * (BitVec.ofNat 32 3329)) ||
     (a32 - r32 == (t - BitVec.ofNat 32 1) * (BitVec.ofNat 32 3329))) := by
  simp only [mlkemCanonicalize]
  bv_decide

def mlkemPack12Pair (t0 t1 : BitVec 16) : BitVec 32 :=
  let m0 := t0.zeroExtend 32 &&& BitVec.ofNat 32 4095
  let m1 := t1.zeroExtend 32 &&& BitVec.ofNat 32 4095
  m0 ||| (m1 <<< 12)

theorem mlkemPack12Pair_roundtrip (t0 t1 : BitVec 16)
    (h0 : BitVec.ult t0 (BitVec.ofNat 16 3329))
    (h1 : BitVec.ult t1 (BitVec.ofNat 16 3329)) :
    let p := mlkemPack12Pair t0 t1
    let b0 := p &&& BitVec.ofNat 32 255
    let b1 := (p >>> 8) &&& BitVec.ofNat 32 255
    let b2 := (p >>> 16) &&& BitVec.ofNat 32 255
    let d0 := (b0 ||| ((b1 &&& BitVec.ofNat 32 15) <<< 8)).truncate 16
    let d1 := ((b1 >>> 4) ||| (b2 <<< 4)).truncate 16
    (d0 == t0) && (d1 == t1) && BitVec.ult p (BitVec.ofNat 32 16777216) := by
  simp only [mlkemPack12Pair]
  bv_decide

theorem compress1_correct (x : BitVec 16) (hx : BitVec.ult x (BitVec.ofNat 16 3329)) :
    BitVec.ult (compress1 x) (BitVec.ofNat 8 2) &&
    (compress1 x == compress1Reference x) := by
  simp only [compress1, compress1Reference]
  bv_decide

theorem decompress1_correct (y : BitVec 8) (hy : BitVec.ult y (BitVec.ofNat 8 2)) :
    BitVec.ult (decompress1 y) (BitVec.ofNat 16 3329) &&
    (decompress1 y == decompress1Reference y) := by
  simp only [decompress1, decompress1Reference]
  bv_decide

theorem compress4_correct (x : BitVec 16) (hx : BitVec.ult x (BitVec.ofNat 16 3329)) :
    BitVec.ult (compress4 x) (BitVec.ofNat 8 16) &&
    (compress4 x == compress4Reference x) := by
  simp only [compress4, compress4Reference]
  bv_decide

theorem decompress4_correct (y : BitVec 8) (hy : BitVec.ult y (BitVec.ofNat 8 16)) :
    BitVec.ult (decompress4 y) (BitVec.ofNat 16 3329) &&
    (decompress4 y == decompress4Reference y) := by
  simp only [decompress4, decompress4Reference]
  bv_decide

theorem compress5_correct (x : BitVec 16) (hx : BitVec.ult x (BitVec.ofNat 16 3329)) :
    BitVec.ult (compress5 x) (BitVec.ofNat 8 32) &&
    (compress5 x == compress5Reference x) := by
  simp only [compress5, compress5Reference]
  bv_decide

theorem decompress5_correct (y : BitVec 8) (hy : BitVec.ult y (BitVec.ofNat 8 32)) :
    BitVec.ult (decompress5 y) (BitVec.ofNat 16 3329) &&
    (decompress5 y == decompress5Reference y) := by
  simp only [decompress5, decompress5Reference]
  bv_decide

theorem compress10_correct (x : BitVec 16) (hx : BitVec.ult x (BitVec.ofNat 16 3329)) :
    BitVec.ult (compress10 x) (BitVec.ofNat 16 1024) &&
    (compress10 x == compress10Reference x) := by
  simp only [compress10, compress10Reference]
  bv_decide

theorem decompress10_correct (y : BitVec 16) (hy : BitVec.ult y (BitVec.ofNat 16 1024)) :
    BitVec.ult (decompress10 y) (BitVec.ofNat 16 3329) &&
    (decompress10 y == decompress10Reference y) := by
  simp only [decompress10, decompress10Reference]
  bv_decide

theorem compress11_correct (x : BitVec 16) (hx : BitVec.ult x (BitVec.ofNat 16 3329)) :
    BitVec.ult (compress11 x) (BitVec.ofNat 16 2048) &&
    (compress11 x == compress11Reference x) := by
  simp only [compress11, compress11Reference]
  bv_decide

theorem decompress11_correct (y : BitVec 16) (hy : BitVec.ult y (BitVec.ofNat 16 2048)) :
    BitVec.ult (decompress11 y) (BitVec.ofNat 16 3329) &&
    (decompress11 y == decompress11Reference y) := by
  simp only [decompress11, decompress11Reference]
  bv_decide

private theorem mldsaQ_mul_inv :
    (BitVec.ofNat 32 58728449) * (BitVec.ofNat 32 8380417) = BitVec.ofNat 32 1 := by
  decide

private theorem mldsaMontgomeryReduce_step (a : BitVec 64) (t : BitVec 32)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-17996808470921216)) a)
    (hhi : BitVec.slt a (BitVec.ofNat 64 17996808470921216))
    (hlow : t * (BitVec.ofNat 32 8380417) = a.truncate 32) :
    let t64 := t.signExtend 64
    let diff := a - t64 * (BitVec.ofNat 64 8380417)
    let r := (diff.sshiftRight 32).truncate 32
    let r64 := r.signExtend 64
    BitVec.slt (BitVec.ofInt 32 (-8380417)) r &&
    BitVec.slt r (BitVec.ofNat 32 8380417) &&
    ((r64 <<< 32) - a == -(t64 * (BitVec.ofNat 64 8380417))) := by
  bv_decide (config := { timeout := 60 })

theorem mldsaMontgomeryReduce_correct (a : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-17996808470921216)) a)
    (hhi : BitVec.slt a (BitVec.ofNat 64 17996808470921216)) :
    let r := mldsaMontgomeryReduce a
    let r64 := r.signExtend 64
    let t64 := ((a.truncate 32) * (BitVec.ofNat 32 58728449)).signExtend 64
    BitVec.slt (BitVec.ofInt 32 (-8380417)) r &&
    BitVec.slt r (BitVec.ofNat 32 8380417) &&
    ((r64 <<< 32) - a == -(t64 * (BitVec.ofNat 64 8380417))) := by
  have hlow : ((a.truncate 32) * (BitVec.ofNat 32 58728449)) * (BitVec.ofNat 32 8380417) = a.truncate 32 := by
    rw [BitVec.mul_assoc, mldsaQ_mul_inv, BitVec.mul_one]
  exact mldsaMontgomeryReduce_step a ((a.truncate 32) * (BitVec.ofNat 32 58728449)) hlo hhi hlow

theorem mldsaReduce32_correct (a : BitVec 32)
    (hhi : BitVec.sle a (BitVec.ofNat 32 2143289343)) :
    let r := mldsaReduce32 a
    let r64 := r.signExtend 64
    let a64 := a.signExtend 64
    let t64 := ((a + ((BitVec.ofNat 32 1) <<< 22)).sshiftRight 23).signExtend 64
    BitVec.sle (BitVec.ofInt 32 (-6283009)) r &&
    BitVec.sle r (BitVec.ofNat 32 6283008) &&
    (a64 - r64 == t64 * (BitVec.ofNat 64 8380417)) := by
  simp only [mldsaReduce32]
  bv_decide

theorem mldsaFreeze_correct (a : BitVec 32)
    (hhi : BitVec.sle a (BitVec.ofNat 32 2143289343)) :
    let r := mldsaFreeze a
    let r64 := r.zeroExtend 64
    let a64 := a.signExtend 64
    let t64 := ((a + ((BitVec.ofNat 32 1) <<< 22)).sshiftRight 23).signExtend 64
    BitVec.ult r (BitVec.ofNat 32 8380417) &&
    ((a64 - r64 == t64 * (BitVec.ofNat 64 8380417)) ||
     (a64 - r64 == (t64 - BitVec.ofNat 64 1) * (BitVec.ofNat 64 8380417))) := by
  simp only [mldsaFreeze]
  bv_decide

theorem mldsaPower2RoundPacked_correct (a : BitVec 32)
    (ha : BitVec.ult a (BitVec.ofNat 32 8380417)) :
    let p := mldsaPower2RoundPacked a
    let a1 : BitVec 32 := (p >>> 32).truncate 32
    let a0 : BitVec 32 := p.truncate 32
    ((a1 <<< 13) + a0 == a) &&
    BitVec.ult a1 (BitVec.ofNat 32 1024) &&
    BitVec.sle (BitVec.ofInt 32 (-4095)) a0 &&
    BitVec.sle a0 (BitVec.ofNat 32 4096) := by
  simp only [mldsaPower2RoundPacked]
  bv_decide

theorem mldsaDecompose95232Packed_correct (r : BitVec 32)
    (hr : BitVec.ult r (BitVec.ofNat 32 8380417)) :
    let p := mldsaDecompose95232Packed r
    let r1 : BitVec 64 := p >>> 32
    let r0 : BitVec 64 := (p.truncate 32).signExtend 64
    let r64 := r.zeroExtend 64
    (p == mldsaDecomposeReference r (BitVec.ofNat 32 95232)) &&
    BitVec.ult r1 (BitVec.ofNat 64 44) &&
    BitVec.sle (BitVec.ofInt 64 (-95232)) r0 &&
    BitVec.sle r0 (BitVec.ofNat 64 95232) &&
    ((r1 == BitVec.ofNat 64 0) || BitVec.slt (BitVec.ofInt 64 (-95232)) r0) &&
    ((r1 * (BitVec.ofNat 64 190464) + r0 == r64) ||
     (r1 * (BitVec.ofNat 64 190464) + r0 + (BitVec.ofNat 64 8380417) == r64)) := by
  simp only [mldsaDecompose95232Packed, mldsaDecomposeReference]
  bv_decide

theorem mldsaDecompose261888Packed_correct (r : BitVec 32)
    (hr : BitVec.ult r (BitVec.ofNat 32 8380417)) :
    let p := mldsaDecompose261888Packed r
    let r1 : BitVec 64 := p >>> 32
    let r0 : BitVec 64 := (p.truncate 32).signExtend 64
    let r64 := r.zeroExtend 64
    (p == mldsaDecomposeReference r (BitVec.ofNat 32 261888)) &&
    BitVec.ult r1 (BitVec.ofNat 64 16) &&
    BitVec.sle (BitVec.ofInt 64 (-261888)) r0 &&
    BitVec.sle r0 (BitVec.ofNat 64 261888) &&
    ((r1 == BitVec.ofNat 64 0) || BitVec.slt (BitVec.ofInt 64 (-261888)) r0) &&
    ((r1 * (BitVec.ofNat 64 523776) + r0 == r64) ||
     (r1 * (BitVec.ofNat 64 523776) + r0 + (BitVec.ofNat 64 8380417) == r64)) := by
  simp only [mldsaDecompose261888Packed, mldsaDecomposeReference]
  bv_decide

theorem mldsaUseHint95232_correct (hint : BitVec 8) (r : BitVec 32)
    (hh : BitVec.ult hint (BitVec.ofNat 8 2))
    (hr : BitVec.ult r (BitVec.ofNat 32 8380417)) :
    BitVec.ult (mldsaUseHint95232 hint r) (BitVec.ofNat 32 44) &&
    (mldsaUseHint95232 hint r == mldsaUseHintReference hint r (BitVec.ofNat 32 95232) (BitVec.ofNat 32 44)) := by
  simp only [mldsaUseHint95232, mldsaDecompose95232Packed, mldsaUseHintReference, mldsaDecomposeReference]
  bv_decide

theorem mldsaUseHint261888_correct (hint : BitVec 8) (r : BitVec 32)
    (hh : BitVec.ult hint (BitVec.ofNat 8 2))
    (hr : BitVec.ult r (BitVec.ofNat 32 8380417)) :
    BitVec.ult (mldsaUseHint261888 hint r) (BitVec.ofNat 32 16) &&
    (mldsaUseHint261888 hint r == mldsaUseHintReference hint r (BitVec.ofNat 32 261888) (BitVec.ofNat 32 16)) := by
  simp only [mldsaUseHint261888, mldsaDecompose261888Packed, mldsaUseHintReference, mldsaDecomposeReference]
  bv_decide

private theorem list_len8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

theorem gf2XorBlock8_involution (dst src : Vector (BitVec 64) 8) :
    gf2XorBlock8 (gf2XorBlock8 dst src) src = dst := by
  rcases dst with ⟨⟨dl⟩, hdl⟩
  rcases src with ⟨⟨sl⟩, hsl⟩
  rcases list_len8 dl (by simpa using hdl) with ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩
  rcases list_len8 sl (by simpa using hsl) with ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩
  have h : gf2XorBlock8 (gf2XorBlock8 ⟨⟨[d0, d1, d2, d3, d4, d5, d6, d7]⟩, hdl⟩ ⟨⟨[s0, s1, s2, s3, s4, s5, s6, s7]⟩, hsl⟩)
             ⟨⟨[s0, s1, s2, s3, s4, s5, s6, s7]⟩, hsl⟩ =
           ⟨⟨[(d0 ^^^ s0) ^^^ s0, (d1 ^^^ s1) ^^^ s1, (d2 ^^^ s2) ^^^ s2, (d3 ^^^ s3) ^^^ s3,
              (d4 ^^^ s4) ^^^ s4, (d5 ^^^ s5) ^^^ s5, (d6 ^^^ s6) ^^^ s6, (d7 ^^^ s7) ^^^ s7]⟩, rfl⟩ := rfl
  rw [h]
  have hx : ∀ (x y : BitVec 64), (x ^^^ y) ^^^ y = x := by
    intro x y
    bv_decide
  congr 1
  congr 1
  simp only [hx]

theorem keccakF1600Round_zero_state (rc : BitVec 64) :
    (keccakF1600Round (Vector.ofFn fun (_ : Fin 25) => BitVec.ofNat 64 0) rc)[0] = rc := by
  have h : (keccakF1600Round (Vector.ofFn fun (_ : Fin 25) => BitVec.ofNat 64 0) rc)[0] =
      BitVec.ofNat 64 0 ^^^ rc := rfl
  rw [h]
  bv_decide

theorem keccakF1600Round_two_round_diffusion :
    let r1 := keccakF1600Round (Vector.ofFn fun (_ : Fin 25) => BitVec.ofNat 64 0) (BitVec.ofNat 64 1)
    let r2 := keccakF1600Round r1 (BitVec.ofNat 64 32898)
    r2[1] != BitVec.ofNat 64 0 && r2[10] != BitVec.ofNat 64 0 := by
  decide

#print axioms montgomeryReduce_correct
#print axioms barrettReduce_correct
#print axioms mlkemCanonicalize_correct
#print axioms mlkemPack12Pair_roundtrip
#print axioms compress1_correct
#print axioms decompress1_correct
#print axioms compress4_correct
#print axioms decompress4_correct
#print axioms compress5_correct
#print axioms decompress5_correct
#print axioms compress10_correct
#print axioms decompress10_correct
#print axioms compress11_correct
#print axioms decompress11_correct
#print axioms mldsaMontgomeryReduce_correct
#print axioms mldsaReduce32_correct
#print axioms mldsaFreeze_correct
#print axioms mldsaPower2RoundPacked_correct
#print axioms mldsaDecompose95232Packed_correct
#print axioms mldsaDecompose261888Packed_correct
#print axioms mldsaUseHint95232_correct
#print axioms mldsaUseHint261888_correct
#print axioms gf2XorBlock8_involution
#print axioms keccakF1600Round_zero_state
#print axioms keccakF1600Round_two_round_diffusion

end Spec
