namespace Spec.GoModel.StdCrypto

-- =============================================================================
-- Internal Bit / Byte Encoding Helpers (Self-Contained, Total)
-- =============================================================================

private def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  let k := n % 32
  if k = 0 then x else (x >>> UInt32.ofNat k) ||| (x <<< UInt32.ofNat (32 - k))

private def rotr64 (x : UInt64) (n : Nat) : UInt64 :=
  let k := n % 64
  if k = 0 then x else (x >>> UInt64.ofNat k) ||| (x <<< UInt64.ofNat (64 - k))

private def getBE32 (a : Array UInt8) (off : Nat) : UInt32 :=
  ((a.getD off 0).toUInt32 <<< 24)
    ||| ((a.getD (off + 1) 0).toUInt32 <<< 16)
    ||| ((a.getD (off + 2) 0).toUInt32 <<< 8)
    ||| (a.getD (off + 3) 0).toUInt32

private def getBE64 (a : Array UInt8) (off : Nat) : UInt64 :=
  ((a.getD off 0).toUInt64 <<< 56)
    ||| ((a.getD (off + 1) 0).toUInt64 <<< 48)
    ||| ((a.getD (off + 2) 0).toUInt64 <<< 40)
    ||| ((a.getD (off + 3) 0).toUInt64 <<< 32)
    ||| ((a.getD (off + 4) 0).toUInt64 <<< 24)
    ||| ((a.getD (off + 5) 0).toUInt64 <<< 16)
    ||| ((a.getD (off + 6) 0).toUInt64 <<< 8)
    ||| (a.getD (off + 7) 0).toUInt64

private def pushBE64 (a : Array UInt8) (v : UInt64) : Array UInt8 :=
  a.push (v >>> 56).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

-- =============================================================================
-- 1. FIPS 180-4 SHA-256
-- =============================================================================

private structure Sha256State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

private structure Sha256Window where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

private def sha256IV : Sha256State :=
  { h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a,
    h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19 }

private def sha256K : List UInt32 :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

private def sha256LoadWindow (buf : Array UInt8) (off : Nat) : Sha256Window :=
  { w0 := getBE32 buf off,
    w1 := getBE32 buf (off + 4),
    w2 := getBE32 buf (off + 8),
    w3 := getBE32 buf (off + 12),
    w4 := getBE32 buf (off + 16),
    w5 := getBE32 buf (off + 20),
    w6 := getBE32 buf (off + 24),
    w7 := getBE32 buf (off + 28),
    w8 := getBE32 buf (off + 32),
    w9 := getBE32 buf (off + 36),
    w10 := getBE32 buf (off + 40),
    w11 := getBE32 buf (off + 44),
    w12 := getBE32 buf (off + 48),
    w13 := getBE32 buf (off + 52),
    w14 := getBE32 buf (off + 56),
    w15 := getBE32 buf (off + 60) }

private def sha256AdvanceWindow (w : Sha256Window) : Sha256Window :=
  let s0 := rotr32 w.w1 7 ^^^ rotr32 w.w1 18 ^^^ (w.w1 >>> 3)
  let s1 := rotr32 w.w14 17 ^^^ rotr32 w.w14 19 ^^^ (w.w14 >>> 10)
  let wNext := w.w0 + s0 + w.w9 + s1
  { w0 := w.w1, w1 := w.w2, w2 := w.w3, w3 := w.w4,
    w4 := w.w5, w5 := w.w6, w6 := w.w7, w7 := w.w8,
    w8 := w.w9, w9 := w.w10, w10 := w.w11, w11 := w.w12,
    w12 := w.w13, w13 := w.w14, w14 := w.w15, w15 := wNext }

private def sha256Rounds : List UInt32 → Sha256Window → Sha256State → Sha256State
  | [], _, st => st
  | k :: ks, w, st =>
    let bigS1 := rotr32 st.h4 6 ^^^ rotr32 st.h4 11 ^^^ rotr32 st.h4 25
    let ch := (st.h4 &&& st.h5) ^^^ ((~~~st.h4) &&& st.h6)
    let temp1 := st.h7 + bigS1 + ch + k + w.w0
    let bigS0 := rotr32 st.h0 2 ^^^ rotr32 st.h0 13 ^^^ rotr32 st.h0 22
    let maj := (st.h0 &&& st.h1) ^^^ (st.h0 &&& st.h2) ^^^ (st.h1 &&& st.h2)
    let temp2 := bigS0 + maj
    let st' : Sha256State :=
      { h0 := temp1 + temp2,
        h1 := st.h0,
        h2 := st.h1,
        h3 := st.h2,
        h4 := st.h3 + temp1,
        h5 := st.h4,
        h6 := st.h5,
        h7 := st.h6 }
    sha256Rounds ks (sha256AdvanceWindow w) st'

private def sha256Compress (st : Sha256State) (buf : Array UInt8) (off : Nat) : Sha256State :=
  let w := sha256LoadWindow buf off
  let r := sha256Rounds sha256K w st
  { h0 := st.h0 + r.h0,
    h1 := st.h1 + r.h1,
    h2 := st.h2 + r.h2,
    h3 := st.h3 + r.h3,
    h4 := st.h4 + r.h4,
    h5 := st.h5 + r.h5,
    h6 := st.h6 + r.h6,
    h7 := st.h7 + r.h7 }

private def sha256Pad (msg : Array UInt8) : Array UInt8 :=
  let bitLen : UInt64 := UInt64.ofNat (msg.size * 8)
  let rem := (msg.size + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let padded := (msg.push 0x80) ++ Array.mkArray padZeros 0
  pushBE64 padded bitLen

private def sha256Loop (buf : Array UInt8) : Nat → Nat → Sha256State → Sha256State
  | 0, _, st => st
  | blocks + 1, off, st => sha256Loop buf blocks (off + 64) (sha256Compress st buf off)

private def sha256EncodeState (st : Sha256State) : Array UInt8 :=
  #[ (st.h0 >>> 24).toUInt8, (st.h0 >>> 16).toUInt8, (st.h0 >>> 8).toUInt8, st.h0.toUInt8,
     (st.h1 >>> 24).toUInt8, (st.h1 >>> 16).toUInt8, (st.h1 >>> 8).toUInt8, st.h1.toUInt8,
     (st.h2 >>> 24).toUInt8, (st.h2 >>> 16).toUInt8, (st.h2 >>> 8).toUInt8, st.h2.toUInt8,
     (st.h3 >>> 24).toUInt8, (st.h3 >>> 16).toUInt8, (st.h3 >>> 8).toUInt8, st.h3.toUInt8,
     (st.h4 >>> 24).toUInt8, (st.h4 >>> 16).toUInt8, (st.h4 >>> 8).toUInt8, st.h4.toUInt8,
     (st.h5 >>> 24).toUInt8, (st.h5 >>> 16).toUInt8, (st.h5 >>> 8).toUInt8, st.h5.toUInt8,
     (st.h6 >>> 24).toUInt8, (st.h6 >>> 16).toUInt8, (st.h6 >>> 8).toUInt8, st.h6.toUInt8,
     (st.h7 >>> 24).toUInt8, (st.h7 >>> 16).toUInt8, (st.h7 >>> 8).toUInt8, st.h7.toUInt8 ]

/-- Full executable FIPS 180-4 SHA-256 returning a 32-byte digest. -/
def sha256 (msg : Array UInt8) : Array UInt8 :=
  let padded := sha256Pad msg
  let numBlocks := padded.size / 64
  let finalSt := sha256Loop padded numBlocks 0 sha256IV
  sha256EncodeState finalSt

-- =============================================================================
-- 2. FIPS 180-4 SHA-512
-- =============================================================================

private structure Sha512State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64

private structure Sha512Window where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  w8 : UInt64
  w9 : UInt64
  w10 : UInt64
  w11 : UInt64
  w12 : UInt64
  w13 : UInt64
  w14 : UInt64
  w15 : UInt64

private def sha512IV : Sha512State :=
  { h0 := 0x6a09e667f3bcc908, h1 := 0xbb67ae8584caa73b,
    h2 := 0x3c6ef372fe94f82b, h3 := 0xa54ff53a5f1d36f1,
    h4 := 0x510e527fade682d1, h5 := 0x9b05688c2b3e6c1f,
    h6 := 0x1f83d9abfb41bd6b, h7 := 0x5be0cd19137e2179 }

private def sha512K : List UInt64 :=
  [ 0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817 ]

private def sha512LoadWindow (buf : Array UInt8) (off : Nat) : Sha512Window :=
  { w0 := getBE64 buf off,
    w1 := getBE64 buf (off + 8),
    w2 := getBE64 buf (off + 16),
    w3 := getBE64 buf (off + 24),
    w4 := getBE64 buf (off + 32),
    w5 := getBE64 buf (off + 40),
    w6 := getBE64 buf (off + 48),
    w7 := getBE64 buf (off + 56),
    w8 := getBE64 buf (off + 64),
    w9 := getBE64 buf (off + 72),
    w10 := getBE64 buf (off + 80),
    w11 := getBE64 buf (off + 88),
    w12 := getBE64 buf (off + 96),
    w13 := getBE64 buf (off + 104),
    w14 := getBE64 buf (off + 112),
    w15 := getBE64 buf (off + 120) }

private def sha512AdvanceWindow (w : Sha512Window) : Sha512Window :=
  let s0 := rotr64 w.w1 1 ^^^ rotr64 w.w1 8 ^^^ (w.w1 >>> 7)
  let s1 := rotr64 w.w14 19 ^^^ rotr64 w.w14 61 ^^^ (w.w14 >>> 6)
  let wNext := w.w0 + s0 + w.w9 + s1
  { w0 := w.w1, w1 := w.w2, w2 := w.w3, w3 := w.w4,
    w4 := w.w5, w5 := w.w6, w6 := w.w7, w7 := w.w8,
    w8 := w.w9, w9 := w.w10, w10 := w.w11, w11 := w.w12,
    w12 := w.w13, w13 := w.w14, w14 := w.w15, w15 := wNext }

private def sha512Rounds : List UInt64 → Sha512Window → Sha512State → Sha512State
  | [], _, st => st
  | k :: ks, w, st =>
    let bigS1 := rotr64 st.h4 14 ^^^ rotr64 st.h4 18 ^^^ rotr64 st.h4 41
    let ch := (st.h4 &&& st.h5) ^^^ ((~~~st.h4) &&& st.h6)
    let temp1 := st.h7 + bigS1 + ch + k + w.w0
    let bigS0 := rotr64 st.h0 28 ^^^ rotr64 st.h0 34 ^^^ rotr64 st.h0 39
    let maj := (st.h0 &&& st.h1) ^^^ (st.h0 &&& st.h2) ^^^ (st.h1 &&& st.h2)
    let temp2 := bigS0 + maj
    let st' : Sha512State :=
      { h0 := temp1 + temp2,
        h1 := st.h0,
        h2 := st.h1,
        h3 := st.h2,
        h4 := st.h3 + temp1,
        h5 := st.h4,
        h6 := st.h5,
        h7 := st.h6 }
    sha512Rounds ks (sha512AdvanceWindow w) st'

private def sha512Compress (st : Sha512State) (buf : Array UInt8) (off : Nat) : Sha512State :=
  let w := sha512LoadWindow buf off
  let r := sha512Rounds sha512K w st
  { h0 := st.h0 + r.h0,
    h1 := st.h1 + r.h1,
    h2 := st.h2 + r.h2,
    h3 := st.h3 + r.h3,
    h4 := st.h4 + r.h4,
    h5 := st.h5 + r.h5,
    h6 := st.h6 + r.h6,
    h7 := st.h7 + r.h7 }

private def sha512Pad (msg : Array UInt8) : Array UInt8 :=
  let bitLenNat := msg.size * 8
  let bitLenHi : UInt64 := UInt64.ofNat (bitLenNat / (2 ^ 64))
  let bitLenLo : UInt64 := UInt64.ofNat (bitLenNat % (2 ^ 64))
  let rem := (msg.size + 1) % 128
  let padZeros := if rem ≤ 112 then 112 - rem else 240 - rem
  let padded := (msg.push 0x80) ++ Array.mkArray padZeros 0
  pushBE64 (pushBE64 padded bitLenHi) bitLenLo

private def sha512Loop (buf : Array UInt8) : Nat → Nat → Sha512State → Sha512State
  | 0, _, st => st
  | blocks + 1, off, st => sha512Loop buf blocks (off + 128) (sha512Compress st buf off)

private def sha512EncodeState (st : Sha512State) : Array UInt8 :=
  #[ (st.h0 >>> 56).toUInt8, (st.h0 >>> 48).toUInt8, (st.h0 >>> 40).toUInt8, (st.h0 >>> 32).toUInt8,
     (st.h0 >>> 24).toUInt8, (st.h0 >>> 16).toUInt8, (st.h0 >>> 8).toUInt8,  st.h0.toUInt8,
     (st.h1 >>> 56).toUInt8, (st.h1 >>> 48).toUInt8, (st.h1 >>> 40).toUInt8, (st.h1 >>> 32).toUInt8,
     (st.h1 >>> 24).toUInt8, (st.h1 >>> 16).toUInt8, (st.h1 >>> 8).toUInt8,  st.h1.toUInt8,
     (st.h2 >>> 56).toUInt8, (st.h2 >>> 48).toUInt8, (st.h2 >>> 40).toUInt8, (st.h2 >>> 32).toUInt8,
     (st.h2 >>> 24).toUInt8, (st.h2 >>> 16).toUInt8, (st.h2 >>> 8).toUInt8,  st.h2.toUInt8,
     (st.h3 >>> 56).toUInt8, (st.h3 >>> 48).toUInt8, (st.h3 >>> 40).toUInt8, (st.h3 >>> 32).toUInt8,
     (st.h3 >>> 24).toUInt8, (st.h3 >>> 16).toUInt8, (st.h3 >>> 8).toUInt8,  st.h3.toUInt8,
     (st.h4 >>> 56).toUInt8, (st.h4 >>> 48).toUInt8, (st.h4 >>> 40).toUInt8, (st.h4 >>> 32).toUInt8,
     (st.h4 >>> 24).toUInt8, (st.h4 >>> 16).toUInt8, (st.h4 >>> 8).toUInt8,  st.h4.toUInt8,
     (st.h5 >>> 56).toUInt8, (st.h5 >>> 48).toUInt8, (st.h5 >>> 40).toUInt8, (st.h5 >>> 32).toUInt8,
     (st.h5 >>> 24).toUInt8, (st.h5 >>> 16).toUInt8, (st.h5 >>> 8).toUInt8,  st.h5.toUInt8,
     (st.h6 >>> 56).toUInt8, (st.h6 >>> 48).toUInt8, (st.h6 >>> 40).toUInt8, (st.h6 >>> 32).toUInt8,
     (st.h6 >>> 24).toUInt8, (st.h6 >>> 16).toUInt8, (st.h6 >>> 8).toUInt8,  st.h6.toUInt8,
     (st.h7 >>> 56).toUInt8, (st.h7 >>> 48).toUInt8, (st.h7 >>> 40).toUInt8, (st.h7 >>> 32).toUInt8,
     (st.h7 >>> 24).toUInt8, (st.h7 >>> 16).toUInt8, (st.h7 >>> 8).toUInt8,  st.h7.toUInt8 ]

/-- Full executable FIPS 180-4 SHA-512 returning a 64-byte digest. -/
def sha512 (msg : Array UInt8) : Array UInt8 :=
  let padded := sha512Pad msg
  let numBlocks := padded.size / 128
  let finalSt := sha512Loop padded numBlocks 0 sha512IV
  sha512EncodeState finalSt

-- =============================================================================
-- 3. RFC 2104 HMAC-SHA256 / HMAC-SHA512 and RFC 5869 HKDF-SHA512
-- =============================================================================

private def zeroPadRight (a : Array UInt8) (targetLen : Nat) : Array UInt8 :=
  if a.size < targetLen then
    a ++ Array.mkArray (targetLen - a.size) 0
  else
    a.extract 0 targetLen

/-- RFC 2104 HMAC-SHA256 returning a 32-byte MAC. -/
def hmacSHA256 (key msg : Array UInt8) : Array UInt8 :=
  let k0 := if key.size > 64 then sha256 key else key
  let kBlock := zeroPadRight k0 64
  let iPad := kBlock.map (fun b => b ^^^ 0x36)
  let oPad := kBlock.map (fun b => b ^^^ 0x5c)
  sha256 (oPad ++ sha256 (iPad ++ msg))

/-- RFC 2104 HMAC-SHA512 returning a 64-byte MAC. -/
def hmacSHA512 (key msg : Array UInt8) : Array UInt8 :=
  let k0 := if key.size > 128 then sha512 key else key
  let kBlock := zeroPadRight k0 128
  let iPad := kBlock.map (fun b => b ^^^ 0x36)
  let oPad := kBlock.map (fun b => b ^^^ 0x5c)
  sha512 (oPad ++ sha512 (iPad ++ msg))

/-- RFC 5869 HKDF-Extract with SHA-512 returning a 64-byte PRK. -/
def hkdfExtractSHA512 (salt ikm : Array UInt8) : Array UInt8 :=
  let s := if salt.size = 0 then Array.mkArray 64 0 else salt
  hmacSHA512 s ikm

private def hkdfExpandSHA512Loop (prk info : Array UInt8) :
    Nat → Nat → Array UInt8 → Array UInt8 → Array UInt8
  | 0, _, _, acc => acc
  | rem + 1, ctr, prevT, acc =>
    let nextT := hmacSHA512 prk (prevT ++ info ++ #[UInt8.ofNat ctr])
    hkdfExpandSHA512Loop prk info rem (ctr + 1) nextT (acc ++ nextT)

/-- RFC 5869 HKDF-Expand with SHA-512 returning up to `min length (255 * 64)` bytes. -/
def hkdfExpandSHA512 (prk info : Array UInt8) (length : Nat) : Array UInt8 :=
  let n := min 255 ((length + 63) / 64)
  let okm := hkdfExpandSHA512Loop prk info n 1 #[] #[]
  okm.extract 0 length

-- =============================================================================
-- 4. FIPS 197 AES-256
-- =============================================================================

private def aesXTimeNat (b : Nat) : Nat :=
  let d := (b * 2) % 256
  if b ≥ 128 then Nat.xor d 0x1b else d

private def aesXTime (b : UInt8) : UInt8 :=
  UInt8.ofNat (aesXTimeNat b.toNat)

private def gf256MulNatLoop (a b acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    let acc' := if b % 2 = 1 then Nat.xor acc a else acc
    gf256MulNatLoop (aesXTimeNat a) (b / 2) acc' k

/-- Multiplication in GF(2^8) modulo `x^8 + x^4 + x^3 + x + 1` (0x11b). -/
def gf256Mul (a b : UInt8) : UInt8 :=
  UInt8.ofNat (gf256MulNatLoop a.toNat b.toNat 0 8)

/-- FIPS 197 affine transformation over GF(2) used in the AES S-box. -/
def aesSBoxAffine (b : UInt8) : UInt8 :=
  let b1 := (b <<< 1) ||| (b >>> 7)
  let b2 := (b <<< 2) ||| (b >>> 6)
  let b3 := (b <<< 3) ||| (b >>> 5)
  let b4 := (b <<< 4) ||| (b >>> 4)
  b ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ 0x63

private def aesSBoxInvAffine (s : UInt8) : UInt8 :=
  let u := s ^^^ 0x63
  let u1 := (u <<< 1) ||| (u >>> 7)
  let u3 := (u <<< 3) ||| (u >>> 5)
  let u6 := (u <<< 6) ||| (u >>> 2)
  u1 ^^^ u3 ^^^ u6

private def aesSBoxTable : Array UInt8 :=
  #[ 0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
     0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
     0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
     0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
     0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
     0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
     0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
     0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
     0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
     0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
     0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
     0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
     0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
     0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
     0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
     0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16 ]

/-- FIPS 197 AES S-box (verified against GF(2^8) inverse + affine map on all 256 bytes). -/
def aesSBox (b : UInt8) : UInt8 :=
  aesSBoxTable.getD b.toNat 0

/-- FIPS 197 SubBytes on a 16-byte state. -/
def aesSubBytes (st : Array UInt8) : Array UInt8 :=
  #[ aesSBox (st.getD 0 0),  aesSBox (st.getD 1 0),  aesSBox (st.getD 2 0),  aesSBox (st.getD 3 0),
     aesSBox (st.getD 4 0),  aesSBox (st.getD 5 0),  aesSBox (st.getD 6 0),  aesSBox (st.getD 7 0),
     aesSBox (st.getD 8 0),  aesSBox (st.getD 9 0),  aesSBox (st.getD 10 0), aesSBox (st.getD 11 0),
     aesSBox (st.getD 12 0), aesSBox (st.getD 13 0), aesSBox (st.getD 14 0), aesSBox (st.getD 15 0) ]

/-- FIPS 197 ShiftRows on a column-major 16-byte state. -/
def aesShiftRows (st : Array UInt8) : Array UInt8 :=
  #[ st.getD 0 0,  st.getD 5 0,  st.getD 10 0, st.getD 15 0,
     st.getD 4 0,  st.getD 9 0,  st.getD 14 0, st.getD 3 0,
     st.getD 8 0,  st.getD 13 0, st.getD 2 0,  st.getD 7 0,
     st.getD 12 0, st.getD 1 0,  st.getD 6 0,  st.getD 11 0 ]

private def aesMixCol (a0 a1 a2 a3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let t := a0 ^^^ a1 ^^^ a2 ^^^ a3
  (a0 ^^^ t ^^^ aesXTime (a0 ^^^ a1),
   a1 ^^^ t ^^^ aesXTime (a1 ^^^ a2),
   a2 ^^^ t ^^^ aesXTime (a2 ^^^ a3),
   a3 ^^^ t ^^^ aesXTime (a3 ^^^ a0))

/-- FIPS 197 MixColumns on a column-major 16-byte state. -/
def aesMixColumns (st : Array UInt8) : Array UInt8 :=
  let c0 := aesMixCol (st.getD 0 0)  (st.getD 1 0)  (st.getD 2 0)  (st.getD 3 0)
  let c1 := aesMixCol (st.getD 4 0)  (st.getD 5 0)  (st.getD 6 0)  (st.getD 7 0)
  let c2 := aesMixCol (st.getD 8 0)  (st.getD 9 0)  (st.getD 10 0) (st.getD 11 0)
  let c3 := aesMixCol (st.getD 12 0) (st.getD 13 0) (st.getD 14 0) (st.getD 15 0)
  #[ c0.1, c0.2.1, c0.2.2.1, c0.2.2.2,
     c1.1, c1.2.1, c1.2.2.1, c1.2.2.2,
     c2.1, c2.2.1, c2.2.2.1, c2.2.2.2,
     c3.1, c3.2.1, c3.2.2.1, c3.2.2.2 ]

/-- FIPS 197 AddRoundKey on a 16-byte state and 16-byte round key. -/
def aesAddRoundKey (st rk : Array UInt8) : Array UInt8 :=
  #[ st.getD 0 0  ^^^ rk.getD 0 0,  st.getD 1 0  ^^^ rk.getD 1 0,
     st.getD 2 0  ^^^ rk.getD 2 0,  st.getD 3 0  ^^^ rk.getD 3 0,
     st.getD 4 0  ^^^ rk.getD 4 0,  st.getD 5 0  ^^^ rk.getD 5 0,
     st.getD 6 0  ^^^ rk.getD 6 0,  st.getD 7 0  ^^^ rk.getD 7 0,
     st.getD 8 0  ^^^ rk.getD 8 0,  st.getD 9 0  ^^^ rk.getD 9 0,
     st.getD 10 0 ^^^ rk.getD 10 0, st.getD 11 0 ^^^ rk.getD 11 0,
     st.getD 12 0 ^^^ rk.getD 12 0, st.getD 13 0 ^^^ rk.getD 13 0,
     st.getD 14 0 ^^^ rk.getD 14 0, st.getD 15 0 ^^^ rk.getD 15 0 ]

/-- One standard FIPS 197 AES round: `AddRoundKey(MixColumns(ShiftRows(SubBytes(st))), rk)`. -/
def aesRound (st rk : Array UInt8) : Array UInt8 :=
  aesAddRoundKey (aesMixColumns (aesShiftRows (aesSubBytes st))) rk

private def aesRcon (idx : Nat) : UInt8 :=
  match idx with
  | 1 => 0x01
  | 2 => 0x02
  | 3 => 0x04
  | 4 => 0x08
  | 5 => 0x10
  | 6 => 0x20
  | 7 => 0x40
  | _ => 0x00

private def aesSubWord (w : UInt32) : UInt32 :=
  let b0 := aesSBox (w >>> 24).toUInt8
  let b1 := aesSBox (w >>> 16).toUInt8
  let b2 := aesSBox (w >>> 8).toUInt8
  let b3 := aesSBox w.toUInt8
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

private def aesRotWord (w : UInt32) : UInt32 :=
  (w <<< 8) ||| (w >>> 24)

private def aesKeyExpand256Loop : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, ws => ws
  | rem + 1, i, ws =>
    let prev := ws.getD (i - 1) 0
    let temp :=
      if i % 8 = 0 then
        aesSubWord (aesRotWord prev) ^^^ ((aesRcon (i / 8)).toUInt32 <<< 24)
      else if i % 8 = 4 then
        aesSubWord prev
      else
        prev
    let nextW := ws.getD (i - 8) 0 ^^^ temp
    aesKeyExpand256Loop rem (i + 1) (ws.push nextW)

private def aesWordToBytes (ws : Array UInt32) (base : Nat) : Array UInt8 :=
  let w0 := ws.getD base 0
  let w1 := ws.getD (base + 1) 0
  let w2 := ws.getD (base + 2) 0
  let w3 := ws.getD (base + 3) 0
  #[ (w0 >>> 24).toUInt8, (w0 >>> 16).toUInt8, (w0 >>> 8).toUInt8, w0.toUInt8,
     (w1 >>> 24).toUInt8, (w1 >>> 16).toUInt8, (w1 >>> 8).toUInt8, w1.toUInt8,
     (w2 >>> 24).toUInt8, (w2 >>> 16).toUInt8, (w2 >>> 8).toUInt8, w2.toUInt8,
     (w3 >>> 24).toUInt8, (w3 >>> 16).toUInt8, (w3 >>> 8).toUInt8, w3.toUInt8 ]

/-- FIPS 197 AES-256 key expansion returning 15 round keys of 16 bytes each. -/
def aesKeyExpand256 (key : Array UInt8) : Array (Array UInt8) :=
  let initWords : Array UInt32 :=
    #[ getBE32 key 0,  getBE32 key 4,  getBE32 key 8,  getBE32 key 12,
       getBE32 key 16, getBE32 key 20, getBE32 key 24, getBE32 key 28 ]
  let ws := aesKeyExpand256Loop 52 8 initWords
  #[ aesWordToBytes ws 0,  aesWordToBytes ws 4,  aesWordToBytes ws 8,
     aesWordToBytes ws 12, aesWordToBytes ws 16, aesWordToBytes ws 20,
     aesWordToBytes ws 24, aesWordToBytes ws 28, aesWordToBytes ws 32,
     aesWordToBytes ws 36, aesWordToBytes ws 40, aesWordToBytes ws 44,
     aesWordToBytes ws 48, aesWordToBytes ws 52, aesWordToBytes ws 56 ]

private def aesEncryptRounds (rks : Array (Array UInt8)) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, st => st
  | rem + 1, r, st =>
    let rk := rks.getD r (Array.mkArray 16 0)
    aesEncryptRounds rks rem (r + 1) (aesRound st rk)

/-- Full executable FIPS 197 AES-256 single-block encryption (32-byte key, 16-byte block). -/
def aes256EncryptBlock (key block : Array UInt8) : Array UInt8 :=
  let rks := aesKeyExpand256 key
  let st0 := aesAddRoundKey block (rks.getD 0 (Array.mkArray 16 0))
  let st13 := aesEncryptRounds rks 13 1 st0
  aesAddRoundKey (aesShiftRows (aesSubBytes st13)) (rks.getD 14 (Array.mkArray 16 0))

-- =============================================================================
-- 5. Audited Go Stdlib Crypto Boundary Descriptors (Pure Data, No Axioms)
-- =============================================================================

/-- Exhaustive enumeration of audited Go stdlib / x-crypto boundary primitives. -/
inductive StdCryptoPrimitive where
  | X25519
  | P256
  | P384
  | P521
  | Ed25519
  | XChaCha20Poly1305
  | AES256GCM
  deriving Repr, BEq, DecidableEq

/-- Metadata descriptor documenting each audited stdlib cryptographic boundary. -/
structure StdCryptoBoundary where
  primitive : StdCryptoPrimitive
  goPackage : String
  specRef : String
  keyBytes : Nat
  nonceOrScalarBytes : Nat
  outputOrTagBytes : Nat
  deriving Repr, BEq, DecidableEq

def boundaryX25519 : StdCryptoBoundary :=
  { primitive := .X25519,
    goPackage := "crypto/ecdh",
    specRef := "RFC 7748",
    keyBytes := 32,
    nonceOrScalarBytes := 32,
    outputOrTagBytes := 32 }

def boundaryP256 : StdCryptoBoundary :=
  { primitive := .P256,
    goPackage := "crypto/ecdh",
    specRef := "FIPS 186-5 / SEC 2",
    keyBytes := 65,
    nonceOrScalarBytes := 32,
    outputOrTagBytes := 32 }

def boundaryP384 : StdCryptoBoundary :=
  { primitive := .P384,
    goPackage := "crypto/ecdh",
    specRef := "FIPS 186-5 / SEC 2",
    keyBytes := 97,
    nonceOrScalarBytes := 48,
    outputOrTagBytes := 48 }

def boundaryP521 : StdCryptoBoundary :=
  { primitive := .P521,
    goPackage := "crypto/ecdh",
    specRef := "FIPS 186-5 / SEC 2",
    keyBytes := 133,
    nonceOrScalarBytes := 66,
    outputOrTagBytes := 66 }

def boundaryEd25519 : StdCryptoBoundary :=
  { primitive := .Ed25519,
    goPackage := "crypto/ed25519",
    specRef := "RFC 8032",
    keyBytes := 32,
    nonceOrScalarBytes := 32,
    outputOrTagBytes := 64 }

def boundaryXChaCha20Poly1305 : StdCryptoBoundary :=
  { primitive := .XChaCha20Poly1305,
    goPackage := "golang.org/x/crypto/chacha20poly1305",
    specRef := "draft-irtf-cfrg-xchacha",
    keyBytes := 32,
    nonceOrScalarBytes := 24,
    outputOrTagBytes := 16 }

def boundaryAES256GCM : StdCryptoBoundary :=
  { primitive := .AES256GCM,
    goPackage := "crypto/cipher",
    specRef := "NIST SP 800-38D",
    keyBytes := 32,
    nonceOrScalarBytes := 12,
    outputOrTagBytes := 16 }

def stdCryptoBoundaryOf : StdCryptoPrimitive → StdCryptoBoundary
  | .X25519 => boundaryX25519
  | .P256 => boundaryP256
  | .P384 => boundaryP384
  | .P521 => boundaryP521
  | .Ed25519 => boundaryEd25519
  | .XChaCha20Poly1305 => boundaryXChaCha20Poly1305
  | .AES256GCM => boundaryAES256GCM

def auditedStdCryptoBoundaries : List StdCryptoBoundary :=
  [ boundaryX25519, boundaryP256, boundaryP384, boundaryP521,
    boundaryEd25519, boundaryXChaCha20Poly1305, boundaryAES256GCM ]

-- =============================================================================
-- 6. Size, Algebraic, and Official FIPS KAT Theorems
-- =============================================================================

theorem sha256_size (msg : Array UInt8) :
    (sha256 msg).size = 32 := rfl

theorem sha512_size (msg : Array UInt8) :
    (sha512 msg).size = 64 := rfl

theorem hmacSHA256_size (key msg : Array UInt8) :
    (hmacSHA256 key msg).size = 32 := rfl

theorem hmacSHA512_size (key msg : Array UInt8) :
    (hmacSHA512 key msg).size = 64 := rfl

theorem hkdfExtractSHA512_size (salt ikm : Array UInt8) :
    (hkdfExtractSHA512 salt ikm).size = 64 := rfl

theorem aesSubBytes_size (st : Array UInt8) :
    (aesSubBytes st).size = 16 := rfl

theorem aesShiftRows_size (st : Array UInt8) :
    (aesShiftRows st).size = 16 := rfl

theorem aesMixColumns_size (st : Array UInt8) :
    (aesMixColumns st).size = 16 := rfl

theorem aesAddRoundKey_size (st rk : Array UInt8) :
    (aesAddRoundKey st rk).size = 16 := rfl

theorem aesRound_size (st rk : Array UInt8) :
    (aesRound st rk).size = 16 := rfl

theorem aes256EncryptBlock_size (key block : Array UInt8) :
    (aes256EncryptBlock key block).size = 16 := rfl

theorem auditedStdCryptoBoundaries_length :
    auditedStdCryptoBoundaries.length = 7 := rfl

private def checkAllU8 (p : UInt8 → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p (UInt8.ofNat k) && checkAllU8 p k

private theorem checkAllU8_spec (p : UInt8 → Bool) (n : Nat)
    (h : checkAllU8 p n = true) : ∀ k : Nat, k < n → p (UInt8.ofNat k) = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [checkAllU8, Bool.and_eq_true] at h
    intro k hk
    by_cases heq : k = m
    · subst heq; exact h.1
    · exact ih h.2 k (by omega)

private theorem forall_u8_of_checkAll (p : UInt8 → Bool)
    (h : checkAllU8 p 256 = true) : ∀ x : UInt8, p x = true := by
  intro x
  have hx : UInt8.ofNat x.toNat = x := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat x.toNat).toNat = x.toNat
    rw [UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt x.toBitVec.isLt
  rw [← hx]
  exact checkAllU8_spec p 256 h x.toNat x.toBitVec.isLt

set_option maxRecDepth 2000 in
private theorem aesXTime_eq_bitwise (b : UInt8) :
    aesXTime b = if (b >>> 7) == 1 then (b <<< 1) ^^^ 0x1b else b <<< 1 := by
  have hall : checkAllU8
      (fun x => aesXTime x == (if (x >>> 7) == 1 then (x <<< 1) ^^^ 0x1b else x <<< 1))
      256 = true := by
    decide
  exact eq_of_beq (forall_u8_of_checkAll _ hall b)

set_option maxRecDepth 2000 in
private theorem aesXTime_xor (x y : UInt8) :
    aesXTime (x ^^^ y) = aesXTime x ^^^ aesXTime y := by
  have hsh : ∀ a : UInt8, (a >>> 7 == 1) = a.toBitVec.getLsbD 7 := by
    intro a
    have hall : checkAllU8 (fun u => (u >>> 7 == 1) == u.toBitVec.getLsbD 7) 256 = true := by
      decide
    exact eq_of_beq (forall_u8_of_checkAll _ hall a)
  have hshl : (x ^^^ y) <<< 1 = (x <<< 1) ^^^ (y <<< 1) := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftLeft, BitVec.getLsbD_xor]
    change (((x.toBitVec ^^^ y.toBitVec) <<< 1).getLsbD i) =
      ((x.toBitVec <<< 1).getLsbD i ^^ (y.toBitVec <<< 1).getLsbD i)
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor]
    cases decide (i < 8) <;> cases decide (i < 1) <;> simp
  rw [aesXTime_eq_bitwise, aesXTime_eq_bitwise, aesXTime_eq_bitwise]
  rw [hsh, hsh, hsh, UInt8.toBitVec_xor, BitVec.getLsbD_xor, hshl]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases x.toBitVec.getLsbD 7 <;> cases y.toBitVec.getLsbD 7 <;>
    simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, UInt8.toBitVec_xor, BitVec.getLsbD_xor] <;>
    cases (x <<< 1).toBitVec.getLsbD i <;>
    cases (y <<< 1).toBitVec.getLsbD i <;>
    cases (0x1b : UInt8).toBitVec.getLsbD i <;> rfl

set_option maxRecDepth 4000 in
theorem aesMixCol_eq_gf256Mul (a0 a1 a2 a3 : UInt8) :
    let t := a0 ^^^ a1 ^^^ a2 ^^^ a3
    a0 ^^^ t ^^^ aesXTime (a0 ^^^ a1) =
      gf256Mul 2 a0 ^^^ gf256Mul 3 a1 ^^^ a2 ^^^ a3 := by
  have hx2 : ∀ x : UInt8, gf256Mul 2 x = aesXTime x := by
    intro x
    have hall : checkAllU8 (fun u => gf256Mul 2 u == aesXTime u) 256 = true := by decide
    exact eq_of_beq (forall_u8_of_checkAll _ hall x)
  have hx3 : ∀ x : UInt8, gf256Mul 3 x = aesXTime x ^^^ x := by
    intro x
    have hall : checkAllU8 (fun u => gf256Mul 3 u == (aesXTime u ^^^ u)) 256 = true := by decide
    exact eq_of_beq (forall_u8_of_checkAll _ hall x)
  dsimp only
  rw [hx2, hx3, aesXTime_xor]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor]
  cases a0.toBitVec.getLsbD i <;>
    cases a1.toBitVec.getLsbD i <;>
    cases a2.toBitVec.getLsbD i <;>
    cases a3.toBitVec.getLsbD i <;>
    cases (aesXTime a0).toBitVec.getLsbD i <;>
    cases (aesXTime a1).toBitVec.getLsbD i <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem aesSBox_eq_algebraic :
    ∀ x : UInt8,
      let y := aesSBoxInvAffine (aesSBox x)
      aesSBox x = aesSBoxAffine y ∧ (if x = 0 then y = 0 else gf256Mul x y = 1) := by
  have hall : checkAllU8
      (fun x =>
        let y := aesSBoxInvAffine (aesSBox x)
        (aesSBox x == aesSBoxAffine y) && (if x == 0 then y == 0 else gf256Mul x y == 1))
      256 = true := by
    decide
  intro x
  have h := forall_u8_of_checkAll _ hall x
  simp only [Bool.and_eq_true] at h
  constructor
  · exact eq_of_beq h.1
  · by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte]
      have h2 := h.2
      simp only [beq_self_eq_true, ↓reduceIte] at h2
      exact eq_of_beq h2
    · simp only [hx, ↓reduceIte]
      have hne : (x == 0) = false := by
        cases hq : (x == 0)
        · rfl
        · exfalso; exact hx (eq_of_beq hq)
      have h2 := h.2
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2
      exact eq_of_beq h2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem sha256_kat_empty :
    sha256 #[] =
      #[ 0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
         0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
         0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
         0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55 ] := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem sha256_kat_abc :
    sha256 #[0x61, 0x62, 0x63] =
      #[ 0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
         0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
         0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
         0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad ] := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem sha512_kat_empty :
    sha512 #[] =
      #[ 0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd,
         0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d, 0x80, 0x07,
         0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc,
         0x83, 0xf4, 0xa9, 0x21, 0xd3, 0x6c, 0xe9, 0xce,
         0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0,
         0xff, 0x83, 0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f,
         0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81,
         0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e ] := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem sha512_kat_abc :
    sha512 #[0x61, 0x62, 0x63] =
      #[ 0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba,
         0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
         0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2,
         0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
         0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8,
         0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
         0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e,
         0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f ] := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem aes256EncryptBlock_kat_fips197_c3 :
    aes256EncryptBlock
      #[ 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
         0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
         0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
         0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f ]
      #[ 0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
         0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff ] =
      #[ 0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf,
         0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89 ] := by
  decide

end Spec.GoModel.StdCrypto

#print axioms Spec.GoModel.StdCrypto.sha256_size
#print axioms Spec.GoModel.StdCrypto.sha512_size
#print axioms Spec.GoModel.StdCrypto.hmacSHA256_size
#print axioms Spec.GoModel.StdCrypto.hmacSHA512_size
#print axioms Spec.GoModel.StdCrypto.hkdfExtractSHA512_size
#print axioms Spec.GoModel.StdCrypto.aesSubBytes_size
#print axioms Spec.GoModel.StdCrypto.aesShiftRows_size
#print axioms Spec.GoModel.StdCrypto.aesMixColumns_size
#print axioms Spec.GoModel.StdCrypto.aesAddRoundKey_size
#print axioms Spec.GoModel.StdCrypto.aesRound_size
#print axioms Spec.GoModel.StdCrypto.aes256EncryptBlock_size
#print axioms Spec.GoModel.StdCrypto.auditedStdCryptoBoundaries_length
#print axioms Spec.GoModel.StdCrypto.aesMixCol_eq_gf256Mul
#print axioms Spec.GoModel.StdCrypto.aesSBox_eq_algebraic
#print axioms Spec.GoModel.StdCrypto.sha256_kat_empty
#print axioms Spec.GoModel.StdCrypto.sha256_kat_abc
#print axioms Spec.GoModel.StdCrypto.sha512_kat_empty
#print axioms Spec.GoModel.StdCrypto.sha512_kat_abc
#print axioms Spec.GoModel.StdCrypto.aes256EncryptBlock_kat_fips197_c3
