namespace Spec.GoModel.Runtime

-- =============================================================================
-- 1. Exact Go Scalar Types and 32-bit-safe `int`
-- =============================================================================

/-- Predicate stating that an integer fits in Go's signed 32-bit `int` range
    `[-2^31, 2^31 - 1]`, ensuring identical behavior on 32-bit and 64-bit targets. -/
def int32Safe (x : Int) : Prop :=
  -2147483648 ≤ x ∧ x ≤ 2147483647

/-- Executable Boolean check for `int32Safe`. -/
def int32SafeBool (x : Int) : Bool :=
  decide (-2147483648 ≤ x) && decide (x ≤ 2147483647)

-- =============================================================================
-- 2. Total Go Two's-Complement Wraparound Constructors from `Int`
-- =============================================================================

def u8 (x : Int) : UInt8 := UInt8.mk (BitVec.ofInt 8 x)
def u16 (x : Int) : UInt16 := UInt16.mk (BitVec.ofInt 16 x)
def u32 (x : Int) : UInt32 := UInt32.mk (BitVec.ofInt 32 x)
def u64 (x : Int) : UInt64 := UInt64.mk (BitVec.ofInt 64 x)

def i8 (x : Int) : Int8 := Int8.ofInt x
def i16 (x : Int) : Int16 := Int16.ofInt x
def i32 (x : Int) : Int32 := Int32.ofInt x
def i64 (x : Int) : Int64 := Int64.ofInt x

-- =============================================================================
-- 3. Conversions to `Int` and Between Widths / Signedness
-- =============================================================================

def u8ToInt (x : UInt8) : Int := Int.ofNat x.toNat
def u16ToInt (x : UInt16) : Int := Int.ofNat x.toNat
def u32ToInt (x : UInt32) : Int := Int.ofNat x.toNat
def u64ToInt (x : UInt64) : Int := Int.ofNat x.toNat

def i8ToInt (x : Int8) : Int := x.toInt
def i16ToInt (x : Int16) : Int := x.toInt
def i32ToInt (x : Int32) : Int := x.toInt
def i64ToInt (x : Int64) : Int := x.toInt

def u8ToU16 (x : UInt8) : UInt16 := x.toUInt16
def u8ToU32 (x : UInt8) : UInt32 := x.toUInt32
def u8ToU64 (x : UInt8) : UInt64 := x.toUInt64

def u16ToU8 (x : UInt16) : UInt8 := x.toUInt8
def u16ToU32 (x : UInt16) : UInt32 := x.toUInt32
def u16ToU64 (x : UInt16) : UInt64 := x.toUInt64

def u32ToU8 (x : UInt32) : UInt8 := x.toUInt8
def u32ToU16 (x : UInt32) : UInt16 := x.toUInt16
def u32ToU64 (x : UInt32) : UInt64 := x.toUInt64

def u64ToU8 (x : UInt64) : UInt8 := x.toUInt8
def u64ToU16 (x : UInt64) : UInt16 := x.toUInt16
def u64ToU32 (x : UInt64) : UInt32 := x.toUInt32

def i8ToU8 (x : Int8) : UInt8 := x.toUInt8
def u8ToI8 (x : UInt8) : Int8 := Int8.mk x

def i16ToU16 (x : Int16) : UInt16 := x.toUInt16
def u16ToI16 (x : UInt16) : Int16 := Int16.mk x

def i32ToU32 (x : Int32) : UInt32 := x.toUInt32
def u32ToI32 (x : UInt32) : Int32 := Int32.mk x

def i64ToU64 (x : Int64) : UInt64 := x.toUInt64
def u64ToI64 (x : UInt64) : Int64 := Int64.mk x

def boolToU8 (b : Bool) : UInt8 := if b then 1 else 0

-- =============================================================================
-- 4. Exact Go Shifts, Bitwise Ops, Division, Remainder, and `math/bits`
-- =============================================================================

-- Go shifts by `n >= width` produce 0 for unsigned/left shifts and sign-fill
-- (-1 for negative, 0 for non-negative) for arithmetic right shifts.

def shlU8 (x : UInt8) (n : Nat) : UInt8 :=
  if n ≥ 8 then 0 else x <<< UInt8.ofNat n

def shlU16 (x : UInt16) (n : Nat) : UInt16 :=
  if n ≥ 16 then 0 else x <<< UInt16.ofNat n

def shlU32 (x : UInt32) (n : Nat) : UInt32 :=
  if n ≥ 32 then 0 else x <<< UInt32.ofNat n

def shlU64 (x : UInt64) (n : Nat) : UInt64 :=
  if n ≥ 64 then 0 else x <<< UInt64.ofNat n

def shrU8 (x : UInt8) (n : Nat) : UInt8 :=
  if n ≥ 8 then 0 else x >>> UInt8.ofNat n

def shrU16 (x : UInt16) (n : Nat) : UInt16 :=
  if n ≥ 16 then 0 else x >>> UInt16.ofNat n

def shrU32 (x : UInt32) (n : Nat) : UInt32 :=
  if n ≥ 32 then 0 else x >>> UInt32.ofNat n

def shrU64 (x : UInt64) (n : Nat) : UInt64 :=
  if n ≥ 64 then 0 else x >>> UInt64.ofNat n

def shlI8 (x : Int8) (n : Nat) : Int8 :=
  Int8.mk (shlU8 x.toUInt8 n)

def shlI16 (x : Int16) (n : Nat) : Int16 :=
  Int16.mk (shlU16 x.toUInt16 n)

def shlI32 (x : Int32) (n : Nat) : Int32 :=
  Int32.mk (shlU32 x.toUInt32 n)

def shlI64 (x : Int64) (n : Nat) : Int64 :=
  Int64.mk (shlU64 x.toUInt64 n)

def sarI8 (x : Int8) (n : Nat) : Int8 :=
  if n ≥ 8 then
    if x.toInt < 0 then Int8.ofInt (-1) else 0
  else
    Int8.mk (UInt8.mk (x.toBitVec.sshiftRight n))

def sarI16 (x : Int16) (n : Nat) : Int16 :=
  if n ≥ 16 then
    if x.toInt < 0 then Int16.ofInt (-1) else 0
  else
    Int16.mk (UInt16.mk (x.toBitVec.sshiftRight n))

def sarI32 (x : Int32) (n : Nat) : Int32 :=
  if n ≥ 32 then
    if x.toInt < 0 then Int32.ofInt (-1) else 0
  else
    Int32.mk (UInt32.mk (x.toBitVec.sshiftRight n))

def sarI64 (x : Int64) (n : Nat) : Int64 :=
  if n ≥ 64 then
    if x.toInt < 0 then Int64.ofInt (-1) else 0
  else
    Int64.mk (UInt64.mk (x.toBitVec.sshiftRight n))

def bitNotU8 (x : UInt8) : UInt8 := ~~~x
def bitNotU16 (x : UInt16) : UInt16 := ~~~x
def bitNotU32 (x : UInt32) : UInt32 := ~~~x
def bitNotU64 (x : UInt64) : UInt64 := ~~~x

def bitNotI8 (x : Int8) : Int8 := ~~~x
def bitNotI16 (x : Int16) : Int16 := ~~~x
def bitNotI32 (x : Int32) : Int32 := ~~~x
def bitNotI64 (x : Int64) : Int64 := ~~~x

def andNotU8 (x y : UInt8) : UInt8 := x &&& (~~~y)
def andNotU16 (x y : UInt16) : UInt16 := x &&& (~~~y)
def andNotU32 (x y : UInt32) : UInt32 := x &&& (~~~y)
def andNotU64 (x y : UInt64) : UInt64 := x &&& (~~~y)

def andNotI8 (x y : Int8) : Int8 := x &&& (~~~y)
def andNotI16 (x y : Int16) : Int16 := x &&& (~~~y)
def andNotI32 (x y : Int32) : Int32 := x &&& (~~~y)
def andNotI64 (x y : Int64) : Int64 := x &&& (~~~y)

-- Total division and remainder: return 0 on divisor 0; signed division/remainder
-- truncate toward zero (`Int.tdiv` / `Int.tmod`), matching Go specification.

def divU8 (x y : UInt8) : UInt8 := if y == 0 then 0 else x / y
def divU16 (x y : UInt16) : UInt16 := if y == 0 then 0 else x / y
def divU32 (x y : UInt32) : UInt32 := if y == 0 then 0 else x / y
def divU64 (x y : UInt64) : UInt64 := if y == 0 then 0 else x / y

def remU8 (x y : UInt8) : UInt8 := if y == 0 then 0 else x % y
def remU16 (x y : UInt16) : UInt16 := if y == 0 then 0 else x % y
def remU32 (x y : UInt32) : UInt32 := if y == 0 then 0 else x % y
def remU64 (x y : UInt64) : UInt64 := if y == 0 then 0 else x % y

def divI32 (x y : Int32) : Int32 :=
  if y == 0 then 0 else Int32.ofInt (Int.tdiv x.toInt y.toInt)

def divI64 (x y : Int64) : Int64 :=
  if y == 0 then 0 else Int64.ofInt (Int.tdiv x.toInt y.toInt)

def remI32 (x y : Int32) : Int32 :=
  if y == 0 then 0 else Int32.ofInt (Int.tmod x.toInt y.toInt)

def remI64 (x y : Int64) : Int64 :=
  if y == 0 then 0 else Int64.ofInt (Int.tmod x.toInt y.toInt)

def divInt (x y : Int) : Int :=
  if y == 0 then 0 else Int.tdiv x y

def remInt (x y : Int) : Int :=
  if y == 0 then 0 else Int.tmod x y

-- `math/bits` rotations (signed rotation count matching `bits.RotateLeft32/64`).

def rotl32 (x : UInt32) (k : Int) : UInt32 :=
  let s : Nat := (k % 32).toNat
  if s = 0 then x else (x <<< UInt32.ofNat s) ||| (x >>> UInt32.ofNat (32 - s))

def rotr32 (x : UInt32) (k : Int) : UInt32 :=
  rotl32 x (-k)

def rotl64 (x : UInt64) (k : Int) : UInt64 :=
  let s : Nat := (k % 64).toNat
  if s = 0 then x else (x <<< UInt64.ofNat s) ||| (x >>> UInt64.ofNat (64 - s))

def rotr64 (x : UInt64) (k : Int) : UInt64 :=
  rotl64 x (-k)

-- `math/bits.Mul64`, `Add64`, `Sub64`.

def mul64 (x y : UInt64) : UInt64 × UInt64 :=
  let prod : Nat := x.toNat * y.toNat
  (UInt64.ofNat (prod / (2 ^ 64)), UInt64.ofNat (prod % (2 ^ 64)))

def add64 (x y carry : UInt64) : UInt64 × UInt64 :=
  let total : Nat := x.toNat + y.toNat + carry.toNat
  (UInt64.ofNat (total % (2 ^ 64)), UInt64.ofNat (total / (2 ^ 64)))

def sub64 (x y borrow : UInt64) : UInt64 × UInt64 :=
  let sub : Nat := y.toNat + borrow.toNat
  if x.toNat ≥ sub then
    (UInt64.ofNat (x.toNat - sub), 0)
  else if x.toNat + 2 ^ 64 ≥ sub then
    (UInt64.ofNat (x.toNat + 2 ^ 64 - sub), 1)
  else
    (UInt64.ofNat (x.toNat + 2 * 2 ^ 64 - sub), 2)

-- `math/bits` leading zeros, trailing zeros, and population count.

private def clzLoop (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (v >>> k) &&& 1 = 1 then 0 else 1 + clzLoop v k

private def ctzLoop (v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, idx => if (v >>> idx) &&& 1 = 1 then 0 else 1 + ctzLoop v rem (idx + 1)

private def popcountLoop (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ((v >>> k) &&& 1) + popcountLoop v k

def leadingZeros32 (x : UInt32) : Int :=
  Int.ofNat (clzLoop x.toNat 32)

def leadingZeros64 (x : UInt64) : Int :=
  Int.ofNat (clzLoop x.toNat 64)

def trailingZeros32 (x : UInt32) : Int :=
  Int.ofNat (ctzLoop x.toNat 32 0)

def trailingZeros64 (x : UInt64) : Int :=
  Int.ofNat (ctzLoop x.toNat 64 0)

def onesCount32 (x : UInt32) : Int :=
  Int.ofNat (popcountLoop x.toNat 32)

def onesCount64 (x : UInt64) : Int :=
  Int.ofNat (popcountLoop x.toNat 64)

-- =============================================================================
-- 5. Arrays, Slice Lenses (`GoSlice`), Copy, and Binary Endianness
-- =============================================================================

structure GoSlice (α : Type) where
  data : Array α
  off : Nat
  len : Nat
  deriving Repr, BEq

instance {α : Type} : Inhabited (GoSlice α) where
  default := { data := #[], off := 0, len := 0 }

def getArr {α : Type} [Inhabited α] (a : Array α) (i : Int) : α :=
  if i < 0 then default else a.getD i.toNat default

def setArr {α : Type} (a : Array α) (i : Int) (v : α) : Array α :=
  if i < 0 then a else a.setIfInBounds i.toNat v

def mkArr {α : Type} (n : Nat) (v : α) : Array α :=
  Array.mkArray n v

def sliceOf {α : Type} (a : Array α) : GoSlice α :=
  { data := a, off := 0, len := a.size }

def subSlice {α : Type} (s : GoSlice α) (lo hi : Int) : GoSlice α :=
  let loN := lo.toNat
  let hiN := hi.toNat
  { data := s.data, off := s.off + loN, len := hiN - loN }

def sGet {α : Type} [Inhabited α] (s : GoSlice α) (i : Int) : α :=
  if i < 0 then default
  else
    let idx := i.toNat
    if idx < s.len then s.data.getD (s.off + idx) default else default

def sSet {α : Type} (s : GoSlice α) (i : Int) (v : α) : GoSlice α :=
  if i < 0 then s
  else
    let idx := i.toNat
    if idx < s.len then { s with data := s.data.setIfInBounds (s.off + idx) v } else s

def sLen {α : Type} (s : GoSlice α) : Int :=
  Int.ofNat s.len

private def sCopyLoop {α : Type} (dstData srcData : Array α) (dstOff srcOff : Nat) :
    Nat → Nat → Array α
  | 0, _ => dstData
  | rem + 1, k =>
    let dstData' :=
      if h : srcOff + k < srcData.size then
        dstData.setIfInBounds (dstOff + k) (srcData[srcOff + k]'h)
      else
        dstData
    sCopyLoop dstData' srcData dstOff srcOff rem (k + 1)

/-- Overlapping-safe snapshot slice copy matching Go `copy(dst, src)`. -/
def sCopy {α : Type} (dst src : GoSlice α) : GoSlice α :=
  let count := min dst.len src.len
  { dst with data := sCopyLoop dst.data src.data dst.off src.off count 0 }

private def arrCopyLoop {α : Type} [Inhabited α] (dst src : Array α) (dstOff srcOff : Nat) :
    Nat → Nat → Array α
  | 0, _ => dst
  | rem + 1, k =>
    let dst' := dst.setIfInBounds (dstOff + k) (src.getD (srcOff + k) default)
    arrCopyLoop dst' src dstOff srcOff rem (k + 1)

/-- Overlapping-safe array range copy reading from the immutable `src` snapshot. -/
def arrCopy {α : Type} [Inhabited α] (dst src : Array α) (dstOff srcOff count : Nat) : Array α :=
  let n := min count (min (dst.size - dstOff) (src.size - srcOff))
  arrCopyLoop dst src dstOff srcOff n 0

def getLE16 (a : Array UInt8) (off : Nat) : UInt16 :=
  (a.getD off 0).toUInt16
    ||| ((a.getD (off + 1) 0).toUInt16 <<< 8)

def getLE32 (a : Array UInt8) (off : Nat) : UInt32 :=
  (a.getD off 0).toUInt32
    ||| ((a.getD (off + 1) 0).toUInt32 <<< 8)
    ||| ((a.getD (off + 2) 0).toUInt32 <<< 16)
    ||| ((a.getD (off + 3) 0).toUInt32 <<< 24)

def getLE64 (a : Array UInt8) (off : Nat) : UInt64 :=
  (a.getD off 0).toUInt64
    ||| ((a.getD (off + 1) 0).toUInt64 <<< 8)
    ||| ((a.getD (off + 2) 0).toUInt64 <<< 16)
    ||| ((a.getD (off + 3) 0).toUInt64 <<< 24)
    ||| ((a.getD (off + 4) 0).toUInt64 <<< 32)
    ||| ((a.getD (off + 5) 0).toUInt64 <<< 40)
    ||| ((a.getD (off + 6) 0).toUInt64 <<< 48)
    ||| ((a.getD (off + 7) 0).toUInt64 <<< 56)

def getBE16 (a : Array UInt8) (off : Nat) : UInt16 :=
  ((a.getD off 0).toUInt16 <<< 8)
    ||| (a.getD (off + 1) 0).toUInt16

def getBE32 (a : Array UInt8) (off : Nat) : UInt32 :=
  ((a.getD off 0).toUInt32 <<< 24)
    ||| ((a.getD (off + 1) 0).toUInt32 <<< 16)
    ||| ((a.getD (off + 2) 0).toUInt32 <<< 8)
    ||| (a.getD (off + 3) 0).toUInt32

def getBE64 (a : Array UInt8) (off : Nat) : UInt64 :=
  ((a.getD off 0).toUInt64 <<< 56)
    ||| ((a.getD (off + 1) 0).toUInt64 <<< 48)
    ||| ((a.getD (off + 2) 0).toUInt64 <<< 40)
    ||| ((a.getD (off + 3) 0).toUInt64 <<< 32)
    ||| ((a.getD (off + 4) 0).toUInt64 <<< 24)
    ||| ((a.getD (off + 5) 0).toUInt64 <<< 16)
    ||| ((a.getD (off + 6) 0).toUInt64 <<< 8)
    ||| (a.getD (off + 7) 0).toUInt64

def putLE16 (a : Array UInt8) (off : Nat) (v : UInt16) : Array UInt8 :=
  let a := a.setIfInBounds off v.toUInt8
  a.setIfInBounds (off + 1) (v >>> 8).toUInt8

def putLE32 (a : Array UInt8) (off : Nat) (v : UInt32) : Array UInt8 :=
  let a := a.setIfInBounds off v.toUInt8
  let a := a.setIfInBounds (off + 1) (v >>> 8).toUInt8
  let a := a.setIfInBounds (off + 2) (v >>> 16).toUInt8
  a.setIfInBounds (off + 3) (v >>> 24).toUInt8

def putLE64 (a : Array UInt8) (off : Nat) (v : UInt64) : Array UInt8 :=
  let a := a.setIfInBounds off v.toUInt8
  let a := a.setIfInBounds (off + 1) (v >>> 8).toUInt8
  let a := a.setIfInBounds (off + 2) (v >>> 16).toUInt8
  let a := a.setIfInBounds (off + 3) (v >>> 24).toUInt8
  let a := a.setIfInBounds (off + 4) (v >>> 32).toUInt8
  let a := a.setIfInBounds (off + 5) (v >>> 40).toUInt8
  let a := a.setIfInBounds (off + 6) (v >>> 48).toUInt8
  a.setIfInBounds (off + 7) (v >>> 56).toUInt8

def putBE16 (a : Array UInt8) (off : Nat) (v : UInt16) : Array UInt8 :=
  let a := a.setIfInBounds off (v >>> 8).toUInt8
  a.setIfInBounds (off + 1) v.toUInt8

def putBE32 (a : Array UInt8) (off : Nat) (v : UInt32) : Array UInt8 :=
  let a := a.setIfInBounds off (v >>> 24).toUInt8
  let a := a.setIfInBounds (off + 1) (v >>> 16).toUInt8
  let a := a.setIfInBounds (off + 2) (v >>> 8).toUInt8
  a.setIfInBounds (off + 3) v.toUInt8

def putBE64 (a : Array UInt8) (off : Nat) (v : UInt64) : Array UInt8 :=
  let a := a.setIfInBounds off (v >>> 56).toUInt8
  let a := a.setIfInBounds (off + 1) (v >>> 48).toUInt8
  let a := a.setIfInBounds (off + 2) (v >>> 40).toUInt8
  let a := a.setIfInBounds (off + 3) (v >>> 32).toUInt8
  let a := a.setIfInBounds (off + 4) (v >>> 24).toUInt8
  let a := a.setIfInBounds (off + 5) (v >>> 16).toUInt8
  let a := a.setIfInBounds (off + 6) (v >>> 8).toUInt8
  a.setIfInBounds (off + 7) v.toUInt8

-- Bounds-checked `GoSlice UInt8` binary endianness helpers.

def sGetLE16 (s : GoSlice UInt8) : UInt16 :=
  if 2 ≤ s.len ∧ s.off + 2 ≤ s.data.size then getLE16 s.data s.off else 0

def sGetLE32 (s : GoSlice UInt8) : UInt32 :=
  if 4 ≤ s.len ∧ s.off + 4 ≤ s.data.size then getLE32 s.data s.off else 0

def sGetLE64 (s : GoSlice UInt8) : UInt64 :=
  if 8 ≤ s.len ∧ s.off + 8 ≤ s.data.size then getLE64 s.data s.off else 0

def sGetBE16 (s : GoSlice UInt8) : UInt16 :=
  if 2 ≤ s.len ∧ s.off + 2 ≤ s.data.size then getBE16 s.data s.off else 0

def sGetBE32 (s : GoSlice UInt8) : UInt32 :=
  if 4 ≤ s.len ∧ s.off + 4 ≤ s.data.size then getBE32 s.data s.off else 0

def sGetBE64 (s : GoSlice UInt8) : UInt64 :=
  if 8 ≤ s.len ∧ s.off + 8 ≤ s.data.size then getBE64 s.data s.off else 0

def sPutLE16 (s : GoSlice UInt8) (v : UInt16) : GoSlice UInt8 :=
  if 2 ≤ s.len ∧ s.off + 2 ≤ s.data.size then { s with data := putLE16 s.data s.off v } else s

def sPutLE32 (s : GoSlice UInt8) (v : UInt32) : GoSlice UInt8 :=
  if 4 ≤ s.len ∧ s.off + 4 ≤ s.data.size then { s with data := putLE32 s.data s.off v } else s

def sPutLE64 (s : GoSlice UInt8) (v : UInt64) : GoSlice UInt8 :=
  if 8 ≤ s.len ∧ s.off + 8 ≤ s.data.size then { s with data := putLE64 s.data s.off v } else s

def sPutBE16 (s : GoSlice UInt8) (v : UInt16) : GoSlice UInt8 :=
  if 2 ≤ s.len ∧ s.off + 2 ≤ s.data.size then { s with data := putBE16 s.data s.off v } else s

def sPutBE32 (s : GoSlice UInt8) (v : UInt32) : GoSlice UInt8 :=
  if 4 ≤ s.len ∧ s.off + 4 ≤ s.data.size then { s with data := putBE32 s.data s.off v } else s

def sPutBE64 (s : GoSlice UInt8) (v : UInt64) : GoSlice UInt8 :=
  if 8 ≤ s.len ∧ s.off + 8 ≤ s.data.size then { s with data := putBE64 s.data s.off v } else s

-- =============================================================================
-- 6. Total Structural Loop Combinators
-- =============================================================================

private def forRangeAux {σ : Type} (i : Int) (body : Int → σ → σ) : Nat → σ → σ
  | 0, st => st
  | n + 1, st => forRangeAux (i + 1) body n (body i st)

/-- Ascending half-open loop: `for i := start; i < stop; i++`. -/
def forRange {σ : Type} (start stop : Int) (state : σ) (body : Int → σ → σ) : σ :=
  if start < stop then
    forRangeAux start body (stop - start).toNat state
  else
    state

private def forStepAux {σ : Type} (i step : Int) (body : Int → σ → σ) : Nat → σ → σ
  | 0, st => st
  | n + 1, st => forStepAux (i + step) step body n (body i st)

/-- Strided loop: for `step > 0` runs `i < stop`, for `step < 0` runs `i > stop`. -/
def forRangeStep {σ : Type} (start stop step : Int) (state : σ) (body : Int → σ → σ) : σ :=
  if step > 0 then
    if start < stop then
      let diff := (stop - start).toNat
      let s := step.toNat
      let count := (diff + s - 1) / s
      forStepAux start step body count state
    else
      state
  else if step < 0 then
    if start > stop then
      let diff := (start - stop).toNat
      let s := (-step).toNat
      let count := (diff + s - 1) / s
      forStepAux start step body count state
    else
      state
  else
    state

/-- Descending inclusive loop: `for i := start; i >= stop; i--`. -/
def forDown {σ : Type} (start stop : Int) (state : σ) (body : Int → σ → σ) : σ :=
  if start ≥ stop then
    forStepAux start (-1) body ((start - stop).toNat + 1) state
  else
    state

/-- Fuel-bounded general loop: iterates while `step` returns `some next`. -/
def forFuel {σ : Type} : Nat → σ → (σ → Option σ) → σ
  | 0, state, _ => state
  | fuel + 1, state, step =>
    match step state with
    | none => state
    | some next => forFuel fuel next step

/-- Structured loop control flow supporting continue, break, and early return. -/
inductive LoopCtl (σ ρ : Type) where
  | cont (s : σ)
  | brk (s : σ)
  | ret (r : ρ)
  deriving Repr, BEq

private def forStepCtlAux {σ ρ : Type} (i step : Int) (body : Int → σ → LoopCtl σ ρ) :
    Nat → σ → LoopCtl σ ρ
  | 0, st => .cont st
  | n + 1, st =>
    match body i st with
    | .cont next => forStepCtlAux (i + step) step body n next
    | .brk next => .brk next
    | .ret r => .ret r

def forRangeCtl {σ ρ : Type} (start stop : Int) (state : σ)
    (body : Int → σ → LoopCtl σ ρ) : LoopCtl σ ρ :=
  if start < stop then
    forStepCtlAux start 1 body (stop - start).toNat state
  else
    .cont state

def forRangeStepCtl {σ ρ : Type} (start stop step : Int) (state : σ)
    (body : Int → σ → LoopCtl σ ρ) : LoopCtl σ ρ :=
  if step > 0 then
    if start < stop then
      let diff := (stop - start).toNat
      let s := step.toNat
      let count := (diff + s - 1) / s
      forStepCtlAux start step body count state
    else
      .cont state
  else if step < 0 then
    if start > stop then
      let diff := (start - stop).toNat
      let s := (-step).toNat
      let count := (diff + s - 1) / s
      forStepCtlAux start step body count state
    else
      .cont state
  else
    .cont state

def forDownCtl {σ ρ : Type} (start stop : Int) (state : σ)
    (body : Int → σ → LoopCtl σ ρ) : LoopCtl σ ρ :=
  if start ≥ stop then
    forStepCtlAux start (-1) body ((start - stop).toNat + 1) state
  else
    .cont state

def forFuelCtl {σ ρ : Type} : Nat → σ → (σ → LoopCtl σ ρ) → LoopCtl σ ρ
  | 0, state, _ => .cont state
  | fuel + 1, state, step =>
    match step state with
    | .cont next => forFuelCtl fuel next step
    | .brk next => .brk next
    | .ret r => .ret r

-- =============================================================================
-- 7. Algebraic Soundness Theorems
-- =============================================================================

theorem int32SafeBool_iff (x : Int) :
    int32SafeBool x = true ↔ int32Safe x := by
  unfold int32SafeBool int32Safe
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem shlU64_ge_width (x : UInt64) (n : Nat) (hn : 64 ≤ n) :
    shlU64 x n = 0 := by
  unfold shlU64
  simp [hn]

theorem shrU64_ge_width (x : UInt64) (n : Nat) (hn : 64 ≤ n) :
    shrU64 x n = 0 := by
  unfold shrU64
  simp [hn]

theorem sarI32_ge_width_neg (x : Int32) (n : Nat) (hn : 32 ≤ n) (hx : x.toInt < 0) :
    sarI32 x n = Int32.ofInt (-1) := by
  unfold sarI32
  simp [hn, hx]

theorem sarI32_ge_width_nonneg (x : Int32) (n : Nat) (hn : 32 ≤ n) (hx : 0 ≤ x.toInt) :
    sarI32 x n = 0 := by
  unfold sarI32
  have hnot : ¬ (x.toInt < 0) := by omega
  simp [hn, hnot]

theorem mul64_exact (x y : UInt64) :
    (mul64 x y).1.toNat * 2 ^ 64 + (mul64 x y).2.toNat = x.toNat * y.toNat := by
  unfold mul64
  simp only [UInt64.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
  have hprod : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hle := Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
    have hlt : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt hle hlt
  have hdiv : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hmod : x.toNat * y.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt hmod]
  have hdm := Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 64)
  rw [Nat.mul_comm]
  exact hdm

theorem add64_exact (x y carry : UInt64) :
    (add64 x y carry).1.toNat + (add64 x y carry).2.toNat * 2 ^ 64 =
      x.toNat + y.toNat + carry.toNat := by
  unfold add64
  simp only [UInt64.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
  have hc : carry.toNat < 2 ^ 64 := carry.toBitVec.isLt
  have hdiv : (x.toNat + y.toNat + carry.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
  have hmod : (x.toNat + y.toNat + carry.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt hmod]
  omega

theorem sub64_exact (x y borrow : UInt64) :
    (sub64 x y borrow).1.toNat + y.toNat + borrow.toNat =
      x.toNat + (sub64 x y borrow).2.toNat * 2 ^ 64 := by
  unfold sub64
  dsimp only
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
  have hb : borrow.toNat < 2 ^ 64 := borrow.toBitVec.isLt
  by_cases h1 : x.toNat ≥ y.toNat + borrow.toNat
  · simp only [h1, ↓reduceIte, UInt64.toNat_ofNat]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0]
    have hlt : x.toNat - (y.toNat + borrow.toNat) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · by_cases h2 : x.toNat + 2 ^ 64 ≥ y.toNat + borrow.toNat
    · simp only [h1, h2, ↓reduceIte, UInt64.toNat_ofNat]
      have h1' : (1 : UInt64).toNat = 1 := rfl
      rw [h1']
      have hlt : x.toNat + 2 ^ 64 - (y.toNat + borrow.toNat) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · simp only [h1, h2, ↓reduceIte, UInt64.toNat_ofNat]
      have h2' : (2 : UInt64).toNat = 2 := rfl
      rw [h2']
      have hlt : x.toNat + 2 * 2 ^ 64 - (y.toNat + borrow.toNat) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega

private theorem getD_setIfInBounds_self {α : Type} (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) :
    (a.setIfInBounds i v).getD i d = v := by
  unfold Array.getD
  have hs : i < (a.setIfInBounds i v).size := by
    rw [Array.size_setIfInBounds]
    exact hi
  rw [dif_pos hs]
  exact Array.getElem_setIfInBounds_self a v hs

private theorem getD_setIfInBounds_ne {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hne : i ≠ j) :
    (a.setIfInBounds i v).getD j d = a.getD j d := by
  unfold Array.getD
  by_cases hj : j < a.size
  · have hs : j < (a.setIfInBounds i v).size := by
      rw [Array.size_setIfInBounds]
      exact hj
    rw [dif_pos hs, dif_pos hj]
    exact Array.getElem_setIfInBounds_ne a v hs hne
  · have hs : ¬ (j < (a.setIfInBounds i v).size) := by
      rw [Array.size_setIfInBounds]
      exact hj
    rw [dif_neg hs, dif_neg hj]

private theorem u8_toUInt64_getLsbD (b : UInt8) (i : Nat) :
    b.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  simp only [UInt8.toUInt64, BitVec.getLsbD, UInt8.toNat]
  by_cases hi : i < 8
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem u64_toUInt8_getLsbD (v : UInt64) (i : Nat) :
    v.toUInt8.toBitVec.getLsbD i = (decide (i < 8) && v.toBitVec.getLsbD i) := by
  simp only [UInt64.toUInt8, Nat.toUInt8, UInt8.ofNat, BitVec.ofNat, BitVec.getLsbD, UInt64.toNat]
  exact Nat.testBit_mod_two_pow v.toBitVec.toNat 8 i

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

private theorem u64_byte_shift_getLsbD (v k : UInt64) (n : Nat) (hkn : k.toNat = n) (hn : n < 64)
    (i : Nat) :
    ((v >>> k).toUInt8.toUInt64.toBitVec).getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD (n + i)) := by
  rw [u8_toUInt64_getLsbD, u64_toUInt8_getLsbD, UInt64.toBitVec_shiftRight]
  have hmod : (k.toBitVec % 64).toNat = n := by
    rw [BitVec.toNat_umod]
    change k.toNat % 64 = n
    rw [hkn]
    exact Nat.mod_eq_of_lt hn
  change (decide (i < 8) && (decide (i < 8) && (v.toBitVec >>> (k.toBitVec % 64).toNat).getLsbD i)) = _
  rw [BitVec.getLsbD_ushiftRight, hmod]
  cases decide (i < 8) <;> simp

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

private theorem u64_shl_getLsbD (x k : UInt64) (n : Nat) (hkn : k.toNat = n) (hn : n < 64)
    (i : Nat) :
    (x <<< k).toBitVec.getLsbD i =
      (decide (i < 64) && !decide (i < n) && x.toBitVec.getLsbD (i - n)) := by
  rw [UInt64.toBitVec_shiftLeft]
  have hmod : (k.toBitVec % 64).toNat = n := by
    rw [BitVec.toNat_umod]
    change k.toNat % 64 = n
    rw [hkn]
    exact Nat.mod_eq_of_lt hn
  change (x.toBitVec <<< (k.toBitVec % 64).toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft, hmod]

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

private theorem getD_putLE64_bytes (a : Array UInt8) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ a.size) :
    (putLE64 a off v).getD off 0 = v.toUInt8 ∧
    (putLE64 a off v).getD (off + 1) 0 = (v >>> 8).toUInt8 ∧
    (putLE64 a off v).getD (off + 2) 0 = (v >>> 16).toUInt8 ∧
    (putLE64 a off v).getD (off + 3) 0 = (v >>> 24).toUInt8 ∧
    (putLE64 a off v).getD (off + 4) 0 = (v >>> 32).toUInt8 ∧
    (putLE64 a off v).getD (off + 5) 0 = (v >>> 40).toUInt8 ∧
    (putLE64 a off v).getD (off + 6) 0 = (v >>> 48).toUInt8 ∧
    (putLE64 a off v).getD (off + 7) 0 = (v >>> 56).toUInt8 := by
  unfold putLE64
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_self _ _ _ _ (by omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]

private theorem getD_putBE64_bytes (a : Array UInt8) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ a.size) :
    (putBE64 a off v).getD off 0 = (v >>> 56).toUInt8 ∧
    (putBE64 a off v).getD (off + 1) 0 = (v >>> 48).toUInt8 ∧
    (putBE64 a off v).getD (off + 2) 0 = (v >>> 40).toUInt8 ∧
    (putBE64 a off v).getD (off + 3) 0 = (v >>> 32).toUInt8 ∧
    (putBE64 a off v).getD (off + 4) 0 = (v >>> 24).toUInt8 ∧
    (putBE64 a off v).getD (off + 5) 0 = (v >>> 16).toUInt8 ∧
    (putBE64 a off v).getD (off + 6) 0 = (v >>> 8).toUInt8 ∧
    (putBE64 a off v).getD (off + 7) 0 = v.toUInt8 := by
  unfold putBE64
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_self _ _ _ _ (by omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]

private theorem getD_putLE32_bytes (a : Array UInt8) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ a.size) :
    (putLE32 a off v).getD off 0 = v.toUInt8 ∧
    (putLE32 a off v).getD (off + 1) 0 = (v >>> 8).toUInt8 ∧
    (putLE32 a off v).getD (off + 2) 0 = (v >>> 16).toUInt8 ∧
    (putLE32 a off v).getD (off + 3) 0 = (v >>> 24).toUInt8 := by
  unfold putLE32
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_self _ _ _ _ (by omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega), getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_ne _ _ _ _ _ (by omega),
      getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]
  · rw [getD_setIfInBounds_self _ _ _ _ (by simp [Array.size_setIfInBounds]; omega)]

theorem getLE64_putLE64_roundtrip (a : Array UInt8) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ a.size) :
    getLE64 (putLE64 a off v) off = v := by
  unfold getLE64
  rcases getD_putLE64_bytes a off v h with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
    u64_shl_getLsbD _ 8 8 rfl (by omega), u64_shl_getLsbD _ 16 16 rfl (by omega),
    u64_shl_getLsbD _ 24 24 rfl (by omega), u64_shl_getLsbD _ 32 32 rfl (by omega),
    u64_shl_getLsbD _ 40 40 rfl (by omega), u64_shl_getLsbD _ 48 48 rfl (by omega),
    u64_shl_getLsbD _ 56 56 rfl (by omega),
    u8_toUInt64_getLsbD, u64_toUInt8_getLsbD,
    u64_byte_shift_getLsbD _ 8 8 rfl (by omega), u64_byte_shift_getLsbD _ 16 16 rfl (by omega),
    u64_byte_shift_getLsbD _ 24 24 rfl (by omega), u64_byte_shift_getLsbD _ 32 32 rfl (by omega),
    u64_byte_shift_getLsbD _ 40 40 rfl (by omega), u64_byte_shift_getLsbD _ 48 48 rfl (by omega),
    u64_byte_shift_getLsbD _ 56 56 rfl (by omega)]
  by_cases h0 : i < 8
  · simp [hi, h0, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h1 : i < 16
    · have ha : 8 + (i - 8) = i := by omega
      simp [hi, h0, h1, show i - 8 < 8 by omega, ha, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
    · by_cases h2 : i < 24
      · have ha : 16 + (i - 16) = i := by omega
        simp [hi, h0, h1, h2, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, ha,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      · by_cases h3 : i < 32
        · have ha : 24 + (i - 24) = i := by omega
          simp [hi, h0, h1, h2, h3, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, ha, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega]
        · by_cases h4 : i < 40
          · have ha : 32 + (i - 32) = i := by omega
            simp [hi, h0, h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, ha, show i < 48 by omega,
              show i < 56 by omega]
          · by_cases h5 : i < 48
            · have ha : 40 + (i - 40) = i := by omega
              simp [hi, h0, h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 40 < 8 by omega, ha, show i < 56 by omega]
            · by_cases h6 : i < 56
              · have ha : 48 + (i - 48) = i := by omega
                simp [hi, h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show i - 48 < 8 by omega, ha]
              · have ha : 56 + (i - 56) = i := by omega
                simp [hi, h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show i - 56 < 8 by omega, ha]

theorem getBE64_putBE64_roundtrip (a : Array UInt8) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ a.size) :
    getBE64 (putBE64 a off v) off = v := by
  unfold getBE64
  rcases getD_putBE64_bytes a off v h with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
    u64_shl_getLsbD _ 8 8 rfl (by omega), u64_shl_getLsbD _ 16 16 rfl (by omega),
    u64_shl_getLsbD _ 24 24 rfl (by omega), u64_shl_getLsbD _ 32 32 rfl (by omega),
    u64_shl_getLsbD _ 40 40 rfl (by omega), u64_shl_getLsbD _ 48 48 rfl (by omega),
    u64_shl_getLsbD _ 56 56 rfl (by omega),
    u8_toUInt64_getLsbD, u64_toUInt8_getLsbD,
    u64_byte_shift_getLsbD _ 8 8 rfl (by omega), u64_byte_shift_getLsbD _ 16 16 rfl (by omega),
    u64_byte_shift_getLsbD _ 24 24 rfl (by omega), u64_byte_shift_getLsbD _ 32 32 rfl (by omega),
    u64_byte_shift_getLsbD _ 40 40 rfl (by omega), u64_byte_shift_getLsbD _ 48 48 rfl (by omega),
    u64_byte_shift_getLsbD _ 56 56 rfl (by omega)]
  by_cases h0 : i < 8
  · simp [hi, h0, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h1 : i < 16
    · have ha : 8 + (i - 8) = i := by omega
      simp [hi, h0, h1, show i - 8 < 8 by omega, ha, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
    · by_cases h2 : i < 24
      · have ha : 16 + (i - 16) = i := by omega
        simp [hi, h0, h1, h2, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, ha,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      · by_cases h3 : i < 32
        · have ha : 24 + (i - 24) = i := by omega
          simp [hi, h0, h1, h2, h3, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, ha, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega]
        · by_cases h4 : i < 40
          · have ha : 32 + (i - 32) = i := by omega
            simp [hi, h0, h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, ha, show i < 48 by omega,
              show i < 56 by omega]
          · by_cases h5 : i < 48
            · have ha : 40 + (i - 40) = i := by omega
              simp [hi, h0, h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 40 < 8 by omega, ha, show i < 56 by omega]
            · by_cases h6 : i < 56
              · have ha : 48 + (i - 48) = i := by omega
                simp [hi, h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show i - 48 < 8 by omega, ha]
              · have ha : 56 + (i - 56) = i := by omega
                simp [hi, h0, h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show i - 56 < 8 by omega, ha]

theorem getLE32_putLE32_roundtrip (a : Array UInt8) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ a.size) :
    getLE32 (putLE32 a off v) off = v := by
  unfold getLE32
  rcases getD_putLE32_bytes a off v h with ⟨hb0, hb1, hb2, hb3⟩
  rw [hb0, hb1, hb2, hb3]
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

theorem forRange_empty {σ : Type} (start stop : Int) (state : σ) (body : Int → σ → σ)
    (h : stop ≤ start) :
    forRange start stop state body = state := by
  unfold forRange
  have hnot : ¬ (start < stop) := by omega
  simp [hnot]

private theorem forRangeAux_succ {σ : Type} (n : Nat) (i : Int) (body : Int → σ → σ) (st : σ) :
    forRangeAux i body (n + 1) st = body (i + (n : Int)) (forRangeAux i body n st) := by
  induction n generalizing i st with
  | zero =>
    simp [forRangeAux]
  | succ k ih =>
    change forRangeAux (i + 1) body (k + 1) (body i st) =
      body (i + ((k + 1 : Nat) : Int)) (forRangeAux (i + 1) body k (body i st))
    rw [ih (i + 1) (body i st)]
    have hidx : i + 1 + (k : Int) = i + ((k + 1 : Nat) : Int) := by omega
    rw [hidx]

theorem forRange_succ {σ : Type} (start stop : Int) (state : σ) (body : Int → σ → σ)
    (h : start ≤ stop) :
    forRange start (stop + 1) state body = body stop (forRange start stop state body) := by
  unfold forRange
  have hlt : start < stop + 1 := by omega
  rw [if_pos hlt]
  have hcnt : (stop + 1 - start).toNat = (stop - start).toNat + 1 := by omega
  rw [hcnt, forRangeAux_succ]
  have hidx : start + ((stop - start).toNat : Int) = stop := by omega
  rw [hidx]
  by_cases hlt2 : start < stop
  · rw [if_pos hlt2]
  · rw [if_neg hlt2]
    have hzero : (stop - start).toNat = 0 := by omega
    rw [hzero]
    rfl

theorem forRange_step {σ : Type} (start stop : Int) (state : σ) (body : Int → σ → σ)
    (h : start < stop) :
    forRange start stop state body = forRange (start + 1) stop (body start state) body := by
  unfold forRange
  rw [if_pos h]
  have hcnt : (stop - start).toNat = (stop - (start + 1)).toNat + 1 := by omega
  rw [hcnt]
  simp only [forRangeAux]
  by_cases h2 : start + 1 < stop
  · rw [if_pos h2]
  · rw [if_neg h2]
    have hzero : (stop - (start + 1)).toNat = 0 := by omega
    rw [hzero]
    rfl

theorem sLen_subSlice {α : Type} (s : GoSlice α) (lo hi : Int)
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    sLen (subSlice s lo hi) = hi - lo := by
  unfold sLen subSlice
  simp only [Int.ofNat_eq_coe]
  omega

theorem sGet_sSet_same {α : Type} [Inhabited α] (s : GoSlice α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hlt : i < sLen s) (hbound : s.off + i.toNat < s.data.size) :
    sGet (sSet s i v) i = v := by
  unfold sGet sSet sLen at *
  have hnot : ¬ (i < 0) := by omega
  have hidx : i.toNat < s.len := by
    rw [Int.ofNat_eq_coe] at hlt
    omega
  simp only [hnot, ↓reduceIte, hidx]
  exact getD_setIfInBounds_self s.data (s.off + i.toNat) v default hbound

theorem sGet_sSet_other {α : Type} [Inhabited α] (s : GoSlice α) (i j : Int) (v : α)
    (hne : i ≠ j) :
    sGet (sSet s i v) j = sGet s j := by
  unfold sGet sSet
  by_cases hi0 : i < 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte]
    by_cases hilt : i.toNat < s.len
    · simp only [hilt, ↓reduceIte]
      by_cases hj0 : j < 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte]
        by_cases hjlt : j.toNat < s.len
        · simp only [hjlt, ↓reduceIte]
          have hneNat : s.off + i.toNat ≠ s.off + j.toNat := by omega
          exact getD_setIfInBounds_ne s.data (s.off + i.toNat) (s.off + j.toNat) v default hneNat
        · simp [hjlt]
    · simp [hilt]

theorem sGetLE64_short_eq_zero (s : GoSlice UInt8) (h : s.len < 8) :
    sGetLE64 s = 0 := by
  unfold sGetLE64
  have hnot : ¬ (8 ≤ s.len ∧ s.off + 8 ≤ s.data.size) := by omega
  simp [hnot]

theorem sPutLE64_short_unchanged (s : GoSlice UInt8) (v : UInt64) (h : s.len < 8) :
    sPutLE64 s v = s := by
  unfold sPutLE64
  have hnot : ¬ (8 ≤ s.len ∧ s.off + 8 ≤ s.data.size) := by omega
  simp [hnot]

theorem sGetLE64_sPutLE64_roundtrip (s : GoSlice UInt8) (v : UInt64)
    (hlen : 8 ≤ s.len) (hbound : s.off + 8 ≤ s.data.size) :
    sGetLE64 (sPutLE64 s v) = v := by
  unfold sGetLE64 sPutLE64
  have hsize : (putLE64 s.data s.off v).size = s.data.size := by
    simp [putLE64, Array.size_setIfInBounds]
  simp only [hlen, hbound, and_self, ↓reduceIte, hsize]
  exact getLE64_putLE64_roundtrip s.data s.off v hbound

theorem sGetBE64_sPutBE64_roundtrip (s : GoSlice UInt8) (v : UInt64)
    (hlen : 8 ≤ s.len) (hbound : s.off + 8 ≤ s.data.size) :
    sGetBE64 (sPutBE64 s v) = v := by
  unfold sGetBE64 sPutBE64
  have hsize : (putBE64 s.data s.off v).size = s.data.size := by
    simp [putBE64, Array.size_setIfInBounds]
  simp only [hlen, hbound, and_self, ↓reduceIte, hsize]
  exact getBE64_putBE64_roundtrip s.data s.off v hbound

theorem sGetLE32_sPutLE32_roundtrip (s : GoSlice UInt8) (v : UInt32)
    (hlen : 4 ≤ s.len) (hbound : s.off + 4 ≤ s.data.size) :
    sGetLE32 (sPutLE32 s v) = v := by
  unfold sGetLE32 sPutLE32
  have hsize : (putLE32 s.data s.off v).size = s.data.size := by
    simp [putLE32, Array.size_setIfInBounds]
  simp only [hlen, hbound, and_self, ↓reduceIte, hsize]
  exact getLE32_putLE32_roundtrip s.data s.off v hbound

end Spec.GoModel.Runtime

#print axioms Spec.GoModel.Runtime.int32SafeBool_iff
#print axioms Spec.GoModel.Runtime.shlU64_ge_width
#print axioms Spec.GoModel.Runtime.shrU64_ge_width
#print axioms Spec.GoModel.Runtime.sarI32_ge_width_neg
#print axioms Spec.GoModel.Runtime.sarI32_ge_width_nonneg
#print axioms Spec.GoModel.Runtime.mul64_exact
#print axioms Spec.GoModel.Runtime.add64_exact
#print axioms Spec.GoModel.Runtime.sub64_exact
#print axioms Spec.GoModel.Runtime.getLE64_putLE64_roundtrip
#print axioms Spec.GoModel.Runtime.getBE64_putBE64_roundtrip
#print axioms Spec.GoModel.Runtime.getLE32_putLE32_roundtrip
#print axioms Spec.GoModel.Runtime.forRange_empty
#print axioms Spec.GoModel.Runtime.forRange_succ
#print axioms Spec.GoModel.Runtime.forRange_step
#print axioms Spec.GoModel.Runtime.sLen_subSlice
#print axioms Spec.GoModel.Runtime.sGet_sSet_same
#print axioms Spec.GoModel.Runtime.sGet_sSet_other
#print axioms Spec.GoModel.Runtime.sGetLE64_short_eq_zero
#print axioms Spec.GoModel.Runtime.sPutLE64_short_unchanged
#print axioms Spec.GoModel.Runtime.sGetLE64_sPutLE64_roundtrip
#print axioms Spec.GoModel.Runtime.sGetBE64_sPutBE64_roundtrip
#print axioms Spec.GoModel.Runtime.sGetLE32_sPutLE32_roundtrip
