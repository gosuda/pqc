import Spec.Refinement.RootProtocols
import Spec.GoModel.Wire
import Spec.WireV3

set_option autoImplicit false

namespace Spec.WireV3

/-- A failed read returns zero, including when the signed offset is negative.
The byte fold is independent of machine integer width. -/
def decodeWindow (count len : Nat) (byteAt : Nat → Nat) (off : Int)
    (decode : List Nat → Nat) : Nat × Bool :=
  if off ≥ 0 ∧ off.toNat + count ≤ len then
    (decode ((List.range count).map (fun i => byteAt (off.toNat + i))), true)
  else (0, false)

/-- Expected observations of the Wire v3 bounds core, in API error precedence.
This does not parse the start-header octets: it takes their already-decoded mode. -/
def streamBounds (len family mode : Nat) (supported auth : Bool) (size : Int)
    (chunkAt : Nat → Nat) : Int × Int × Int × Nat × UInt8 :=
  let allowed := [(1, 1), (3, 1), (3, 3), (4, 1), (4, 2)]
  if ¬ (supported = true ∧ 0 ≤ size ∧ size ≤ 1048576) then (0, 0, 0, 0, 4)
  else if (family, mode) ∉ allowed then (0, 0, 0, 0, 3)
  else if size + 6 > (len : Int) then (0, 0, 0, 0, 5)
  else
    let chunk := chunkAt (size + 2).toNat
    if (if auth then 65536 else 1024) ≤ chunk ∧ chunk ≤ 1048576 then
      (2, size + 2, size + 6, chunk, 0)
    else (0, 0, 0, 0, 3)

end Spec.WireV3

namespace Spec.Refinement.WireTranslation

open Spec.GoModel.Runtime

inductive Width where
  | bits32 | bits64
  deriving Repr, DecidableEq

private def half : Width → Int
  | .bits32 => 2147483648
  | .bits64 => 9223372036854775808

def represents (w : Width) (n : Int) : Prop := -half w ≤ n ∧ n < half w

/-- Go's signed arithmetic is two's complement, including overflow. -/
def signed (w : Width) (n : Int) : Int :=
  if -half w ≤ n ∧ n < half w then n else (n + half w) % (2 * half w) - half w

abbrev Bytes := GoSlice UInt8
abbrev Params := Spec.GoModel.Wire.streamHeaderParams

/-- None is an out-of-bounds access (or an intentionally intercepted branch).
The array window uses the same carrier as the existing Go model, not its defaulting accessor. -/
abbrev Eval := Option
abbrev Probe := Option (Nat × Bool)

def readE (b : Eval Bytes) (i : Eval Int) : Eval UInt8 := do
  let b ← b
  let i ← i
  if 0 ≤ i ∧ i.toNat < b.len then b.data[b.off + i.toNat]? else none

def mapE {α β : Type} (f : α → β) (x : Eval α) : Eval β := do
  let x ← x
  pure (f x)

def zipE {α β γ : Type} (f : α → β → γ) (x : Eval α) (y : Eval β) : Eval γ := do
  let x ← x
  let y ← y
  pure (f x y)

def andE (x y : Eval Bool) : Eval Bool := do
  if ← x then y else pure false

def orE (x y : Eval Bool) : Eval Bool := do
  if ← x then pure true else y

def branch (probe : Probe) (site : Nat) (cond : Eval Bool) : Eval Bool := do
  let choice ← cond
  if probe = some (site, choice) then none else pure choice

-- Commands in this block are lowered from Go's typed AST by tools/go2lean/cmd/wirecheck.
-- Extractor and Go's build selection, parser and type checker are trusted.
-- BEGIN CHECKED WIRE IR
def ir_decodeU16BE (w : Width) (probe : Probe) (v0 : Bytes) (v1 : Int) : Eval (UInt16 × Bool) := do
  if ← branch probe 0 (orE (zipE (fun x y => decide (x < y)) (pure v1) (pure (0 : Int))) (zipE (fun x y => decide (y < x)) (pure v1) (zipE (fun x y => signed w (x - y)) (mapE (fun b : Bytes => (b.len : Int)) (pure v0)) (pure (2 : Int))))) then
    pure ((← (pure (0 : UInt16))), (← (pure (false : Bool))))
  else
    pure ((← (zipE (· + ·) (zipE (· * ·) (mapE UInt8.toUInt16 (readE (pure v0) (pure v1))) (pure (256 : UInt16))) (mapE UInt8.toUInt16 (readE (pure v0) (zipE (fun x y => signed w (x + y)) (pure v1) (pure (1 : Int))))))), (← (pure (true : Bool))))

def ir_decodeU32BE (w : Width) (probe : Probe) (v0 : Bytes) (v1 : Int) : Eval (UInt32 × Bool) := do
  if ← branch probe 0 (orE (zipE (fun x y => decide (x < y)) (pure v1) (pure (0 : Int))) (zipE (fun x y => decide (y < x)) (pure v1) (zipE (fun x y => signed w (x - y)) (mapE (fun b : Bytes => (b.len : Int)) (pure v0)) (pure (4 : Int))))) then
    pure ((← (pure (0 : UInt32))), (← (pure (false : Bool))))
  else
    let v2 ← (zipE (· + ·) (zipE (· + ·) (zipE (· + ·) (zipE (· * ·) (mapE UInt8.toUInt32 (readE (pure v0) (pure v1))) (pure (16777216 : UInt32))) (zipE (· * ·) (mapE UInt8.toUInt32 (readE (pure v0) (zipE (fun x y => signed w (x + y)) (pure v1) (pure (1 : Int))))) (pure (65536 : UInt32)))) (zipE (· * ·) (mapE UInt8.toUInt32 (readE (pure v0) (zipE (fun x y => signed w (x + y)) (pure v1) (pure (2 : Int))))) (pure (256 : UInt32)))) (mapE UInt8.toUInt32 (readE (pure v0) (zipE (fun x y => signed w (x + y)) (pure v1) (pure (3 : Int))))))
    pure ((← (pure v2)), (← (pure (true : Bool))))

def ir_isValidBoxStreamModeCore (_w : Width) (_probe : Probe) (v0 : UInt8) (v1 : UInt8) : Eval (Bool) := do
  pure ((← (orE (orE (andE (zipE (· == ·) (pure v0) (pure (1 : UInt8))) (zipE (· == ·) (pure v1) (pure (1 : UInt8)))) (andE (zipE (· == ·) (pure v0) (pure (3 : UInt8))) (orE (zipE (· == ·) (pure v1) (pure (1 : UInt8))) (zipE (· == ·) (pure v1) (pure (3 : UInt8)))))) (andE (zipE (· == ·) (pure v0) (pure (4 : UInt8))) (orE (zipE (· == ·) (pure v1) (pure (1 : UInt8))) (zipE (· == ·) (pure v1) (pure (2 : UInt8))))))))

def ir_validStreamChunkSize (_w : Width) (_probe : Probe) (v0 : Bool) (v1 : UInt32) : Eval (Bool) := do
  pure ((← (andE (orE (andE (pure v0) (zipE (fun x y => decide (y ≤ x)) (pure v1) (pure (65536 : UInt32)))) (andE (mapE Bool.not (pure v0)) (zipE (fun x y => decide (y ≤ x)) (pure v1) (pure (1024 : UInt32))))) (zipE (fun x y => decide (x ≤ y)) (pure v1) (pure (1048576 : UInt32))))))

def ir_validateStreamHeaderBounds (w : Width) (probe : Probe) (v0 : Bytes) (v1 : Params) : Eval (Int × Int × Int × UInt32 × UInt8) := do
  if ← branch probe 0 (orE (orE (mapE Bool.not (mapE (fun p : Params => p.modeSupported) (pure v1))) (zipE (fun x y => decide (x < y)) (mapE (fun p : Params => p.encOrSaltSize) (pure v1)) (pure (0 : Int)))) (zipE (fun x y => decide (y < x)) (mapE (fun p : Params => p.encOrSaltSize) (pure v1)) (pure (1048576 : Int)))) then
    pure ((← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : UInt32))), (← (pure (4 : UInt8))))
  else
    if ← branch probe 1 (mapE Bool.not (do ir_isValidBoxStreamModeCore w none (← (mapE (fun p : Params => p.family) (pure v1))) (← (mapE (fun p : Params => p.hdrMode) (pure v1))))) then
      pure ((← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : UInt32))), (← (pure (3 : UInt8))))
    else
      let v2 ← (zipE (fun x y => signed w (x + y)) (pure (2 : Int)) (mapE (fun p : Params => p.encOrSaltSize) (pure v1)))
      let v3 ← (zipE (fun x y => signed w (x + y)) (pure v2) (pure (4 : Int)))
      if ← branch probe 2 (zipE (fun x y => decide (x < y)) (mapE (fun b : Bytes => (b.len : Int)) (pure v0)) (pure v3)) then
        pure ((← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : UInt32))), (← (pure (5 : UInt8))))
      else
        let (v4, v5) ← (do ir_decodeU32BE w none (← (pure v0)) (← (pure v2)))
        if ← branch probe 3 (mapE Bool.not (pure v5)) then
          pure ((← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : UInt32))), (← (pure (5 : UInt8))))
        else
          if ← branch probe 4 (mapE Bool.not (do ir_validStreamChunkSize w none (← (mapE (fun p : Params => p.isAuthStream) (pure v1))) (← (pure v4)))) then
            pure ((← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : Int))), (← (pure (0 : UInt32))), (← (pure (3 : UInt8))))
          else
            pure ((← (pure (2 : Int))), (← (pure v2)), (← (pure v3)), (← (pure v4)), (← (pure (0 : UInt8))))

-- END CHECKED WIRE IR

/-- Shape of a Go slice, including nil and subslices with a nonzero backing offset. -/
def validSlice (w : Width) (b : Bytes) : Prop :=
  b.off + b.len ≤ b.data.size ∧ represents w (b.len : Int)

private def byteAt (b : Bytes) (n : Nat) : Nat := (b.data.getD (b.off + n) 0).toNat

private theorem read_in_bounds (b : Bytes) (i : Int)
    (hBacking : b.off + b.len ≤ b.data.size) (h0 : 0 ≤ i) (hi : i < (b.len : Int)) :
    readE (some b) (some i) = some (sGet b i) := by
  have hIndex : i.toNat < b.len := by omega
  have hData : b.off + i.toNat < b.data.size := by omega
  simp [readE, sGet, h0, Int.not_lt.mpr h0, hi, hIndex, hData, Array.getD]

private theorem signed_small (w : Width) (i : Int)
    (lo : -2147483648 ≤ i) (hi : i < 2147483648) : signed w i = i := by
  cases w <;> simp [signed, represents, half] <;> omega

private theorem decode_sub (w : Width) (b : Bytes) (k : Int)
    (hb : validSlice w b) (hk0 : 0 ≤ k) (hk4 : k ≤ 4) :
    signed w ((b.len : Int) - k) = (b.len : Int) - k := by
  have h := hb.2
  cases w <;> simp [signed, represents, half] at * <;> omega

private theorem decode_add (w : Width) (b : Bytes) (off k n : Int)
    (hb : validSlice w b) (h0 : 0 ≤ off) (hk : 0 ≤ k) (hn : k < n)
    (hEnd : off ≤ (b.len : Int) - n) :
    signed w (off + k) = off + k := by
  have h := hb.2
  cases w <;> simp [signed, represents, half] at * <;> omega

private theorem decode16_ir (w : Width) (b : Bytes) (off : Int) (hb : validSlice w b) :
    ir_decodeU16BE w none b off = some (Spec.GoModel.Wire.decodeU16BE b off) := by
  by_cases hNeg : off < 0
  · simp [ir_decodeU16BE, Spec.GoModel.Wire.decodeU16BE, branch, orE, zipE, sLen, hNeg]
  by_cases hEnd : (b.len : Int) - 2 < off
  · simp [ir_decodeU16BE, Spec.GoModel.Wire.decodeU16BE, branch, orE, zipE, mapE, sLen,
      hNeg, hEnd, decode_sub w b 2 hb (by decide) (by decide)]
  have h0 : 0 ≤ off := by omega
  have ha1 := decode_add w b off 1 2 hb h0 (by decide) (by decide) (by omega)
  simp [ir_decodeU16BE, Spec.GoModel.Wire.decodeU16BE, branch, orE, zipE, mapE, sLen,
    hNeg, hEnd, decode_sub w b 2 hb (by decide) (by decide), ha1,
    read_in_bounds b off hb.1 h0 (by omega), read_in_bounds b (off + 1) hb.1 (by omega) (by omega),
    u8ToU16]

private theorem decode32_ir (w : Width) (b : Bytes) (off : Int) (hb : validSlice w b) :
    ir_decodeU32BE w none b off = some (Spec.GoModel.Wire.decodeU32BE b off) := by
  by_cases hNeg : off < 0
  · simp [ir_decodeU32BE, Spec.GoModel.Wire.decodeU32BE, branch, orE, zipE, sLen, hNeg]
  by_cases hEnd : (b.len : Int) - 4 < off
  · simp [ir_decodeU32BE, Spec.GoModel.Wire.decodeU32BE, branch, orE, zipE, mapE, sLen,
      hNeg, hEnd, decode_sub w b 4 hb (by decide) (by decide)]
  have h0 : 0 ≤ off := by omega
  have ha1 := decode_add w b off 1 4 hb h0 (by decide) (by decide) (by omega)
  have ha2 := decode_add w b off 2 4 hb h0 (by decide) (by decide) (by omega)
  have ha3 := decode_add w b off 3 4 hb h0 (by decide) (by decide) (by omega)
  simp [ir_decodeU32BE, Spec.GoModel.Wire.decodeU32BE, branch, orE, zipE, mapE, sLen,
    hNeg, hEnd, decode_sub w b 4 hb (by decide) (by decide), ha1, ha2, ha3,
    read_in_bounds b off hb.1 h0 (by omega), read_in_bounds b (off + 1) hb.1 (by omega) (by omega),
    read_in_bounds b (off + 2) hb.1 (by omega) (by omega), read_in_bounds b (off + 3) hb.1 (by omega) (by omega), u8ToU32]

private theorem byteAt_sGet (b : Bytes) (i : Int) (h0 : 0 ≤ i) (hi : i < (b.len : Int)) :
    (sGet b i).toNat = byteAt b i.toNat := by
  have hIndex : i.toNat < b.len := by omega
  simp [sGet, byteAt, Int.not_lt.mpr h0, hi, hIndex]
  rfl

private theorem be16 (a b : UInt8) :
    (a.toUInt16 * 256 + b.toUInt16).toNat = a.toNat * 256 + b.toNat := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16]
  change (a.toNat * 256 % 65536 + b.toNat) % 65536 = _
  rw [Nat.mod_eq_of_lt (show a.toNat * 256 < 65536 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem be32 (a b c d : UInt8) :
    (a.toUInt32 * 16777216 + b.toUInt32 * 65536 + c.toUInt32 * 256 + d.toUInt32).toNat =
      a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
  change ((((a.toNat * 16777216 % 4294967296 + b.toNat * 65536 % 4294967296) %
    4294967296 + c.toNat * 256 % 4294967296) % 4294967296 + d.toNat) % 4294967296) = _
  repeat rw [Nat.mod_eq_of_lt (by omega)]

/-- The finite evaluator cannot fault and agrees on both values and the success bit,
including overlong and negative offsets. No bounds on the caller's requested window are assumed. -/
theorem decodeU16BE_translation (w : Width) (b : Bytes) (off : Int) (hb : validSlice w b) :
    ir_decodeU16BE w none b off = some (Spec.GoModel.Wire.decodeU16BE b off) ∧
    (let (x, ok) := Spec.GoModel.Wire.decodeU16BE b off; (x.toNat, ok)) =
      Spec.WireV3.decodeWindow 2 b.len (byteAt b) off Spec.WireV3.decodeU64be := by
  refine ⟨decode16_ir w b off hb, ?_⟩
  by_cases hNeg : off < 0
  · simp [Spec.GoModel.Wire.decodeU16BE, Spec.WireV3.decodeWindow, hNeg,
      show ¬ 0 ≤ off by omega]
  by_cases hEnd : (b.len : Int) - 2 < off
  · simp [Spec.GoModel.Wire.decodeU16BE, Spec.WireV3.decodeWindow, sLen, hNeg, hEnd,
      show ¬ off.toNat + 2 ≤ b.len by omega]
  have h0 : 0 ≤ off := by omega
  have hlen : off.toNat + 2 ≤ b.len := by omega
  have hm : ¬ (Int.ofNat b.len - 2 < off) := hEnd
  simp only [Spec.GoModel.Wire.decodeU16BE, Spec.WireV3.decodeWindow, sLen, hNeg, hm,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h0, hlen, and_self, Prod.fst,
    Prod.snd, u8ToU16, be16, byteAt_sGet b off h0 (by omega),
    byteAt_sGet b (off + 1) (by omega) (by omega), Int.toNat_add h0 (show (0 : Int) ≤ 1 by decide)]
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
    Spec.WireV3.decodeU64be, Spec.WireV3.decodeBEAux, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rfl

#print axioms Spec.Refinement.WireTranslation.decodeU16BE_translation

/-- The same total correspondence for a four-octet window. -/
theorem decodeU32BE_translation (w : Width) (b : Bytes) (off : Int) (hb : validSlice w b) :
    ir_decodeU32BE w none b off = some (Spec.GoModel.Wire.decodeU32BE b off) ∧
    (let (x, ok) := Spec.GoModel.Wire.decodeU32BE b off; (x.toNat, ok)) =
      Spec.WireV3.decodeWindow 4 b.len (byteAt b) off Spec.WireV3.decodeU64be := by
  refine ⟨decode32_ir w b off hb, ?_⟩
  by_cases hNeg : off < 0
  · simp [Spec.GoModel.Wire.decodeU32BE, Spec.WireV3.decodeWindow, hNeg,
      show ¬ 0 ≤ off by omega]
  by_cases hEnd : (b.len : Int) - 4 < off
  · simp [Spec.GoModel.Wire.decodeU32BE, Spec.WireV3.decodeWindow, sLen, hNeg, hEnd,
      show ¬ off.toNat + 4 ≤ b.len by omega]
  have h0 : 0 ≤ off := by omega
  have hlen : off.toNat + 4 ≤ b.len := by omega
  have hm : ¬ (Int.ofNat b.len - 4 < off) := hEnd
  simp only [Spec.GoModel.Wire.decodeU32BE, Spec.WireV3.decodeWindow, sLen, hNeg, hm,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h0, hlen, and_self, Prod.fst,
    Prod.snd, u8ToU32, be32, byteAt_sGet b off h0 (by omega),
    byteAt_sGet b (off + 1) (by omega) (by omega),
    byteAt_sGet b (off + 2) (by omega) (by omega), byteAt_sGet b (off + 3) (by omega) (by omega),
    Int.toNat_add h0 (show (0 : Int) ≤ 1 by decide), Int.toNat_add h0 (show (0 : Int) ≤ 2 by decide),
    Int.toNat_add h0 (show (0 : Int) ≤ 3 by decide)]
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    Spec.WireV3.decodeU64be, Spec.WireV3.decodeBEAux, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    show Int.toNat 1 = 1 from rfl, show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl,
    Prod.mk.injEq, and_true]
  omega

#print axioms Spec.Refinement.WireTranslation.decodeU32BE_translation

@[simp] private theorem andE_some (x y : Bool) :
    andE (some x) (some y) = some (x && y) := by cases x <;> rfl

@[simp] private theorem orE_some (x y : Bool) :
    orE (some x) (some y) = some (x || y) := by cases x <;> rfl

private theorem mode_ir (w : Width) (family mode : UInt8) :
    ir_isValidBoxStreamModeCore w none family mode =
      some (Spec.GoModel.Wire.isValidBoxStreamModeCore family mode) := by
  simp [ir_isValidBoxStreamModeCore, Spec.GoModel.Wire.isValidBoxStreamModeCore, zipE]

private theorem chunk_ir (w : Width) (auth : Bool) (chunk : UInt32) :
    ir_validStreamChunkSize w none auth chunk =
      some (Spec.GoModel.Wire.validStreamChunkSize auth chunk) := by
  simp [ir_validStreamChunkSize, Spec.GoModel.Wire.validStreamChunkSize, mapE, zipE]

private theorem decode32_present (b : Bytes) (off : Int) (h0 : 0 ≤ off)
    (hend : off + 4 ≤ (b.len : Int)) :
    (Spec.GoModel.Wire.decodeU32BE b off).2 = true := by
  simp [Spec.GoModel.Wire.decodeU32BE, sLen,
    show ¬ off < 0 by omega, show ¬ ((b.len : Int) - 4 < off) by omega]

private theorem header_ir (w : Width) (probe : Probe) (b : Bytes) (p : Params)
    (hb : validSlice w b) (hp : probe = none ∨ probe = some (3, true)) :
    ir_validateStreamHeaderBounds w probe b p =
      some (Spec.GoModel.Wire.validateStreamHeaderBounds b p) := by
  have b0 (c : Bool) : branch probe 0 (some c) = some c := by rcases hp with rfl | rfl <;> simp [branch]
  have b1 (c : Bool) : branch probe 1 (some c) = some c := by rcases hp with rfl | rfl <;> simp [branch]
  have b2 (c : Bool) : branch probe 2 (some c) = some c := by rcases hp with rfl | rfl <;> simp [branch]
  have b3 : branch probe 3 (some false) = some false := by rcases hp with rfl | rfl <;> simp [branch]
  have b4 (c : Bool) : branch probe 4 (some c) = some c := by rcases hp with rfl | rfl <;> simp [branch]
  by_cases hRej : (!p.modeSupported || decide (p.encOrSaltSize < 0) ||
      decide (1048576 < p.encOrSaltSize)) = true
  · simp [ir_validateStreamHeaderBounds, Spec.GoModel.Wire.validateStreamHeaderBounds,
      mapE, zipE, b0, hRej]
  have hSize0 : 0 ≤ p.encOrSaltSize := by
    by_cases h : p.encOrSaltSize < 0
    · simp [h] at hRej
    · omega
  have hSizeMax : p.encOrSaltSize ≤ 1048576 := by
    by_cases h : (1048576 : Int) < p.encOrSaltSize
    · simp [h] at hRej
    · omega
  have h2 := signed_small w (2 + p.encOrSaltSize) (by omega) (by omega)
  have h6 := signed_small w (2 + p.encOrSaltSize + 4) (by omega) (by omega)
  by_cases hMode : Spec.GoModel.Wire.isValidBoxStreamModeCore p.family p.hdrMode = true
  · by_cases hLen : (b.len : Int) < 2 + p.encOrSaltSize + 4
    · simp [ir_validateStreamHeaderBounds, Spec.GoModel.Wire.validateStreamHeaderBounds, sLen,
        mapE, zipE, b0, b1, b2, hRej, mode_ir, hMode, h2, h6, hLen]
    · have hOk := decode32_present b (2 + p.encOrSaltSize) (by omega) (by omega)
      simp [ir_validateStreamHeaderBounds, Spec.GoModel.Wire.validateStreamHeaderBounds, sLen,
        mapE, zipE, b0, b1, b2, b3, b4, hRej, mode_ir, hMode, h2, h6, hLen, decode32_ir w _ _ hb,
        hOk, chunk_ir]
      split <;> rfl
  · simp [ir_validateStreamHeaderBounds, Spec.GoModel.Wire.validateStreamHeaderBounds,
      mapE, zipE, b0, b1, hRej, mode_ir, hMode]

private theorem mode_spec (family mode : UInt8) :
    Spec.GoModel.Wire.isValidBoxStreamModeCore family mode = true ↔
      (family.toNat, mode.toNat) ∈ [(1, 1), (3, 1), (3, 3), (4, 1), (4, 2)] := by
  simp [Spec.GoModel.Wire.isValidBoxStreamModeCore, ← UInt8.toNat_inj]
  omega

private theorem chunk_spec (auth : Bool) (chunk : UInt32) :
    Spec.GoModel.Wire.validStreamChunkSize auth chunk = true ↔
      (if auth then 65536 else 1024) ≤ chunk.toNat ∧ chunk.toNat ≤ 1048576 := by
  cases auth <;>
    simp [Spec.GoModel.Wire.validStreamChunkSize, UInt32.le_iff_toNat_le]

/-- The four bytes used in the stream header are a complete big-endian field. -/
def streamChunkAt (b : Bytes) (decode : List Nat → Nat) (off : Nat) : Nat :=
  decode [byteAt b off, byteAt b (off + 1), byteAt b (off + 2), byteAt b (off + 3)]

private def observeHeader (r : Int × Int × Int × UInt32 × UInt8) :
    Int × Int × Int × Nat × UInt8 :=
  let (start, stop, len, chunk, code) := r
  (start, stop, len, chunk.toNat, code)

/-- Every representable Go header input produces exactly the specified tuple and error.
The probe variant would fault if the Go `!ok` guard after the U32 call were taken;
its equivalence proves that returning the second truncation error is unreachable. -/
theorem validateStreamHeaderBounds_translation
    (w : Width) (b : Bytes) (p : Params) (hb : validSlice w b) :
    ir_validateStreamHeaderBounds w none b p =
      some (Spec.GoModel.Wire.validateStreamHeaderBounds b p) ∧
    ir_validateStreamHeaderBounds w (some (3, true)) b p =
      some (Spec.GoModel.Wire.validateStreamHeaderBounds b p) ∧
    observeHeader (Spec.GoModel.Wire.validateStreamHeaderBounds b p) =
      Spec.WireV3.streamBounds b.len p.family.toNat p.hdrMode.toNat
        p.modeSupported p.isAuthStream p.encOrSaltSize
        (streamChunkAt b Spec.WireV3.decodeU64be) := by
  refine ⟨header_ir w none b p hb (Or.inl rfl), header_ir w _ b p hb (Or.inr rfl), ?_⟩
  have hRej : (!p.modeSupported || decide (p.encOrSaltSize < 0) ||
      decide (1048576 < p.encOrSaltSize)) = true ↔
      ¬ (p.modeSupported = true ∧ 0 ≤ p.encOrSaltSize ∧ p.encOrSaltSize ≤ 1048576) := by
    cases p.modeSupported <;> simp <;> omega
  unfold Spec.GoModel.Wire.validateStreamHeaderBounds
  dsimp only
  by_cases hSupported : p.modeSupported = true ∧ 0 ≤ p.encOrSaltSize ∧ p.encOrSaltSize ≤ 1048576
  · simp only [show ¬ ((!p.modeSupported || decide (p.encOrSaltSize < 0) ||
        decide (1048576 < p.encOrSaltSize)) = true) from fun h => (hRej.mp h) hSupported, ↓reduceIte]
    by_cases hMode : Spec.GoModel.Wire.isValidBoxStreamModeCore p.family p.hdrMode = true
    · by_cases hLen : (b.len : Int) < 2 + p.encOrSaltSize + 4
      · simp [Spec.WireV3.streamBounds, sLen, hSupported, hMode, (mode_spec _ _).mp hMode, hLen,
          show p.encOrSaltSize + 6 > (b.len : Int) by omega, observeHeader]
      have hEnd0 : 0 ≤ 2 + p.encOrSaltSize := by omega
      have hBound : (2 + p.encOrSaltSize).toNat + 4 ≤ b.len := by omega
      have hDecode := (decodeU32BE_translation w b (2 + p.encOrSaltSize) hb).2
      generalize hPair : Spec.GoModel.Wire.decodeU32BE b (2 + p.encOrSaltSize) = r at hDecode
      rcases r with ⟨chunk, ok⟩
      have hOff : (2 + p.encOrSaltSize).toNat = (p.encOrSaltSize + 2).toNat := by omega
      rw [hOff] at hBound
      have hVal : chunk.toNat = streamChunkAt b Spec.WireV3.decodeU64be
          (p.encOrSaltSize + 2).toNat := by
        have h := congrArg Prod.fst hDecode
        simpa [Spec.WireV3.decodeWindow, hEnd0, hBound, hOff, streamChunkAt] using h
      have hOK := decode32_present b (2 + p.encOrSaltSize) hEnd0 (by omega)
      rw [hPair] at hOK
      change ok = true at hOK
      have hChoice : ((if p.isAuthStream then 65536 else 1024) ≤
            streamChunkAt b Spec.WireV3.decodeU64be (p.encOrSaltSize + 2).toNat ∧
          streamChunkAt b Spec.WireV3.decodeU64be (p.encOrSaltSize + 2).toNat ≤ 1048576) ↔
          Spec.GoModel.Wire.validStreamChunkSize p.isAuthStream chunk = true := by
        rw [← hVal, chunk_spec]
      have hEndOrder : 2 + p.encOrSaltSize = p.encOrSaltSize + 2 := by omega
      have hLenOrder : p.encOrSaltSize + 2 + 4 = p.encOrSaltSize + 6 := by omega
      simp only [sLen, show ¬ (Int.ofNat b.len < 2 + p.encOrSaltSize + 4) from hLen,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hChunk : Spec.GoModel.Wire.validStreamChunkSize p.isAuthStream chunk = true
      all_goals simp [Spec.WireV3.streamBounds, hSupported, hMode, (mode_spec _ _).mp hMode,
        show ¬ p.encOrSaltSize + 6 > (b.len : Int) by omega, hPair, hOK, hChoice, hChunk,
        observeHeader, hEndOrder, hLenOrder, hVal]
    · have hNoMode := mt (mode_spec p.family p.hdrMode).mpr hMode
      simp [Spec.WireV3.streamBounds, hSupported, hMode, hNoMode, observeHeader]
  · simp only [hRej.mpr hSupported, ↓reduceIte]
    simp [Spec.WireV3.streamBounds, hSupported, observeHeader]

#print axioms Spec.Refinement.WireTranslation.validateStreamHeaderBounds_translation

example : signed .bits32 2147483648 = -2147483648 ∧
    signed .bits64 (-9223372036854775809) = 9223372036854775807 := by decide

private def decoderWitnesses (w : Width) : Bool :=
  let b : Bytes := ⟨#[0, 0xff, 0x81, 0xa5, 0x7f], 1, 4⟩
  let rejected := [-half w, -1, 4, half w - 4, half w - 1]
  rejected.all (fun off =>
    ir_decodeU16BE w none b off == some (0, false) &&
    ir_decodeU32BE w none b off == some (0, false)) &&
  ir_decodeU16BE w none b 2 == some (0xa57f, true) &&
  ir_decodeU32BE w none b 0 == some (0xff81a57f, true) &&
  ir_decodeU16BE w (some (0, true)) b 3 == none &&
  ir_decodeU32BE w (some (0, true)) b 1 == none &&
  ir_decodeU16BE w (some (0, false)) b 2 == none &&
  ir_decodeU32BE w (some (0, false)) b 0 == none &&
  ir_decodeU16BE w none ⟨#[], 0, 0⟩ 0 == some (0, false) &&
  ir_decodeU32BE w none ⟨#[], 0, 0⟩ 0 == some (0, false)

example : [.bits32, .bits64].all decoderWitnesses = true := by decide

private def headerWitnesses (w : Width) : Bool :=
  let p : Params := ⟨1, 1, true, false, 1⟩
  let b : Bytes := ⟨#[0, 0, 0, 0x42, 0, 0, 4, 0], 1, 7⟩
  let empty : Bytes := ⟨#[], 0, 0⟩
  let short : Bytes := ⟨b.data, b.off, 6⟩
  let low : Bytes := ⟨#[0, 0, 0, 0, 0, 3, 255], 0, 7⟩
  let max : Bytes := ⟨#[0, 0, 0, 0, 16, 0, 0], 0, 7⟩
  let high : Bytes := ⟨#[0, 0, 0, 0, 16, 0, 1], 0, 7⟩
  let authMin : Bytes := ⟨#[0, 0, 0, 0, 1, 0, 0], 0, 7⟩
  let authLow : Bytes := ⟨#[0, 0, 0, 0, 0, 255, 255], 0, 7⟩
  let auth := { p with family := 4, hdrMode := 2, isAuthStream := true }
  let run := ir_validateStreamHeaderBounds w none
  let intercepted := fun site choice b p =>
    (ir_validateStreamHeaderBounds w (some (site, choice)) b p).isNone
  run b p == some (2, 3, 7, 1024, 0) &&
  run empty { p with modeSupported := false, hdrMode := 0 } == some (0, 0, 0, 0, 4) &&
  [-half w, -1, 1048577, half w - 1].all (fun size =>
    run empty { p with encOrSaltSize := size } == some (0, 0, 0, 0, 4)) &&
  run empty { p with hdrMode := 3 } == some (0, 0, 0, 0, 3) &&
  run empty { p with family := 2 } == some (0, 0, 0, 0, 3) &&
  run short p == some (0, 0, 0, 0, 5) &&
  run empty { p with encOrSaltSize := 1048576 } == some (0, 0, 0, 0, 5) &&
  run low p == some (0, 0, 0, 0, 3) &&
  run high p == some (0, 0, 0, 0, 3) &&
  run max { p with family := 3, hdrMode := 3 } == some (2, 3, 7, 1048576, 0) &&
  run max { p with family := 3 } == some (2, 3, 7, 1048576, 0) &&
  run authMin auth == some (2, 3, 7, 65536, 0) &&
  run authMin { auth with hdrMode := 1 } == some (2, 3, 7, 65536, 0) &&
  run authLow auth == some (0, 0, 0, 0, 3) &&
  intercepted 0 true empty { p with modeSupported := false } &&
  intercepted 1 true empty { p with hdrMode := 0 } &&
  intercepted 2 true short p &&
  intercepted 4 true low p &&
  [0, 1, 2, 3, 4].all (fun site => intercepted site false b p)

example : [.bits32, .bits64].all headerWitnesses = true := by decide

end Spec.Refinement.WireTranslation
