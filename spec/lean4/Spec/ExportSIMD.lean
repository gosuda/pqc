import Spec.MLKEM
import Spec.MLDSA
import Spec.X448
import Spec.SNTRUPNTT
import Spec.Keccak
import Spec.AEAD

namespace Spec.ExportSIMD

-- =============================================================================
-- 0. Pure Lean 4 formatting helpers (zero external dependencies)
-- =============================================================================

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hexChars : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => hexChars k (n / 16) ++ [hexDigit (n % 16)]

private def hexBV (digits n : Nat) : String :=
  "#x" ++ String.mk (hexChars digits n)

private def intStr (z : Int) : String :=
  match z with
  | Int.ofNat n => toString n
  | Int.negSucc n => "-" ++ toString (n + 1)

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonOptInt (o : Option Int) : String :=
  match o with
  | none => "null"
  | some z => intStr z

private def jsonOptBound (o : Option (Int × Int)) : String :=
  match o with
  | none => "null"
  | some (lo, hi) => "[" ++ intStr lo ++ ", " ++ intStr hi ++ "]"

private def jsonIntList (xs : List Int) : String :=
  "[" ++ joinWith ", " (xs.map intStr) ++ "]"

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ joinWith ", " (xs.map toString) ++ "]"

-- =============================================================================
-- 1. Programmatic SIMD / assembly contract export (spec/generated/simd_contracts.json)
-- =============================================================================

private structure ParamSpec where
  name : String
  slotOffset : Nat
  kind : String
  abiBytes : Nat
  access : String
  inBound : Option (Int × Int)
  outBound : Option (Int × Int)

private inductive ModulusJSON where
  | natVal (n : Nat)
  | decStr (z : Int)

private structure ProcContract where
  goSymbol : String
  procName : String
  elemType : String
  modulus : ModulusJSON
  montR : Option Int
  rootOfUnity : Option Int
  equationFamily : String
  frameAmd64 : Nat
  frameArm64 : Nat
  params : List ParamSpec
  zetas : List Int
  reduceModuli : Option (List Nat) := none

private def mlkemZetas : List Int :=
  (List.range 128).map (fun k => Spec.MLKEM.nttZeta k % Spec.MLKEM.qInt)

private def mlkemBaseMulZetas : List Int :=
  (List.range 64).map (fun k => Spec.MLKEM.nttZeta (64 + k) % Spec.MLKEM.qInt)

private def mldsaZetas : List Int :=
  (List.range 256).map (fun k => Spec.MLDSA.nttZeta k % Spec.MLDSA.qInt)

private def simdProcContracts : List ProcContract :=
  let mlkemQMax : Int := Spec.MLKEM.qInt - 1
  let mlkemHalf : Int := (Spec.MLKEM.qInt - 1) / 2
  let mldsaQMax : Int := Spec.MLDSA.qInt - 1
  let mldsaNttOut : Int := 9 * Spec.MLDSA.qInt
  let x448LimbMax : Int := Spec.X448.x448Base56 - 1
  let sntrupModuli : List Nat := [
    Spec.SNTRUPNTT.fq4591Q,
    Spec.SNTRUPNTT.fq7177Q,
    Spec.SNTRUPNTT.fq7879Q
  ]
  [
    {
      goSymbol := "mlkemNTTAsm"
      procName := "mlkem_ntt"
      elemType := "sint16"
      modulus := ModulusJSON.natVal Spec.MLKEM.qNat
      montR := some ((2 : Int) ^ 16)
      rootOfUnity := some (Int.ofNat Spec.MLKEM.rootZeta)
      equationFamily := "mlkem_ntt_256"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "f", slotOffset := 8, kind := "ptr", abiBytes := 512, access := "rw",
          inBound := some (-mlkemQMax, mlkemQMax), outBound := some (-mlkemHalf, mlkemHalf) }
      ]
      zetas := mlkemZetas
    },
    {
      goSymbol := "mlkemINTTAsm"
      procName := "mlkem_intt"
      elemType := "sint16"
      modulus := ModulusJSON.natVal Spec.MLKEM.qNat
      montR := some ((2 : Int) ^ 16)
      rootOfUnity := some (Int.ofNat Spec.MLKEM.rootZeta)
      equationFamily := "mlkem_intt_256"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "f", slotOffset := 8, kind := "ptr", abiBytes := 512, access := "rw",
          inBound := some (-16383, 16383), outBound := some (-mlkemQMax, mlkemQMax) }
      ]
      zetas := mlkemZetas
    },
    {
      goSymbol := "mlkemBaseMulAccumAsm"
      procName := "mlkem_basemul_accum"
      elemType := "sint16"
      modulus := ModulusJSON.natVal Spec.MLKEM.qNat
      montR := some ((2 : Int) ^ 16)
      rootOfUnity := some (Int.ofNat Spec.MLKEM.rootZeta)
      equationFamily := "mlkem_basemul_accum_256"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "acc", slotOffset := 8, kind := "ptr", abiBytes := 512, access := "rw",
          inBound := some (-16383, 16383), outBound := some (-mlkemHalf, mlkemHalf) },
        { name := "a", slotOffset := 16, kind := "ptr", abiBytes := 512, access := "ro",
          inBound := some (-4095, 4095), outBound := none },
        { name := "b", slotOffset := 24, kind := "ptr", abiBytes := 512, access := "ro",
          inBound := some (-mlkemQMax, mlkemQMax), outBound := none }
      ]
      zetas := mlkemBaseMulZetas
    },
    {
      goSymbol := "mldsaNTTAsm"
      procName := "mldsa_ntt"
      elemType := "sint32"
      modulus := ModulusJSON.natVal Spec.MLDSA.qNat
      montR := some ((2 : Int) ^ 32)
      rootOfUnity := some (Int.ofNat Spec.MLDSA.rootZeta)
      equationFamily := "mldsa_ntt_256"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "f", slotOffset := 8, kind := "ptr", abiBytes := 1024, access := "rw",
          inBound := some (-mldsaQMax, mldsaQMax), outBound := some (-mldsaNttOut, mldsaNttOut) }
      ]
      zetas := mldsaZetas
    },
    {
      goSymbol := "mldsaINTTAsm"
      procName := "mldsa_intt"
      elemType := "sint32"
      modulus := ModulusJSON.natVal Spec.MLDSA.qNat
      montR := some ((2 : Int) ^ 32)
      rootOfUnity := some (Int.ofNat Spec.MLDSA.rootZeta)
      equationFamily := "mldsa_intt_256"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "f", slotOffset := 8, kind := "ptr", abiBytes := 1024, access := "rw",
          inBound := some (-6283009, 6283009), outBound := some (-mldsaQMax, mldsaQMax) }
      ]
      zetas := mldsaZetas
    },
    {
      goSymbol := "mldsaPointwiseMontAccumAsm"
      procName := "mldsa_pointwise_mont_accum"
      elemType := "sint32"
      modulus := ModulusJSON.natVal Spec.MLDSA.qNat
      montR := some ((2 : Int) ^ 32)
      rootOfUnity := some (Int.ofNat Spec.MLDSA.rootZeta)
      equationFamily := "mldsa_pointwise_mont_accum_256"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "dst", slotOffset := 8, kind := "ptr", abiBytes := 1024, access := "rw",
          inBound := some (-2139095040, 2139095040), outBound := none },
        { name := "a", slotOffset := 16, kind := "ptr", abiBytes := 1024, access := "ro",
          inBound := some (-mldsaNttOut, mldsaNttOut), outBound := none },
        { name := "b", slotOffset := 24, kind := "ptr", abiBytes := 1024, access := "ro",
          inBound := some (-mldsaNttOut, mldsaNttOut), outBound := none }
      ]
      zetas := []
    },
    {
      goSymbol := "sntrupPolyMulAcc16Asm"
      procName := "sntrup_poly_mul_acc16"
      elemType := "sint32"
      modulus := ModulusJSON.natVal 0
      montR := none
      rootOfUnity := none
      equationFamily := "sntrup_poly_mul_acc16"
      frameAmd64 := 0
      frameArm64 := 0
      params := [
        { name := "dst", slotOffset := 8, kind := "ptr", abiBytes := 64, access := "rw",
          inBound := some (-1000000000, 1000000000), outBound := some (-1020000000, 1020000000) },
        { name := "a", slotOffset := 16, kind := "ptr", abiBytes := 32, access := "ro",
          inBound := some (-4095, 4095), outBound := none },
        { name := "b", slotOffset := 24, kind := "scalar", abiBytes := 2, access := "ro",
          inBound := some (-4095, 4095), outBound := none }
      ]
      zetas := []
      reduceModuli := some sntrupModuli
    },
    {
      goSymbol := "x448FeMulAsm"
      procName := "x448_fe_mul"
      elemType := "uint64"
      modulus := ModulusJSON.decStr Spec.X448.x448P
      montR := none
      rootOfUnity := none
      equationFamily := "x448_fe_mul_radix56"
      frameAmd64 := 248
      frameArm64 := 272
      params := [
        { name := "dst", slotOffset := 8, kind := "ptr", abiBytes := 64, access := "rw",
          inBound := none, outBound := some (0, x448LimbMax) },
        { name := "a", slotOffset := 16, kind := "ptr", abiBytes := 64, access := "ro",
          inBound := some (0, x448LimbMax), outBound := none },
        { name := "b", slotOffset := 24, kind := "ptr", abiBytes := 64, access := "ro",
          inBound := some (0, x448LimbMax), outBound := none }
      ]
      zetas := []
    },
    {
      goSymbol := "x448FeSqrAsm"
      procName := "x448_fe_sqr"
      elemType := "uint64"
      modulus := ModulusJSON.decStr Spec.X448.x448P
      montR := none
      rootOfUnity := none
      equationFamily := "x448_fe_sqr_radix56"
      frameAmd64 := 248
      frameArm64 := 272
      params := [
        { name := "dst", slotOffset := 8, kind := "ptr", abiBytes := 64, access := "rw",
          inBound := none, outBound := some (0, x448LimbMax) },
        { name := "a", slotOffset := 16, kind := "ptr", abiBytes := 64, access := "ro",
          inBound := some (0, x448LimbMax), outBound := none }
      ]
      zetas := []
    }
  ]

private def renderParam (p : ParamSpec) : String :=
  "        {\"name\": " ++ jsonStr p.name ++
  ", \"slot_offset\": " ++ toString p.slotOffset ++
  ", \"kind\": " ++ jsonStr p.kind ++
  ", \"abi_bytes\": " ++ toString p.abiBytes ++
  ", \"access\": " ++ jsonStr p.access ++
  ", \"in_bound\": " ++ jsonOptBound p.inBound ++
  ", \"out_bound\": " ++ jsonOptBound p.outBound ++ "}"

private def renderModulus (m : ModulusJSON) : String :=
  match m with
  | ModulusJSON.natVal n => toString n
  | ModulusJSON.decStr z => jsonStr (intStr z)

private def renderProc (c : ProcContract) : String :=
  let extraReduce := match c.reduceModuli with
    | none => ""
    | some ms => "      \"reduce_moduli\": " ++ jsonNatList ms ++ ",\n"
  "    " ++ jsonStr c.goSymbol ++ ": {\n" ++
  "      \"proc_name\": " ++ jsonStr c.procName ++ ",\n" ++
  "      \"elem_type\": " ++ jsonStr c.elemType ++ ",\n" ++
  "      \"modulus\": " ++ renderModulus c.modulus ++ ",\n" ++
  "      \"mont_r\": " ++ jsonOptInt c.montR ++ ",\n" ++
  "      \"root_of_unity\": " ++ jsonOptInt c.rootOfUnity ++ ",\n" ++
  "      \"equation_family\": " ++ jsonStr c.equationFamily ++ ",\n" ++
  "      \"stack_frame_bytes\": {\"amd64\": " ++ toString c.frameAmd64 ++
    ", \"arm64\": " ++ toString c.frameArm64 ++ "},\n" ++
  extraReduce ++
  "      \"params\": [\n" ++
  joinWith ",\n" (c.params.map renderParam) ++ "\n" ++
  "      ],\n" ++
  "      \"zetas\": " ++ jsonIntList c.zetas ++ "\n" ++
  "    }"

def simdContractsJSON : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"generated_from\": \"spec/lean4/Spec/ExportSIMD.lean\",\n" ++
  "  \"procs\": {\n" ++
  joinWith ",\n" (simdProcContracts.map renderProc) ++ "\n" ++
  "  }\n" ++
  "}\n"

-- =============================================================================
-- 2. QF_UFBV AEGIS-256 assembly SMT-LIB2 export (spec/generated/aegis_asm.smt2)
-- =============================================================================

def aegisAsmSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/ExportSIMD.lean (Layer 0 -> Layer 3 SMT-ASM bridge)\n" ++
  "; Source: spec/lean4/Spec/AEAD.lean (Spec.AEAD.aesRoundUF, Spec.AEAD.aegisUpdateUF)\n" ++
  "; abi aesRoundAsm out:8:ptr:16:rw st:16:ptr:16:ro rk:24:ptr:16:ro\n" ++
  "; abi aegisUpdateAsm s:8:ptr:96:rw m:16:ptr:16:ro\n" ++
  "(declare-fun AESCore ((_ BitVec 128)) (_ BitVec 128))\n\n" ++
  "(define-fun spec_aes_round ((st (_ BitVec 128)) (rk (_ BitVec 128))) (_ BitVec 128)\n" ++
  "  (bvxor (AESCore st) rk))\n\n" ++
  "(define-fun spec_aegis_update_ok\n" ++
  "  ((s0 (_ BitVec 128)) (s1 (_ BitVec 128)) (s2 (_ BitVec 128))\n" ++
  "   (s3 (_ BitVec 128)) (s4 (_ BitVec 128)) (s5 (_ BitVec 128))\n" ++
  "   (m0 (_ BitVec 128))\n" ++
  "   (o0 (_ BitVec 128)) (o1 (_ BitVec 128)) (o2 (_ BitVec 128))\n" ++
  "   (o3 (_ BitVec 128)) (o4 (_ BitVec 128)) (o5 (_ BitVec 128))) Bool\n" ++
  "  (and\n" ++
  "    (= o0 (spec_aes_round s5 (bvxor s0 m0)))\n" ++
  "    (= o1 (spec_aes_round s0 s1))\n" ++
  "    (= o2 (spec_aes_round s1 s2))\n" ++
  "    (= o3 (spec_aes_round s2 s3))\n" ++
  "    (= o4 (spec_aes_round s3 s4))\n" ++
  "    (= o5 (spec_aes_round s4 s5))))\n"

-- =============================================================================
-- 3. Programmatic FIPS 202 / RFC 9861 Keccak RC SMT-LIB2 export (spec/generated/keccak_rc.smt2)
-- =============================================================================

private def renderKeccakRCDef (i : Nat) : String :=
  "(define-fun spec_keccak_rc_" ++ toString i ++ " () (_ BitVec 64) " ++
    hexBV 16 (Spec.Keccak.keccakRC i).toNat ++ ")"

def keccakRCSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/ExportSIMD.lean (Layer 0 -> Layer 3 SMT-ASM bridge)\n" ++
  "; Source: spec/lean4/Spec/Keccak.lean (Spec.Keccak.keccakRC, FIPS 202 / RFC 9861)\n" ++
  "; abi keccakF1600RoundX4AVX2 state:8:ptr:800:rw tmp:16:ptr:800:rw rc:24:scalar:8:ro\n" ++
  "; abi keccakF1600x1SHA3_24 state:8:ptr:200:rw\n" ++
  "; abi keccakF1600x1SHA3_12 state:8:ptr:200:rw\n" ++
  "; abi keccakF1600x2SHA3_24 state:8:ptr:400:rw\n" ++
  joinWith "\n" ((List.range 24).map renderKeccakRCDef) ++ "\n"

-- =============================================================================
-- 4. Export self-consistency and boundary sample checks
-- =============================================================================

def checkSIMDExportConsistency : Bool :=
  let procKeys : List String := [
    "\"mlkemNTTAsm\"", "\"mlkemINTTAsm\"", "\"mlkemBaseMulAccumAsm\"",
    "\"mldsaNTTAsm\"", "\"mldsaINTTAsm\"", "\"mldsaPointwiseMontAccumAsm\"",
    "\"sntrupPolyMulAcc16Asm\"", "\"x448FeMulAsm\"", "\"x448FeSqrAsm\"",
    toString Spec.MLKEM.qNat, toString Spec.MLDSA.qNat,
    intStr Spec.X448.x448P,
    toString Spec.SNTRUPNTT.fq4591Q, toString Spec.SNTRUPNTT.fq7177Q, toString Spec.SNTRUPNTT.fq7879Q
  ]
  let aegisKeys : List String := [
    "; abi aesRoundAsm", "; abi aegisUpdateAsm",
    "(declare-fun AESCore", "spec_aes_round", "spec_aegis_update_ok"
  ]
  let keccakKeys : List String := [
    "; abi keccakF1600RoundX4AVX2", "; abi keccakF1600x1SHA3_24",
    "; abi keccakF1600x1SHA3_12", "; abi keccakF1600x2SHA3_24",
    "spec_keccak_rc_0", "spec_keccak_rc_12", "spec_keccak_rc_23",
    "#x0000000000000001", "#x000000008000808b", "#x8000000080008008"
  ]
  let rc0 := Spec.Keccak.keccakRC 0 == BitVec.ofNat 64 0x0000000000000001
  let rc12 := Spec.Keccak.keccakRC 12 == BitVec.ofNat 64 0x000000008000808B
  let rc23 := Spec.Keccak.keccakRC 23 == BitVec.ofNat 64 0x8000000080008008
  let sb0 := Spec.AEAD.aesSBoxByte (BitVec.ofNat 8 0x00) == BitVec.ofNat 8 0x63
  let sb53 := Spec.AEAD.aesSBoxByte (BitVec.ofNat 8 0x53) == BitVec.ofNat 8 0xed
  let sbff := Spec.AEAD.aesSBoxByte (BitVec.ofNat 8 0xff) == BitVec.ofNat 8 0x16
  let uf0 := Spec.AEAD.aesRoundUF (fun (x : BitVec 128) => x) (BitVec.ofNat 128 0x1234) (BitVec.ofNat 128 0x1234) == BitVec.ofNat 128 0
  procKeys.all (containsSubstr simdContractsJSON) &&
  aegisKeys.all (containsSubstr aegisAsmSMTLib) &&
  keccakKeys.all (containsSubstr keccakRCSMTLib) &&
  rc0 && rc12 && rc23 && sb0 && sb53 && sbff && uf0

end Spec.ExportSIMD
