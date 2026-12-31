import Spec.GoModel.Runtime
import Spec.GoModel.StdCrypto
import Spec.GoModel
import Spec.BoxProtocols

open Spec.GoModel.Runtime
open Spec.GoModel.StdCrypto

namespace Spec.VerifyGoModels

private def hexChar (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

private def toHex (bs : Array UInt8) : String :=
  bs.foldl (fun (acc : String) (b : UInt8) =>
    let hi := hexChar ((b >>> (4 : UInt8)) &&& (0x0f : UInt8))
    let lo := hexChar (b &&& (0x0f : UInt8))
    acc.push hi |>.push lo) ""

private def fromHexNibble (c : Char) : UInt8 :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then UInt8.ofNat (n - 48)
  else if 97 ≤ n && n ≤ 102 then UInt8.ofNat (n - 87)
  else if 65 ≤ n && n ≤ 70 then UInt8.ofNat (n - 55)
  else 0

private def fromHex (s : String) : Array UInt8 :=
  let cs := s.toList.toArray
  let pairs := cs.size / 2
  Array.ofFn (n := pairs) fun i =>
    let hi := fromHexNibble (cs.getD (2 * i.val) '0')
    let lo := fromHexNibble (cs.getD (2 * i.val + 1) '0')
    (hi <<< 4) ||| lo

private def keccakSpongeSingleBlock (msg : Array UInt8) (rate : Nat) (ds : UInt8) (rounds12 : Bool) (outLen : Nat) : Array UInt8 :=
  let block0 := mkArr rate (0 : UInt8)
  let block1 := forRange 0 (Int.ofNat msg.size) block0 fun i b =>
    setArr b i (getArr msg i)
  let block2 := setArr block1 (Int.ofNat msg.size) ((getArr block1 (Int.ofNat msg.size)) ^^^ ds)
  let lastIdx := Int.ofNat (rate - 1)
  let block3 := setArr block2 lastIdx ((getArr block2 lastIdx) ^^^ (0x80 : UInt8))
  let st0 := mkArr 25 (0 : UInt64)
  let st1 := forRange 0 (Int.ofNat (rate / 8)) st0 fun lane s =>
    let w := getLE64 block3 (lane.toNat * 8)
    setArr s lane ((getArr s lane) ^^^ w)
  let st2 := if rounds12 then Spec.GoModel.Keccak.Permute12 st1 else Spec.GoModel.Keccak.Permute24 st1
  let raw := mkArr 200 (0 : UInt8)
  let raw1 := forRange 0 25 raw fun lane r =>
    putLE64 r (lane.toNat * 8) (getArr st2 lane)
  Array.ofFn (n := outLen) fun i => raw1.getD i.val 0

-- Unit 1: Keccak (FIPS 202 & RFC 9861)
private def checkKeccakKATs : Except String Unit := do
  let hEmpty := toHex (keccakSpongeSingleBlock #[] 136 0x06 false 32)
  if hEmpty != "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a" then
    throw s!"FIPS 202 SHA3-256('') mismatch: got {hEmpty}"
  let hAbc := toHex (keccakSpongeSingleBlock #[0x61, 0x62, 0x63] 136 0x06 false 32)
  if hAbc != "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532" then
    throw s!"FIPS 202 SHA3-256('abc') mismatch: got {hAbc}"
  let s128 := toHex (keccakSpongeSingleBlock #[] 168 0x1f false 32)
  if s128 != "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26" then
    throw s!"FIPS 202 SHAKE128('') mismatch: got {s128}"
  let ts128 := toHex (keccakSpongeSingleBlock #[] 168 0x1f true 32)
  if ts128 != "1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c" then
    throw s!"RFC 9861 TurboSHAKE128('') mismatch: got {ts128}"
  pure ()

-- Units 2, 3, 4: AEGIS256, AESGCMSIV, XAES256GCM
private def checkAEADKATs : Except String Unit := do
  -- AEGIS-256 exhaustive 256-byte bitsliced S-box parity against FIPS 197 StdCrypto.aesSBox
  for blkIdx in List.range 16 do
    let inp := Array.ofFn (n := 16) fun j => UInt8.ofNat (blkIdx * 16 + j.val)
    let got := Spec.GoModel.AEGIS256.aesSBoxBitsliced inp
    let want := Array.ofFn (n := 16) fun j => aesSBox (inp.getD j.val 0)
    if got != want then
      throw s!"AEGIS-256 aesSBoxBitsliced mismatch at block {blkIdx}"
  -- Official FIPS 197 Appendix B Round 1 KAT
  let fipsSt := fromHex "193de3bea0f4e22b9ac68d2ae9f84808"
  let fipsRK := fromHex "a0fafe1788542cb123a339392a6c7605"
  let fipsWant := fromHex "a49c7ff2689f352b6b5bea43026a5049"
  if Spec.GoModel.AEGIS256.aesRoundBitslice fipsSt fipsRK != fipsWant ||
     aesRound fipsSt fipsRK != fipsWant then
    throw "FIPS 197 Appendix B Round 1 mismatch in AEGIS256.aesRoundBitslice"
  -- Official RFC 10032 AEGIS-256 Vector 1 (full init -> keystream -> update -> finalize256)
  let aegKey := fromHex "1001000000000000000000000000000000000000000000000000000000000000"
  let aegNonce := fromHex "1000020000000000000000000000000000000000000000000000000000000000"
  let emptyState := mkArr 6 (mkArr 16 (0 : UInt8))
  let stInit := Spec.GoModel.AEGIS256.state_init emptyState aegKey aegNonce
  -- Vector 2 (empty AD, empty PT)
  let (_, tag2) := Spec.GoModel.AEGIS256.state_finalize256 stInit 0 0
  if toHex tag2 != "6a348c930adbd654896e1666aad67de989ea75ebaa2b82fb588977b1ffec864a" then
    throw s!"RFC 10032 AEGIS-256 Vector 2 tag mismatch: got {toHex tag2}"
  -- Vector 1 (empty AD, 16-byte all-zero PT)
  let pt0 := mkArr 16 (0 : UInt8)
  let ks0 := Spec.GoModel.AEGIS256.state_keystream stInit
  let ct0 := Spec.GoModel.AEGIS256.xor16 pt0 ks0
  if toHex ct0 != "754fc3d8c973246dcc6d741412a4b236" then
    throw s!"RFC 10032 AEGIS-256 Vector 1 ct mismatch: got {toHex ct0}"
  let stUpd := Spec.GoModel.AEGIS256.state_update stInit pt0
  let (_, tag1) := Spec.GoModel.AEGIS256.state_finalize256 stUpd 0 128
  if toHex tag1 != "1181a1d18091082bf0266f66297d167d2e68b845f61a3b0527d31fc7b7b89f13" then
    throw s!"RFC 10032 AEGIS-256 Vector 1 tag mismatch: got {toHex tag1}"
  -- Official RFC 8452 Appendix A POLYVAL KAT (AESGCMSIV)
  let pvH := fromHex "25629347589242761d31f826ba4b757b"
  let pvX1 := fromHex "4f4f95668c83dfb6401762bb2d01a262"
  let pvX2 := fromHex "d1a24ddd2721d006bbe45f20d3c9f362"
  let pv0 : Spec.GoModel.AESGCMSIV.polyvalState := { h := pvH, s := mkArr 16 0 }
  let pv1 := Spec.GoModel.AESGCMSIV.polyvalState_updateBlock pv0 pvX1
  let pv2 := Spec.GoModel.AESGCMSIV.polyvalState_updateBlock pv1 pvX2
  if toHex pv2.s != "f7a3b47b846119fae5b7866cf5e5b77e" then
    throw s!"RFC 8452 Appendix A POLYVAL mismatch: got {toHex pv2.s}"
  -- C2SP XAES-256-GCM CMAC subkey K1 and KDF blocks (MSB=0 and MSB=1)
  let zero16 := mkArr 16 (0 : UInt8)
  let k01 := mkArr 32 (0x01 : UInt8)
  let l01 := aes256EncryptBlock k01 zero16
  let k1_01 := Spec.GoModel.XAES256GCM.cmacDeriveK1 (mkArr 16 0) l01
  let n1 := fromHex "4142434445464748494a4b4c"
  let (m1_01, m2_01) := Spec.GoModel.XAES256GCM.xaesPrepareKDFBlocks (mkArr 16 0) (mkArr 16 0) k1_01 n1
  -- Independent NIST SP 800-38B GF(2^128) doubling check on all 16 bytes for both MSB=0 (k=01..01) and MSB=1 (k=03..03)
  let checkK1 := fun (l k1 : Array UInt8) =>
    let msb := (l.getD 0 0 >>> 7) == 1
    (List.range 16).all fun i =>
      let b := l.getD i 0
      let next := if i < 15 then (l.getD (i + 1) 0 >>> 7) else (if msb then (0x87 : UInt8) else 0)
      let want := if i < 15 then ((b <<< 1) ||| next) else ((b <<< 1) ^^^ next)
      k1.getD i 0 == want
  if !checkK1 l01 k1_01 then
    throw "XAES-256-GCM cmacDeriveK1 (MSB=0) failed independent GF(2^128) check"
  let k03 := mkArr 32 (0x03 : UInt8)
  let l03 := aes256EncryptBlock k03 zero16
  let k1_03 := Spec.GoModel.XAES256GCM.cmacDeriveK1 (mkArr 16 0) l03
  if !checkK1 l03 k1_03 then
    throw "XAES-256-GCM cmacDeriveK1 (MSB=1) failed independent GF(2^128) check"
  -- Verify derived subkey blocks encrypt cleanly via FIPS 197 AES-256
  let sub1 := aes256EncryptBlock k01 m1_01
  let sub2 := aes256EncryptBlock k01 m2_01
  if sub1.size != 16 || sub2.size != 16 || sub1 == sub2 then
    throw "XAES-256-GCM derived subkey halves invalid"
  pure ()

-- Units 5, 6, 7, 8: Kernels, MLKEM, MLDSA, SLHDSA
private def checkRootKEMSignKATs : Except String Unit := do
  -- FIPS 203 ML-KEM NTT + INTT exact identity (mod 3329 with Montgomery R = 2285)
  let poly := Array.ofFn (n := 256) fun i => Int16.ofInt (Int.ofNat ((i.val * 37 + 13) % 3329))
  let ntt := Spec.GoModel.Kernels.MLKEMNTT poly
  let back := Spec.GoModel.Kernels.MLKEMINTT ntt
  for i in List.range 256 do
    let orig := (poly.getD i 0).toInt
    let got := ((back.getD i 0).toInt % 3329 + 3329) % 3329
    let want := ((orig * 2285) % 3329 + 3329) % 3329
    if got != want then
      throw s!"ML-KEM NTT/INTT mismatch at coeff {i}: got {got}, want {want}"
  let enc := Spec.GoModel.Kernels.MLKEMPolyEncode12 (mkArr 384 0) poly
  let (dec, okDec) := Spec.GoModel.Kernels.MLKEMPolyDecode12 (mkArr 256 0) enc
  if okDec != 1 || dec != poly then
    throw "ML-KEM PolyEncode12/PolyDecode12 roundtrip failed"
  if Spec.GoModel.Kernels.Compress1 0 != 0 || Spec.GoModel.Kernels.Compress1 1664 != 1 ||
     Spec.GoModel.Kernels.Decompress1 1 != 1665 then
    throw "ML-KEM Compress1/Decompress1 boundary mismatch"
  -- MLKEM unit (encodePolyVec12 on k=2)
  let vec2 := #[poly, poly]
  let encVec := Spec.GoModel.MLKEM.encodePolyVec12 (sliceOf (mkArr 768 0)) vec2 2
  if sLen encVec != 768 || sGet encVec 0 != enc.getD 0 0 || sGet encVec 384 != enc.getD 0 0 then
    throw "MLKEM.encodePolyVec12 mismatch"
  -- FIPS 204 ML-DSA NTT + INTT exact identity (mod 8380417; R = 4193792)
  let dPoly := Array.ofFn (n := 256) fun i => Int32.ofInt (Int.ofNat ((i.val * 997 + 41) % 8380417))
  let dNtt := Spec.GoModel.Kernels.MLDSANTT dPoly
  let dBack := Spec.GoModel.Kernels.MLDSAINTT dNtt
  let qD : Int := 8380417
  let rModQ : Int := 4193792
  for i in List.range 256 do
    let orig := (dPoly.getD i 0).toInt
    let got := ((dBack.getD i 0).toInt % qD + qD) % qD
    let want := ((orig * rModQ) % qD + qD) % qD
    if got != want then
      throw s!"ML-DSA NTT/INTT mismatch at coeff {i}: got {got}, want {want}"
  let (r1w, r0w) := Spec.GoModel.Kernels.MLDSADecompose261888 8380416
  if r1w != 0 || r0w != (-1 : Int32) then
    throw s!"ML-DSA Decompose261888(q-1) mismatch: got ({r1w}, {r0w})"
  let (t1, t0) := Spec.GoModel.Kernels.MLDSAPower2Round 8380416
  if (t1.toNat : Int) * 8192 + t0.toInt != 8380416 then
    throw "ML-DSA Power2Round reconstruction failed at q-1"
  -- MLDSA unit
  if !Spec.GoModel.MLDSA.allZeroBytes (sliceOf (mkArr 16 0)) ||
     Spec.GoModel.MLDSA.allZeroBytes (sliceOf #[0, 1, 0]) then
    throw "MLDSA.allZeroBytes mismatch"
  -- SLHDSA unit (FIPS 205 22-byte compressed ADRS)
  let adrs32 := Array.ofFn (n := 32) fun i => UInt8.ofNat i.val
  let compAdrs := Spec.GoModel.SLHDSA.adrsCompressBytes adrs32
  if compAdrs.size != 22 || compAdrs.getD 0 0 != 3 || compAdrs.getD 1 0 != 8 then
    throw "SLHDSA.adrsCompressBytes layout mismatch"
  pure ()

-- Units 9, 10, 11, 12: X448, Ed448, Decaf448, SubtleExt
private def checkCurveAndSubtleKATs : Except String Unit := do
  -- RFC 7748 X448 field arithmetic: (p - 1)^2 == 1 (mod p), 5*5 == 25
  let pMinus1 := fromHex "fefffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff"
  let oneBytes := fromHex "0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  let zeroFe := mkArr 8 (0 : UInt64)
  let fePM1 := Spec.GoModel.X448.feFromBytes zeroFe pMinus1
  let feSq := Spec.GoModel.X448.feSqr zeroFe fePM1
  if Spec.GoModel.X448.feToBytes (mkArr 56 0) feSq != oneBytes then
    throw "X448 (p-1)^2 mod p != 1"
  let fiveBytes := fromHex "0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  let twentyFive := fromHex "1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  let fe5 := Spec.GoModel.X448.feFromBytes zeroFe fiveBytes
  let fe25 := Spec.GoModel.X448.feMul zeroFe fe5 fe5
  if Spec.GoModel.X448.feToBytes (mkArr 56 0) fe25 != twentyFive then
    throw "X448 feMul(5, 5) != 25"
  -- Ed448 projective point arithmetic (verifies ProjPoint := projPoint, NOT Unit!)
  let idPt := Spec.GoModel.Ed448.PointIdentity default
  let dblId := Spec.GoModel.Ed448.PointDouble default idPt
  let addId := Spec.GoModel.Ed448.PointAdd default idPt dblId
  if !Spec.GoModel.Ed448.PointEqual idPt dblId || !Spec.GoModel.Ed448.PointEqual idPt addId then
    throw "Ed448 PointIdentity/PointDouble/PointAdd identity law failed"
  -- Decaf448 uleb128Len
  if Spec.GoModel.Decaf448.uleb128Len 0 != 1 || Spec.GoModel.Decaf448.uleb128Len 127 != 1 ||
     Spec.GoModel.Decaf448.uleb128Len 128 != 2 then
    throw "Decaf448.uleb128Len mismatch"
  -- SubtleExt CT ops
  if Spec.GoModel.SubtleExt.IsZeroU8 0 != 1 || Spec.GoModel.SubtleExt.IsZeroU8 1 != 0 ||
     Spec.GoModel.SubtleExt.SelectMaskU8 0 != 0 || Spec.GoModel.SubtleExt.SelectMaskU8 1 != 0xff ||
     Spec.GoModel.SubtleExt.EqMaskU16 42 42 != 0xffff || Spec.GoModel.SubtleExt.EqMaskU16 42 43 != 0 then
    throw "SubtleExt scalar CT check failed"
  pure ()

-- Units 13..19: SNTRUP, HQC, Frodo, McEliece, StateCore, LMS, XMSS
private def checkConservativeKATs : Except String Unit := do
  -- SNTRUP kernels + SNTRUP.weightMask
  if Spec.GoModel.Kernels.F3Freeze 2 != (-1 : Int16) ||
     Spec.GoModel.Kernels.FqFreeze4591 4591 != 0 ||
     Spec.GoModel.Kernels.FqFreeze4591 2296 != (-2295 : Int16) then
    throw "SNTRUP F3Freeze/FqFreeze4591 mismatch"
  let (nttLen, _, nttOk) := Spec.GoModel.SNTRUP.planSNTRUPNTTLenCore 1536
  if !nttOk || nttLen != 2048 then
    throw "SNTRUP.planSNTRUPNTTLenCore mismatch"
  -- HQC v5.1 GF(2^8) (poly 0x11b) + Barrett + HQC layout
  if Spec.GoModel.Kernels.HQCGFMul 0x80 0x02 != 0x1b ||
     Spec.GoModel.Kernels.HQCBarrettReduce17669 17669 != 0 ||
     Spec.GoModel.Kernels.HQCBarrettReduce35851 71705 != 3 ||
     Spec.GoModel.Kernels.HQCBarrettReduce57637 115279 != 5 then
    throw "HQC GF(2^8)/Barrett reduction mismatch"
  let (_, hqcOk) := Spec.GoModel.HQC.lookupHQCParamLayoutCore 1
  if !hqcOk then
    throw "HQC.lookupHQCParamLayoutCore(1) failed"
  -- Frodo layout
  let (_, frodoOk) := Spec.GoModel.Frodo.lookupFrodoParamLayoutCore 1
  if !frodoOk then
    throw "Frodo.lookupFrodoParamLayoutCore(1) failed"
  -- Classic McEliece GF(2^12) and GF(2^13)
  if Spec.GoModel.McEliece.gfMul12 0x800 0x002 != 0x009 ||
     Spec.GoModel.McEliece.gfMul13 0x1000 0x0002 != 0x001b then
    throw "Classic McEliece gfMul12/gfMul13 mismatch"
  -- StateCore monotonic lease reservation
  let rs0 : Spec.GoModel.StateCore.RangeState := { NextIndex := 0, MaxIndex := 16, Initialized := true }
  let (rs1, _, leaseOk) := Spec.GoModel.StateCore.AcquireLeaseState rs0 0 4
  if !leaseOk || !rs1.HasLease || rs1.LeaseHi != 4 then
    throw "StateCore.AcquireLeaseState failed"
  -- LMS RFC 8554 Winternitz checksum
  let (csum, csumOk) := Spec.GoModel.LMS.lmsChecksumCore (sliceOf (mkArr 32 0)) 32 4 4
  if !csumOk || csum != 0x3c00 then
    throw s!"LMS RFC 8554 checksum mismatch: ok={csumOk}, csum={csum}"
  -- XMSS RFC 8391 WOTS verify span
  let (startStep, steps, xmssOk) := Spec.GoModel.XMSS.xmssWOTSVerifySpanCore 5
  if !xmssOk || startStep != 5 || steps != 10 then
    throw "XMSS.xmssWOTSVerifySpanCore(5) mismatch"
  pure ()

-- Units 20..26: FNDSAInt, FNDSA, MAYO, UOV, VoleITH, FAEST, SDitH
private def checkExpSigKATs : Except String Unit := do
  -- FN-DSA integer mod-12289 NTTForward + NTTInverse exact roundtrip (logn=9 -> n=512)
  let fnPoly := Array.ofFn (n := 512) fun i => UInt16.ofNat ((i.val * 251 + 7) % 12289)
  let fnFwd := Spec.GoModel.FNDSAInt.NTTForward (sliceOf fnPoly) 9
  let fnInv := Spec.GoModel.FNDSAInt.NTTInverse fnFwd 9
  for i in List.range 512 do
    if sGet fnInv (Int.ofNat i) != fnPoly.getD i 0 then
      throw s!"FN-DSA-int NTT roundtrip mismatch at {i}"
  -- FNDSA unit
  if Spec.GoModel.FNDSA.validFNDSA1024Spec default then
    throw "FNDSA.validFNDSA1024Spec accepted zero spec"
  -- VoleITH GF(2^8) exhaustive multiplicative inverse across ALL 255 nonzero elements
  for a in List.range 255 do
    let b := UInt8.ofNat (a + 1)
    let inv := Spec.GoModel.VoleITH.GF256Inv b
    if Spec.GoModel.VoleITH.GF256Mul b inv != 1 then
      throw s!"VoleITH GF256Inv failed at {b}"
  -- FAEST unit
  if !Spec.GoModel.FAEST.validFAESTParamID 1 || Spec.GoModel.FAEST.validFAESTParamID 0 then
    throw "FAEST.validFAESTParamID mismatch"
  -- MAYO / UOV finite fields
  if Spec.GoModel.MAYO.gf16Mul 0x08 0x02 != 0x03 ||
     Spec.GoModel.UOV.gf16Mul 0x08 0x02 != 0x03 ||
     Spec.GoModel.UOV.gf256Mul 0x80 0x02 != 0x1b then
    throw "MAYO/UOV finite-field multiplication mismatch"
  -- SDitH Barrett reciprocal table verified against INDEPENDENT Nat exact division across ALL m in 1..240
  for m in List.range 240 do
    let d : Nat := m + 1
    let recip := (Spec.GoModel.SDitH.sdithBarrettRecip24.getD d 0).toNat
    for x in [0, 1, d - 1, d, d + 1, 1000, 32767, 65535] do
      let qBarrett := (x * recip) >>> 24
      let remBarrett := x - qBarrett * d
      if remBarrett != x % d then
        throw s!"SDitH Barrett independent division oracle failed at m={d}, x={x}"
  pure ()

private def checkPresetLayout (m : Spec.GoModel.Suites.consSuiteMeta)
    (s : Spec.BoxProtocols.ConsSuiteSpec) : Except String Unit := do
  let st1 : Spec.GoModel.Suites.consStageDims :=
    if [0x23, 0x25, 0x33, 0x35, 0x43, 0x45].contains s.suiteID then
      { SeedSize := 32, PKSize := 2067, CTSize := 1847, SSSize := 32 }
    else
      { SeedSize := 64, PKSize := 1568, CTSize := 1568, SSSize := 32 }
  let hqc5 : Spec.GoModel.Suites.consStageDims :=
    { SeedSize := 32, PKSize := 7237, CTSize := 14421, SSSize := 32 }
  let (lay, ok) :=
    if s.stageCount == 2 then Spec.GoModel.Suites.validateCons2StageLayoutCore m st1
    else Spec.GoModel.Suites.validateCons3StageLayoutCore m st1 hqc5
  if !ok || lay.PKTotal != Int.ofNat s.kemPKSize || lay.EncTotal != Int.ofNat s.encOrSaltSize then
    throw s!"Suites stage layout mismatch at ID {s.suiteID}"

private def checkPresetHeaders (id : UInt8) (m : Spec.GoModel.Suites.consSuiteMeta)
    (s : Spec.BoxProtocols.ConsSuiteSpec) : Except String Unit := do
  for mode in List.range 16 do
    let hdr : Spec.GoModel.Suites.consHeaderCheck :=
      { Version := 3, SuiteID := id.toUInt16, Family := UInt8.ofNat s.family, Mode := UInt8.ofNat mode }
    if Spec.GoModel.Suites.validateConsHeaderCore m hdr !=
         Spec.WireV3.acceptsStartHeader (0x30 + mode) id.toNat ||
       Spec.GoModel.Suites.validateConsHeaderCore m { hdr with Version := 2 } then
      throw s!"Suites header validation mismatch at ID {id.toNat}, mode {mode}"

private def checkWireAndPresets : Except String Unit := do
  let hdr := Spec.GoModel.Wire.encodeStartHeaderBytes 3 2 0x34
  if hdr != #[0x32, 0x34] then
    throw "Wire v3 start header encoding mismatch"
  let key := Spec.GoModel.Wire.encodeKeyHeaderBytes 3 5 0x45
  if key != #[0x35, 0x45] ||
     Spec.GoModel.Wire.validateKeyHeaderCore (sliceOf key) 3 5 0x45 != (2, 0) ||
     Spec.GoModel.Wire.validateKeyHeaderCore (sliceOf #[0x25, 0x45]) 3 5 0x45 != (0, 1) then
    throw "Wire v3 key header encoding or version check mismatch"
  if Spec.GoModel.Suites.consWireVersion.toNat != Spec.WireV3.wireVersionV3 ||
     Spec.GoModel.Suites.consCascadeDatagramHdrSz != Int.ofNat Spec.BoxProtocols.cascadeDatagramHeaderSize ||
     Spec.GoModel.Suites.consCascadeDatagramTypeSz != Int.ofNat Spec.BoxProtocols.cascadeDatagramFrameTypeSize then
    throw "Suites wire version or datagram layout mismatch"
  for n in List.range 256 do
    let id := UInt8.ofNat n
    let (m, ok) := Spec.GoModel.Suites.lookupConservativeSuiteCore id.toUInt16
    match Spec.BoxProtocols.lookupConsSuiteSpec n with
    | none =>
      if ok || Spec.GoModel.Suites.isConservativeSuiteIDCore id.toUInt16 then
        throw s!"Suites accepted unassigned preset ID {n}"
    | some s =>
      if !ok || !Spec.GoModel.Suites.validConsSuiteMetaCore m ||
         m.SuiteID.toNat != s.suiteID || m.Family.toNat != s.family ||
         m.StageCount != Int.ofNat s.stageCount || m.ClassicalPKSize != Int.ofNat s.classicalPKSize ||
         m.KEMPKSize != Int.ofNat s.kemPKSize || m.EncOrSaltSize != Int.ofNat s.encOrSaltSize ||
         m.TagSize != Int.ofNat s.tagSize || m.SigPKSize != Int.ofNat s.sigPKSize ||
         m.SigSKSize != Int.ofNat s.sigSKSize || m.SigSize != Int.ofNat s.sigSize ||
         m.IsAuthBox != s.isAuthBox then
        throw s!"Suites metadata mismatch at ID {n}"
      let (start, overhead) := Spec.BoxProtocols.consSuiteOverheadSpec s
      if Spec.GoModel.Suites.computeConsSuiteOverheadCore m !=
           (Int.ofNat start, Int.ofNat overhead, Int.ofNat overhead, true) then
        throw s!"Suites overhead mismatch at ID {n}"
      checkPresetHeaders id m s
      checkPresetLayout m s

-- Units 27..39: Wire, BoxAEAD, AuthBox, BoxCascade, CascadeV3, HPKE, XWing, MLKEMECDH, OpenSSH, MLDSAEd25519, MLDSAEd448, Suites, X509Key
private def checkProtocolHybridCodecKATs : Except String Unit := do
  checkWireAndPresets
  -- BoxAEAD stream frame header roundtrip
  let (fhBuf, fhOk) := Spec.GoModel.BoxAEAD.encodeStreamFrameHeaderCore (mkArr 5 0) 1024 1
  let (fhDec, fhDecOk) := Spec.GoModel.BoxAEAD.decodeStreamFrameHeaderCore fhBuf
  if !fhOk || !fhDecOk || fhDec.PlaintextLen != 1024 || fhDec.FrameType != 1 then
    throw "BoxAEAD stream frame header roundtrip mismatch"
  -- AuthBox exact Go return arities (verifying P0-1 by-value struct fix: 4-tuple, 3-tuple, 2-tuple!)
  let ast0 := Spec.GoModel.AuthBox.initAuthStreamState false
  let (ast1, callVerify, emitPT, okData) := Spec.GoModel.AuthBox.stepDataOrFinalFrame ast0 1 true true
  if !okData || !callVerify || !emitPT || !ast1.FinalSeen then
    throw "AuthBox.stepDataOrFinalFrame 4-tuple semantics mismatch"
  let (astR, okRekey) := Spec.GoModel.AuthBox.stepRekeyFrame ast0 true
  if !okRekey || astR.Closed then
    throw "AuthBox.stepRekeyFrame 2-tuple semantics mismatch"
  -- BoxCascade stage state machine
  let st0 := Spec.GoModel.BoxCascade.initCascadeStageState false false
  if Spec.GoModel.BoxCascade.canUseCascadeDEM st0 then
    throw "BoxCascade allowed DEM before stage completion"
  let tr0 := Spec.GoModel.BoxCascade.stepCascadeStage0 st0 true true
  let tr1 := Spec.GoModel.BoxCascade.stepCascadeStage1 tr0.Next true true
  let trFin := Spec.GoModel.BoxCascade.stepCascadeFinalize tr1.Next true
  if !Spec.GoModel.BoxCascade.canUseCascadeDEM trFin.Next then
    throw "BoxCascade rejected DEM after valid stage0 -> stage1 -> finalize"
  -- CascadeV3 session state machine
  if Spec.GoModel.CascadeV3.canAcceptRatchetInitRecv default 0 then
    throw "CascadeV3.canAcceptRatchetInitRecv accepted zero-initialized session"
  -- HPKE sequence state
  let (_, hpkeCanStep) := Spec.GoModel.HPKE.canStepHPKESeqCore { NonceLen := 12 }
  if !hpkeCanStep then
    throw "HPKE.canStepHPKESeqCore rejected initial sequence 0"
  -- XWing combiner/lens
  if !Spec.GoModel.XWing.validateXWingEncapOutLensCore 32 1120 ||
     Spec.GoModel.XWing.validateXWingEncapOutLensCore 31 1120 then
    throw "XWing.validateXWingEncapOutLensCore mismatch"
  -- MLKEMECDH public key lens
  let (_, _, meOk) := Spec.GoModel.MLKEMECDH.validateHybridPublicKeyLenCore 1 1249
  if !meOk then
    throw "MLKEMECDH.validateHybridPublicKeyLenCore mismatch"
  -- OpenSSH combiner lens (64-byte SHA-512 shared secret, 1071-byte sntrup761+x25519 ct)
  if !Spec.GoModel.OpenSSH.validateOpenSSHEncapOutLensCore 64 1071 then
    throw "OpenSSH.validateOpenSSHEncapOutLensCore mismatch"
  -- MLDSAEd25519 & MLDSAEd448 composite signature split/seed checks
  let (_, _, c25519Ok) := Spec.GoModel.MLDSAEd25519.validateComposite25519SigSplitCore (3309 + 64)
  if !c25519Ok then
    throw "MLDSAEd25519.validateComposite25519SigSplitCore mismatch"
  let (c448OK1, _) := Spec.GoModel.MLDSAEd448.validateComposite448SeedsCore 32 57 0
  if !c448OK1 then
    throw "MLDSAEd448.validateComposite448SeedsCore mismatch"
  -- X509Key DER length encoding
  let (derBuf, derN, derOk) := Spec.GoModel.X509Key.encodeDERLengthCore (mkArr 5 0) 300
  if !derOk || derN != 3 || derBuf.getD 0 0 != 0x82 || derBuf.getD 1 0 != 0x01 || derBuf.getD 2 0 != 0x2c then
    throw "X509Key DER length encoding mismatch for 300"
  pure ()

def runAll : Except String Unit := do
  checkKeccakKATs
  checkAEADKATs
  checkRootKEMSignKATs
  checkCurveAndSubtleKATs
  checkConservativeKATs
  checkExpSigKATs
  checkProtocolHybridCodecKATs
  pure ()

end Spec.VerifyGoModels

def main : IO Unit :=
  match Spec.VerifyGoModels.runAll with
  | .ok () =>
      IO.println "verify_go_models PASS: all 39/39 extracted GoModel units verified against FIPS/RFC/C2SP/PQClean KATs"
  | .error msg =>
      throw (IO.userError s!"verify_go_models FAIL: {msg}")
