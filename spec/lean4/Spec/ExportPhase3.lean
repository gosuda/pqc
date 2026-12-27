import Spec.X448
import Spec.Ed448
import Spec.AEAD
import Spec.McEliece
import Spec.SNTRUPNTT

namespace Spec.ExportPhase3

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hexChars : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => hexChars k (n / 16) ++ [hexDigit (n % 16)]

private def hexBV (digits n : Nat) : String :=
  "#x" ++ String.mk (hexChars digits n)

private def smtSntrupFqReduce64 (name : String) (q mult : Nat) : String :=
  "(define-fun " ++ name ++ " ((v (_ BitVec 64))) (_ BitVec 16)\n" ++
  "  (let ((qh1 (bvashr (bvadd (bvmul v " ++ hexBV 16 mult ++ ") #x0000008000000000) #x0000000000000028)))\n" ++
  "    (let ((v1 (bvsub v (bvmul qh1 " ++ hexBV 16 q ++ "))))\n" ++
  "      (let ((qh2 (bvashr (bvadd (bvmul v1 " ++ hexBV 16 mult ++ ") #x0000008000000000) #x0000000000000028)))\n" ++
  "        ((_ extract 15 0) (bvsub v1 (bvmul qh2 " ++ hexBV 16 q ++ ")))))))\n\n"

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def checkPhase3BoundarySamples : Bool :=
  let cswap0 := Spec.X448.x448CSwapStep (BitVec.ofNat 64 0x1122334455667788) (BitVec.ofNat 64 0x99aabbccddeeff00) (BitVec.ofNat 64 0) == BitVec.ofNat 64 0x1122334455667788
  let cswap1 := Spec.X448.x448CSwapStep (BitVec.ofNat 64 0x1122334455667788) (BitVec.ofNat 64 0x99aabbccddeeff00) (BitVec.ofNat 64 1) == BitVec.ofNat 64 0x99aabbccddeeff00
  let clampLo := Spec.X448.x448ClampLow (BitVec.ofNat 8 0xFF) == BitVec.ofNat 8 0xFC
  let clampHi := Spec.X448.x448ClampHigh (BitVec.ofNat 8 0x05) == BitVec.ofNat 8 0x85
  let cmov0 := Spec.Ed448.ed448FeCMovLimb (BitVec.ofNat 64 0xAAAA) (BitVec.ofNat 64 0xBBBB) (BitVec.ofNat 64 0) == BitVec.ofNat 64 0xAAAA
  let cmov1 := Spec.Ed448.ed448FeCMovLimb (BitVec.ofNat 64 0xAAAA) (BitVec.ofNat 64 0xBBBB) (BitVec.ofNat 64 1) == BitVec.ofNat 64 0xBBBB
  let winEq := Spec.Ed448.ed448WindowSelectMask (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) == BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF
  let winNe := Spec.Ed448.ed448WindowSelectMask (BitVec.ofNat 8 7) (BitVec.ofNat 8 8) == BitVec.ofNat 64 0
  let xtLo := Spec.AEAD.aegisXTime (BitVec.ofNat 8 0x57) == BitVec.ofNat 8 0xAE
  let xtHi := Spec.AEAD.aegisXTime (BitVec.ofNat 8 0x80) == BitVec.ofNat 8 0x1B
  let pvLo := Spec.AEAD.polyvalMulStepLo (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) == BitVec.ofNat 64 0
  let pvHi := Spec.AEAD.polyvalMulStepHi (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) == BitVec.ofNat 64 0xE100000000000000
  let gf12 := Spec.McEliece.mcelieceGFMul12 (BitVec.ofNat 16 0x0800) (BitVec.ofNat 16 0x0002) == BitVec.ofNat 16 0x0009
  let gf13 := Spec.McEliece.mcelieceGFMul13 (BitVec.ofNat 16 0x1000) (BitVec.ofNat 16 0x0002) == BitVec.ofNat 16 0x001B
  let benes := Spec.McEliece.mcelieceBenesSwapStep (BitVec.ofNat 64 0x1234) (BitVec.ofNat 64 0x5678) (BitVec.ofNat 64 1) == BitVec.ofNat 64 0x5678
  let bm1 := Spec.McEliece.mcelieceBMSelectMask (BitVec.ofNat 32 5) (BitVec.ofNat 32 4) (BitVec.ofNat 32 4) == BitVec.ofNat 32 0xFFFFFFFF
  let bm0 := Spec.McEliece.mcelieceBMSelectMask (BitVec.ofNat 32 5) (BitVec.ofNat 32 6) (BitVec.ofNat 32 4) == BitVec.ofNat 32 0
  let fq4591Hi := Spec.SNTRUPNTT.sntrupFqReduce64_4591 (BitVec.ofInt 64 38000000000) == BitVec.ofInt 16 (-824)
  let fq4591Lo := Spec.SNTRUPNTT.sntrupFqReduce64_4591 (BitVec.ofInt 64 (-38000000000)) == BitVec.ofInt 16 824
  let fq7177Hi := Spec.SNTRUPNTT.sntrupFqReduce64_7177 (BitVec.ofInt 64 55000000000) == BitVec.ofInt 16 687
  let fq7879Lo := Spec.SNTRUPNTT.sntrupFqReduce64_7879 (BitVec.ofInt 64 (-60000000000)) == BitVec.ofInt 16 3220
  let mm0 := Spec.SNTRUPNTT.sntrupNTTMontMul (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) == BitVec.ofNat 64 Spec.SNTRUPNTT.nttPNat
  let mm1 := Spec.SNTRUPNTT.sntrupNTTMontMul (BitVec.ofNat 64 (Spec.SNTRUPNTT.nttPNat + 1)) (BitVec.ofNat 64 2) == BitVec.ofNat 64 0x1fffffee00000288
  let red2p := Spec.SNTRUPNTT.sntrupNTTReduce2P (BitVec.ofNat 64 (Spec.SNTRUPNTT.nttTwoPNat + 5)) == BitVec.ofNat 64 5
  let sub2p := Spec.SNTRUPNTT.sntrupNTTSub2P (BitVec.ofNat 64 3) (BitVec.ofNat 64 5) == BitVec.ofNat 64 (Spec.SNTRUPNTT.nttTwoPNat - 2)
  let canon := Spec.SNTRUPNTT.sntrupNTTCanon (BitVec.ofNat 64 (Spec.SNTRUPNTT.nttPNat + 7)) == BitVec.ofNat 64 7
  let fromNeg := Spec.SNTRUPNTT.sntrupNTTFromI16 (BitVec.ofInt 16 (-1)) == BitVec.ofNat 64 (Spec.SNTRUPNTT.nttPNat - 1)
  let fromMin := Spec.SNTRUPNTT.sntrupNTTFromI16 (BitVec.ofInt 16 (-32768)) == BitVec.ofNat 64 (Spec.SNTRUPNTT.nttPNat - 32768)
  let toNeg1 := Spec.SNTRUPNTT.sntrupNTTToI64 (BitVec.ofNat 64 (Spec.SNTRUPNTT.nttPNat - 1)) == BitVec.ofInt 64 (-1)
  let toHalf := Spec.SNTRUPNTT.sntrupNTTToI64 (BitVec.ofNat 64 Spec.SNTRUPNTT.nttHalfPNat) == BitVec.ofInt 64 (-2305842970558988288)
  let r3p := Spec.SNTRUPNTT.sntrupR3LinCombPos (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) == BitVec.ofNat 64 1
  let r3n := Spec.SNTRUPNTT.sntrupR3LinCombNeg (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) == BitVec.ofNat 64 1
  cswap0 && cswap1 && clampLo && clampHi && cmov0 && cmov1 && winEq && winNe &&
    xtLo && xtHi && pvLo && pvHi && gf12 && gf13 && benes && bm1 && bm0 &&
    fq4591Hi && fq4591Lo && fq7177Hi && fq7879Lo && mm0 && mm1 &&
    red2p && sub2p && canon && fromNeg && fromMin && toNeg1 && toHalf && r3p && r3n

def phase3ScalarSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/{X448,Ed448,AEAD,McEliece,SNTRUPNTT}.lean (Layer 0 -> Layer 2 bridge)\n" ++
  "(define-fun spec_x448_cswap_limb ((a (_ BitVec 64)) (b (_ BitVec 64)) (swap (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((mask (bvsub #x0000000000000000 (bvand swap #x0000000000000001))))\n" ++
  "    (bvxor a (bvand (bvxor a b) mask))))\n\n" ++
  "(define-fun spec_x448_clamp_low ((b0 (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (bvand b0 #xfc))\n\n" ++
  "(define-fun spec_x448_clamp_high ((b55 (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (bvor b55 #x80))\n\n" ++
  "(define-fun spec_ed448_fe_cmov_limb ((dst (_ BitVec 64)) (src (_ BitVec 64)) (cond (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((mask (bvsub #x0000000000000000 (bvand cond #x0000000000000001))))\n" ++
  "    (bvor (bvand src mask) (bvand dst (bvnot mask)))))\n\n" ++
  "(define-fun spec_ed448_window_select_mask ((nibble (_ BitVec 8)) (idx (_ BitVec 8))) (_ BitVec 64)\n" ++
  "  (let ((diff (bvxor ((_ zero_extend 56) nibble) ((_ zero_extend 56) idx))))\n" ++
  "    (let ((nz (bvlshr (bvor diff (bvsub #x0000000000000000 diff)) #x000000000000003f)))\n" ++
  "      (let ((eq (bvxor #x0000000000000001 nz)))\n" ++
  "        (bvsub #x0000000000000000 eq)))))\n\n" ++
  "(define-fun spec_aegis_xtime ((b (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (let ((b16 ((_ zero_extend 8) b)))\n" ++
  "    (let ((mask (bvsub #x0000 (bvlshr b16 #x0007))))\n" ++
  "      ((_ extract 7 0) (bvxor (bvshl b16 #x0001) (bvand #x001b mask))))))\n\n" ++
  "(define-fun spec_polyval_mul_step_lo ((zlo (_ BitVec 64)) (zhi (_ BitVec 64)) (alo (_ BitVec 64)) (ahi (_ BitVec 64)) (bit (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((bitMask (bvsub #x0000000000000000 (bvand bit #x0000000000000001))))\n" ++
  "    (let ((tlo (bvxor zlo (bvand alo bitMask)))\n" ++
  "          (thi (bvxor zhi (bvand ahi bitMask))))\n" ++
  "      (bvor (bvlshr tlo #x0000000000000001) (bvshl thi #x000000000000003f)))))\n\n" ++
  "(define-fun spec_polyval_mul_step_hi ((zlo (_ BitVec 64)) (zhi (_ BitVec 64)) (alo (_ BitVec 64)) (ahi (_ BitVec 64)) (bit (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((bitMask (bvsub #x0000000000000000 (bvand bit #x0000000000000001))))\n" ++
  "    (let ((tlo (bvxor zlo (bvand alo bitMask)))\n" ++
  "          (thi (bvxor zhi (bvand ahi bitMask))))\n" ++
  "      (let ((redMask (bvsub #x0000000000000000 (bvand tlo #x0000000000000001))))\n" ++
  "        (bvxor (bvlshr thi #x0000000000000001) (bvand #xe100000000000000 redMask))))))\n\n" ++
  "(define-fun spec_mceliece_gf_mul12 ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((a32 ((_ zero_extend 16) a)) (b32 ((_ zero_extend 16) b)))\n" ++
  "    (let ((p1 (bvand a32 (bvsub #x00000000 (bvand b32 #x00000001)))))\n" ++
  "    (let ((p2 (bvxor p1 (bvand (bvshl a32 #x00000001) (bvsub #x00000000 (bvand (bvlshr b32 #x00000001) #x00000001))))))\n" ++
  "    (let ((p3 (bvxor p2 (bvand (bvshl a32 #x00000002) (bvsub #x00000000 (bvand (bvlshr b32 #x00000002) #x00000001))))))\n" ++
  "    (let ((p4 (bvxor p3 (bvand (bvshl a32 #x00000003) (bvsub #x00000000 (bvand (bvlshr b32 #x00000003) #x00000001))))))\n" ++
  "    (let ((p5 (bvxor p4 (bvand (bvshl a32 #x00000004) (bvsub #x00000000 (bvand (bvlshr b32 #x00000004) #x00000001))))))\n" ++
  "    (let ((p6 (bvxor p5 (bvand (bvshl a32 #x00000005) (bvsub #x00000000 (bvand (bvlshr b32 #x00000005) #x00000001))))))\n" ++
  "    (let ((p7 (bvxor p6 (bvand (bvshl a32 #x00000006) (bvsub #x00000000 (bvand (bvlshr b32 #x00000006) #x00000001))))))\n" ++
  "    (let ((p8 (bvxor p7 (bvand (bvshl a32 #x00000007) (bvsub #x00000000 (bvand (bvlshr b32 #x00000007) #x00000001))))))\n" ++
  "    (let ((p9 (bvxor p8 (bvand (bvshl a32 #x00000008) (bvsub #x00000000 (bvand (bvlshr b32 #x00000008) #x00000001))))))\n" ++
  "    (let ((p10 (bvxor p9 (bvand (bvshl a32 #x00000009) (bvsub #x00000000 (bvand (bvlshr b32 #x00000009) #x00000001))))))\n" ++
  "    (let ((p11 (bvxor p10 (bvand (bvshl a32 #x0000000a) (bvsub #x00000000 (bvand (bvlshr b32 #x0000000a) #x00000001))))))\n" ++
  "    (let ((p12 (bvxor p11 (bvand (bvshl a32 #x0000000b) (bvsub #x00000000 (bvand (bvlshr b32 #x0000000b) #x00000001))))))\n" ++
  "    (let ((r22 (bvxor p12 (bvand (bvshl #x00001009 #x0000000a) (bvsub #x00000000 (bvlshr p12 #x00000016))))))\n" ++
  "    (let ((r21 (bvxor r22 (bvand (bvshl #x00001009 #x00000009) (bvsub #x00000000 (bvlshr r22 #x00000015))))))\n" ++
  "    (let ((r20 (bvxor r21 (bvand (bvshl #x00001009 #x00000008) (bvsub #x00000000 (bvlshr r21 #x00000014))))))\n" ++
  "    (let ((r19 (bvxor r20 (bvand (bvshl #x00001009 #x00000007) (bvsub #x00000000 (bvlshr r20 #x00000013))))))\n" ++
  "    (let ((r18 (bvxor r19 (bvand (bvshl #x00001009 #x00000006) (bvsub #x00000000 (bvlshr r19 #x00000012))))))\n" ++
  "    (let ((r17 (bvxor r18 (bvand (bvshl #x00001009 #x00000005) (bvsub #x00000000 (bvlshr r18 #x00000011))))))\n" ++
  "    (let ((r16 (bvxor r17 (bvand (bvshl #x00001009 #x00000004) (bvsub #x00000000 (bvlshr r17 #x00000010))))))\n" ++
  "    (let ((r15 (bvxor r16 (bvand (bvshl #x00001009 #x00000003) (bvsub #x00000000 (bvlshr r16 #x0000000f))))))\n" ++
  "    (let ((r14 (bvxor r15 (bvand (bvshl #x00001009 #x00000002) (bvsub #x00000000 (bvlshr r15 #x0000000e))))))\n" ++
  "    (let ((r13 (bvxor r14 (bvand (bvshl #x00001009 #x00000001) (bvsub #x00000000 (bvlshr r14 #x0000000d))))))\n" ++
  "    (let ((r12 (bvxor r13 (bvand #x00001009 (bvsub #x00000000 (bvlshr r13 #x0000000c))))))\n" ++
  "      ((_ extract 15 0) r12))))))))))))))))))))))))))\n\n" ++
  "(define-fun spec_mceliece_gf_mul13 ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((a32 ((_ zero_extend 16) a)) (b32 ((_ zero_extend 16) b)))\n" ++
  "    (let ((p1 (bvand a32 (bvsub #x00000000 (bvand b32 #x00000001)))))\n" ++
  "    (let ((p2 (bvxor p1 (bvand (bvshl a32 #x00000001) (bvsub #x00000000 (bvand (bvlshr b32 #x00000001) #x00000001))))))\n" ++
  "    (let ((p3 (bvxor p2 (bvand (bvshl a32 #x00000002) (bvsub #x00000000 (bvand (bvlshr b32 #x00000002) #x00000001))))))\n" ++
  "    (let ((p4 (bvxor p3 (bvand (bvshl a32 #x00000003) (bvsub #x00000000 (bvand (bvlshr b32 #x00000003) #x00000001))))))\n" ++
  "    (let ((p5 (bvxor p4 (bvand (bvshl a32 #x00000004) (bvsub #x00000000 (bvand (bvlshr b32 #x00000004) #x00000001))))))\n" ++
  "    (let ((p6 (bvxor p5 (bvand (bvshl a32 #x00000005) (bvsub #x00000000 (bvand (bvlshr b32 #x00000005) #x00000001))))))\n" ++
  "    (let ((p7 (bvxor p6 (bvand (bvshl a32 #x00000006) (bvsub #x00000000 (bvand (bvlshr b32 #x00000006) #x00000001))))))\n" ++
  "    (let ((p8 (bvxor p7 (bvand (bvshl a32 #x00000007) (bvsub #x00000000 (bvand (bvlshr b32 #x00000007) #x00000001))))))\n" ++
  "    (let ((p9 (bvxor p8 (bvand (bvshl a32 #x00000008) (bvsub #x00000000 (bvand (bvlshr b32 #x00000008) #x00000001))))))\n" ++
  "    (let ((p10 (bvxor p9 (bvand (bvshl a32 #x00000009) (bvsub #x00000000 (bvand (bvlshr b32 #x00000009) #x00000001))))))\n" ++
  "    (let ((p11 (bvxor p10 (bvand (bvshl a32 #x0000000a) (bvsub #x00000000 (bvand (bvlshr b32 #x0000000a) #x00000001))))))\n" ++
  "    (let ((p12 (bvxor p11 (bvand (bvshl a32 #x0000000b) (bvsub #x00000000 (bvand (bvlshr b32 #x0000000b) #x00000001))))))\n" ++
  "    (let ((p13 (bvxor p12 (bvand (bvshl a32 #x0000000c) (bvsub #x00000000 (bvand (bvlshr b32 #x0000000c) #x00000001))))))\n" ++
  "    (let ((r24 (bvxor p13 (bvand (bvshl #x0000201b #x0000000b) (bvsub #x00000000 (bvlshr p13 #x00000018))))))\n" ++
  "    (let ((r23 (bvxor r24 (bvand (bvshl #x0000201b #x0000000a) (bvsub #x00000000 (bvlshr r24 #x00000017))))))\n" ++
  "    (let ((r22 (bvxor r23 (bvand (bvshl #x0000201b #x00000009) (bvsub #x00000000 (bvlshr r23 #x00000016))))))\n" ++
  "    (let ((r21 (bvxor r22 (bvand (bvshl #x0000201b #x00000008) (bvsub #x00000000 (bvlshr r22 #x00000015))))))\n" ++
  "    (let ((r20 (bvxor r21 (bvand (bvshl #x0000201b #x00000007) (bvsub #x00000000 (bvlshr r21 #x00000014))))))\n" ++
  "    (let ((r19 (bvxor r20 (bvand (bvshl #x0000201b #x00000006) (bvsub #x00000000 (bvlshr r20 #x00000013))))))\n" ++
  "    (let ((r18 (bvxor r19 (bvand (bvshl #x0000201b #x00000005) (bvsub #x00000000 (bvlshr r19 #x00000012))))))\n" ++
  "    (let ((r17 (bvxor r18 (bvand (bvshl #x0000201b #x00000004) (bvsub #x00000000 (bvlshr r18 #x00000011))))))\n" ++
  "    (let ((r16 (bvxor r17 (bvand (bvshl #x0000201b #x00000003) (bvsub #x00000000 (bvlshr r17 #x00000010))))))\n" ++
  "    (let ((r15 (bvxor r16 (bvand (bvshl #x0000201b #x00000002) (bvsub #x00000000 (bvlshr r16 #x0000000f))))))\n" ++
  "    (let ((r14 (bvxor r15 (bvand (bvshl #x0000201b #x00000001) (bvsub #x00000000 (bvlshr r15 #x0000000e))))))\n" ++
  "    (let ((r13 (bvxor r14 (bvand #x0000201b (bvsub #x00000000 (bvlshr r14 #x0000000d))))))\n" ++
  "      ((_ extract 15 0) r13))))))))))))))))))))))))))))\n\n" ++
  "(define-fun spec_mceliece_benes_swap_step ((a (_ BitVec 64)) (b (_ BitVec 64)) (cond (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((mask (bvsub #x0000000000000000 (bvand cond #x0000000000000001))))\n" ++
  "    (bvxor a (bvand (bvxor a b) mask))))\n\n" ++
  "(define-fun spec_mceliece_bm_select_mask ((discrepancy (_ BitVec 32)) (twoL (_ BitVec 32)) (n (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (let ((dNZ (bvlshr (bvor discrepancy (bvsub #x00000000 discrepancy)) #x0000001f))\n" ++
  "        (le (bvxor #x00000001 (bvlshr (bvsub n twoL) #x0000001f))))\n" ++
  "    (bvsub #x00000000 (bvand dNZ le))))\n\n" ++
  smtSntrupFqReduce64 "spec_sntrup_fq_reduce64_4591" Spec.SNTRUPNTT.fq4591Q Spec.SNTRUPNTT.fq4591Mult ++
  smtSntrupFqReduce64 "spec_sntrup_fq_reduce64_7177" Spec.SNTRUPNTT.fq7177Q Spec.SNTRUPNTT.fq7177Mult ++
  smtSntrupFqReduce64 "spec_sntrup_fq_reduce64_7879" Spec.SNTRUPNTT.fq7879Q Spec.SNTRUPNTT.fq7879Mult ++
  "(define-fun spec_sntrup_ntt_mont_mul ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((ab (bvmul ((_ zero_extend 64) a) ((_ zero_extend 64) b))))\n" ++
  "    (let ((hi ((_ extract 127 64) ab))\n" ++
  "          (lo ((_ extract 63 0) ab)))\n" ++
  "      (let ((m (bvmul lo " ++ hexBV 16 Spec.SNTRUPNTT.nttPInvNat ++ ")))\n" ++
  "        (let ((mp (bvmul ((_ zero_extend 64) m) " ++ hexBV 32 Spec.SNTRUPNTT.nttPNat ++ ")))\n" ++
  "          (let ((mHi ((_ extract 127 64) mp)))\n" ++
  "            (bvadd (bvsub hi mHi) " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ ")))))))\n\n" ++
  "(define-fun spec_sntrup_ntt_reduce2p ((s (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((d (bvsub s " ++ hexBV 16 Spec.SNTRUPNTT.nttTwoPNat ++ ")))\n" ++
  "    (let ((mask (bvsub #x0000000000000000 (bvlshr d #x000000000000003f))))\n" ++
  "      (bvadd d (bvand " ++ hexBV 16 Spec.SNTRUPNTT.nttTwoPNat ++ " mask)))))\n\n" ++
  "(define-fun spec_sntrup_ntt_sub2p ((u (_ BitVec 64)) (v (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((d (bvsub u v)))\n" ++
  "    (let ((mask (bvsub #x0000000000000000 (bvlshr d #x000000000000003f))))\n" ++
  "      (bvadd d (bvand " ++ hexBV 16 Spec.SNTRUPNTT.nttTwoPNat ++ " mask)))))\n\n" ++
  "(define-fun spec_sntrup_ntt_canon ((v (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((d (bvsub v " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ ")))\n" ++
  "    (let ((mask (bvsub #x0000000000000000 (bvlshr d #x000000000000003f))))\n" ++
  "      (bvadd d (bvand " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ " mask)))))\n\n" ++
  "(define-fun spec_sntrup_ntt_from_i16 ((v (_ BitVec 16))) (_ BitVec 64)\n" ++
  "  (let ((v32 ((_ sign_extend 16) v)))\n" ++
  "    (let ((sign (bvashr v32 #x0000001f)))\n" ++
  "      (let ((abs32 (bvsub (bvxor v32 sign) sign)))\n" ++
  "        (let ((abs ((_ zero_extend 32) abs32))\n" ++
  "              (sbit ((_ zero_extend 32) (bvand sign #x00000001))))\n" ++
  "          (let ((mask (bvsub #x0000000000000000 sbit)))\n" ++
  "            (bvor (bvand abs (bvnot mask))\n" ++
  "                  (bvand (bvsub " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ " abs) mask))))))))\n\n" ++
  "(define-fun spec_sntrup_ntt_to_i64 ((x (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((d (bvsub x " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ ")))\n" ++
  "    (let ((cm (bvsub #x0000000000000000 (bvlshr d #x000000000000003f))))\n" ++
  "      (let ((xc (bvadd d (bvand " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ " cm))))\n" ++
  "        (let ((neg (bvxor #x0000000000000001 (bvlshr (bvsub xc " ++ hexBV 16 Spec.SNTRUPNTT.nttHalfPNat ++ ") #x000000000000003f))))\n" ++
  "          (let ((mask (bvsub #x0000000000000000 neg)))\n" ++
  "            (bvsub xc (bvand " ++ hexBV 16 Spec.SNTRUPNTT.nttPNat ++ " mask))))))))\n\n" ++
  "(define-fun spec_sntrup_r3_lincomb_pos ((gp (_ BitVec 64)) (gm (_ BitVec 64)) (fp (_ BitVec 64)) (fm (_ BitVec 64)) (fp0 (_ BitVec 64)) (fm0 (_ BitVec 64)) (gp0 (_ BitVec 64)) (gm0 (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((ap (bvor (bvand gp fp0) (bvand gm fm0)))\n" ++
  "        (am (bvor (bvand gm fp0) (bvand gp fm0)))\n" ++
  "        (bp (bvor (bvand fp gm0) (bvand fm gp0)))\n" ++
  "        (bm (bvor (bvand fm gm0) (bvand fp gp0))))\n" ++
  "    (let ((s0 (bvxor ap bp))\n" ++
  "          (s1 (bvxor am bm)))\n" ++
  "      (bvor (bvand s0 (bvnot s1)) (bvand am bm)))))\n\n" ++
  "(define-fun spec_sntrup_r3_lincomb_neg ((gp (_ BitVec 64)) (gm (_ BitVec 64)) (fp (_ BitVec 64)) (fm (_ BitVec 64)) (fp0 (_ BitVec 64)) (fm0 (_ BitVec 64)) (gp0 (_ BitVec 64)) (gm0 (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((ap (bvor (bvand gp fp0) (bvand gm fm0)))\n" ++
  "        (am (bvor (bvand gm fp0) (bvand gp fm0)))\n" ++
  "        (bp (bvor (bvand fp gm0) (bvand fm gp0)))\n" ++
  "        (bm (bvor (bvand fm gm0) (bvand fp gp0))))\n" ++
  "    (let ((s0 (bvxor ap bp))\n" ++
  "          (s1 (bvxor am bm)))\n" ++
  "      (bvor (bvand s1 (bvnot s0)) (bvand ap bp)))))\n"

def checkPhase3ExportConsistency : Bool :=
  let smtDefs : List String := [
    "spec_x448_cswap_limb", "spec_x448_clamp_low", "spec_x448_clamp_high",
    "spec_ed448_fe_cmov_limb", "spec_ed448_window_select_mask",
    "spec_aegis_xtime", "spec_polyval_mul_step_lo", "spec_polyval_mul_step_hi",
    "spec_mceliece_gf_mul12", "spec_mceliece_gf_mul13",
    "spec_mceliece_benes_swap_step", "spec_mceliece_bm_select_mask",
    "spec_sntrup_fq_reduce64_4591", "spec_sntrup_fq_reduce64_7177", "spec_sntrup_fq_reduce64_7879",
    "spec_sntrup_ntt_mont_mul", "spec_sntrup_ntt_reduce2p", "spec_sntrup_ntt_sub2p",
    "spec_sntrup_ntt_canon", "spec_sntrup_ntt_from_i16", "spec_sntrup_ntt_to_i64",
    "spec_sntrup_r3_lincomb_pos", "spec_sntrup_r3_lincomb_neg"
  ]
  smtDefs.all (containsSubstr phase3ScalarSMTLib)

end Spec.ExportPhase3
