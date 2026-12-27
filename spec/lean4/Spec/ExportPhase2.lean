import Spec.Phase2
import Spec.SNTRUPNTT

namespace Spec.ExportPhase2

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hexChars : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => hexChars k (n / 16) ++ [hexDigit (n % 16)]

def hexBV (digits n : Nat) : String :=
  "#x" ++ String.mk (hexChars digits n)

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def checkPhase2BoundarySamples : Bool :=
  let f3 := Spec.Phase2.f3Freeze (BitVec.ofInt 16 (-32768)) == BitVec.ofInt 16 1
  let fq1 := Spec.Phase2.fqFreeze4591 (BitVec.ofInt 32 4591) == BitVec.ofInt 16 0
  let fq1Edge := Spec.Phase2.fqFreeze4591 (BitVec.ofInt 32 22957296) == BitVec.ofInt 16 (-2295)
  let fq2 := Spec.Phase2.fqFreeze7177 (BitVec.ofInt 32 (-7178)) == BitVec.ofInt 16 (-1)
  let fq3 := Spec.Phase2.fqFreeze7879 (BitVec.ofInt 32 7880) == BitVec.ofInt 16 1
  let ds := Spec.Phase2.divStepInner (BitVec.ofInt 32 1) (BitVec.ofInt 16 1) == BitVec.ofNat 32 (1 <<< 31)
  let gf := Spec.Phase2.hqcGFMul (BitVec.ofNat 8 0x53) (BitVec.ofNat 8 0xca) == Spec.Phase2.hqcGFMulRef (BitVec.ofNat 8 0x53) (BitVec.ofNat 8 0xca)
  let gfPoly := Spec.Phase2.hqcGFMul (BitVec.ofNat 8 0x80) (BitVec.ofNat 8 0x02) == BitVec.ofNat 8 0x1b
  let hb1 := Spec.Phase2.hqcBarrettReduce17669 (BitVec.ofNat 32 17669) == BitVec.ofNat 16 0
  let hb2 := Spec.Phase2.hqcBarrettReduce35851 (BitVec.ofNat 32 35850) == BitVec.ofNat 16 35850
  let hb3 := Spec.Phase2.hqcBarrettReduce57637 (BitVec.ofNat 32 57638) == BitVec.ofNat 16 1
  let hb3Edge := Spec.Phase2.hqcBarrettReduce57637 (BitVec.ofNat 32 16714729) == BitVec.ofNat 16 57636
  let rm := Spec.Phase2.hqcRMHadamardStep (BitVec.ofInt 16 10) (BitVec.ofInt 16 3) == BitVec.ofNat 32 ((13 <<< 16) ||| 7)
  let dup := Spec.Phase2.hqcCTDupCheckStep (BitVec.ofNat 32 42) (BitVec.ofNat 32 42) (BitVec.ofNat 32 0) == BitVec.ofNat 32 1
  let mac := Spec.Phase2.frodoMAC4x8Lane (BitVec.ofNat 16 1) (BitVec.ofNat 16 2) (BitVec.ofNat 16 3) (BitVec.ofNat 16 4) (BitVec.ofNat 16 5) (BitVec.ofNat 16 6) (BitVec.ofNat 16 7) (BitVec.ofNat 16 8) (BitVec.ofNat 16 9) == BitVec.ofNat 16 141
  let xc := Spec.Phase2.x448CarryStep (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) == BitVec.ofNat 64 256
  let xcHi := Spec.Phase2.x448CarryStep (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) == BitVec.ofNat 64 256
  f3 && fq1 && fq1Edge && fq2 && fq3 && ds && gf && gfPoly && hb1 && hb2 && hb3 && hb3Edge && rm && dup && mac && xc && xcHi

private def smtFqFreeze (name : String) (q mult : Nat) : String :=
  "(define-fun " ++ name ++ " ((a (_ BitVec 32))) (_ BitVec 16)\n" ++
  "  (let ((a64 ((_ sign_extend 32) a)))\n" ++
  "    (let ((qhat (bvashr (bvadd (bvmul a64 " ++ hexBV 16 mult ++ ") #x0000008000000000) #x0000000000000028)))\n" ++
  "      ((_ extract 15 0) (bvsub a64 (bvmul qhat " ++ hexBV 16 q ++ "))))))\n\n"

private def smtHQCBarrett (name : String) (n mult : Nat) : String :=
  "(define-fun " ++ name ++ " ((x (_ BitVec 32))) (_ BitVec 16)\n" ++
  "  (let ((x64 ((_ zero_extend 32) x)))\n" ++
  "    (let ((qh (bvlshr (bvmul x64 " ++ hexBV 16 mult ++ ") #x0000000000000028)))\n" ++
  "      (let ((r32 ((_ extract 31 0) (bvsub x64 (bvmul qh " ++ hexBV 16 n ++ ")))))\n" ++
  "        (let ((diff (bvsub r32 " ++ hexBV 8 n ++ ")))\n" ++
  "          ((_ extract 15 0) (bvadd diff (bvand " ++ hexBV 8 n ++ " (bvsub #x00000000 (bvlshr diff #x0000001f))))))))))\n\n"

def phase2ScalarSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/Phase2.lean (Layer 0 -> Layer 2 bridge)\n" ++
  "(define-fun spec_f3_freeze ((a (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((a32 ((_ sign_extend 16) a)))\n" ++
  "    (let ((qhat (bvashr (bvadd (bvmul a32 #x0000aaab) #x00010000) #x00000011)))\n" ++
  "      ((_ extract 15 0) (bvsub a32 (bvmul qhat #x00000003))))))\n\n" ++
  smtFqFreeze "spec_fq_freeze_4591" Spec.Phase2.fq4591Q Spec.Phase2.fq4591Mult ++
  smtFqFreeze "spec_fq_freeze_7177" Spec.Phase2.fq7177Q Spec.Phase2.fq7177Mult ++
  smtFqFreeze "spec_fq_freeze_7879" Spec.Phase2.fq7879Q Spec.Phase2.fq7879Mult ++
  "(define-fun spec_divstep_inner ((delta (_ BitVec 32)) (g0 (_ BitVec 16))) (_ BitVec 32)\n" ++
  "  (let ((dPos (bvlshr (bvsub #x00000000 delta) #x0000001f))\n" ++
  "        (g32 ((_ sign_extend 16) g0)))\n" ++
  "    (let ((gNZ (bvlshr (bvor g32 (bvsub #x00000000 g32)) #x0000001f)))\n" ++
  "      (let ((swap (bvand dPos gNZ)))\n" ++
  "        (let ((sign (bvsub #x00000001 (bvmul #x00000002 swap))))\n" ++
  "          (let ((dNew (bvadd #x00000001 (bvmul delta sign))))\n" ++
  "            (bvor (bvshl swap #x0000001f) ((_ zero_extend 16) ((_ extract 15 0) dNew)))))))))\n\n" ++
  "(define-fun spec_hqc_gf_mul ((a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)\n" ++
  "  (let ((a16 ((_ zero_extend 8) a)) (b16 ((_ zero_extend 8) b)))\n" ++
  "    (let ((p1 (bvand a16 (bvsub #x0000 (bvand b16 #x0001)))))\n" ++
  "    (let ((p2 (bvxor p1 (bvand (bvshl a16 #x0001) (bvsub #x0000 (bvand (bvlshr b16 #x0001) #x0001))))))\n" ++
  "    (let ((p3 (bvxor p2 (bvand (bvshl a16 #x0002) (bvsub #x0000 (bvand (bvlshr b16 #x0002) #x0001))))))\n" ++
  "    (let ((p4 (bvxor p3 (bvand (bvshl a16 #x0003) (bvsub #x0000 (bvand (bvlshr b16 #x0003) #x0001))))))\n" ++
  "    (let ((p5 (bvxor p4 (bvand (bvshl a16 #x0004) (bvsub #x0000 (bvand (bvlshr b16 #x0004) #x0001))))))\n" ++
  "    (let ((p6 (bvxor p5 (bvand (bvshl a16 #x0005) (bvsub #x0000 (bvand (bvlshr b16 #x0005) #x0001))))))\n" ++
  "    (let ((p7 (bvxor p6 (bvand (bvshl a16 #x0006) (bvsub #x0000 (bvand (bvlshr b16 #x0006) #x0001))))))\n" ++
  "    (let ((p8 (bvxor p7 (bvand (bvshl a16 #x0007) (bvsub #x0000 (bvand (bvlshr b16 #x0007) #x0001))))))\n" ++
  "    (let ((r14 (bvxor p8 (bvand (bvshl #x011b #x0006) (bvsub #x0000 (bvlshr p8 #x000e))))))\n" ++
  "    (let ((r13 (bvxor r14 (bvand (bvshl #x011b #x0005) (bvsub #x0000 (bvlshr r14 #x000d))))))\n" ++
  "    (let ((r12 (bvxor r13 (bvand (bvshl #x011b #x0004) (bvsub #x0000 (bvlshr r13 #x000c))))))\n" ++
  "    (let ((r11 (bvxor r12 (bvand (bvshl #x011b #x0003) (bvsub #x0000 (bvlshr r12 #x000b))))))\n" ++
  "    (let ((r10 (bvxor r11 (bvand (bvshl #x011b #x0002) (bvsub #x0000 (bvlshr r11 #x000a))))))\n" ++
  "    (let ((r9 (bvxor r10 (bvand (bvshl #x011b #x0001) (bvsub #x0000 (bvlshr r10 #x0009))))))\n" ++
  "    (let ((r8 (bvxor r9 (bvand #x011b (bvsub #x0000 (bvlshr r9 #x0008))))))\n" ++
  "      ((_ extract 7 0) r8))))))))))))))))))\n\n" ++
  smtHQCBarrett "spec_hqc_barrett_17669" Spec.Phase2.hqc17669N Spec.Phase2.hqc17669Mult ++
  smtHQCBarrett "spec_hqc_barrett_35851" Spec.Phase2.hqc35851N Spec.Phase2.hqc35851Mult ++
  smtHQCBarrett "spec_hqc_barrett_57637" Spec.Phase2.hqc57637N Spec.Phase2.hqc57637Mult ++
  "(define-fun spec_hqc_rm_hadamard_step ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 32)\n" ++
  "  (bvor (bvshl ((_ zero_extend 16) (bvadd a b)) #x00000010)\n" ++
  "        ((_ zero_extend 16) (bvsub a b))))\n\n" ++
  "(define-fun spec_hqc_ct_dup_check_step ((cand (_ BitVec 32)) (existing (_ BitVec 32)) (found (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (let ((diff (bvxor cand existing)))\n" ++
  "    (let ((nz (bvlshr (bvor diff (bvsub #x00000000 diff)) #x0000001f)))\n" ++
  "      (bvor found (bvxor #x00000001 nz)))))\n\n" ++
  "(define-fun spec_frodo_mac_4x8_lane ((acc (_ BitVec 16)) (a0 (_ BitVec 16)) (b0 (_ BitVec 16)) (a1 (_ BitVec 16)) (b1 (_ BitVec 16)) (a2 (_ BitVec 16)) (b2 (_ BitVec 16)) (a3 (_ BitVec 16)) (b3 (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (bvadd (bvadd (bvadd (bvadd acc (bvmul a0 b0)) (bvmul a1 b1)) (bvmul a2 b2)) (bvmul a3 b3)))\n\n" ++
  "(define-fun spec_x448_carry_step ((lo (_ BitVec 64)) (hi (_ BitVec 64)) (carryIn (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (let ((sumLo (bvadd lo carryIn)))\n" ++
  "    (let ((c64 (bvlshr (bvor (bvand lo carryIn) (bvand (bvor lo carryIn) (bvnot sumLo))) #x000000000000003f)))\n" ++
  "      (let ((sumHi (bvadd hi c64)))\n" ++
  "        (bvor (bvlshr sumLo #x0000000000000038) (bvshl sumHi #x0000000000000008))))))\n\n" ++
  "(define-fun spec_gf2_xor_lane ((d (_ BitVec 64)) (s (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (bvxor d s))\n"

private def clFqFreeze (name : String) (q mult half : Nat) : String :=
  "proc " ++ name ++ " (sint32 a) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-33554432)@sint32 <=s a,\n" ++
  "    a <=s 33554432@sint32\n" ++
  "  ]\n" ++
  "}\n" ++
  "  vpc a64@sint64 a;\n" ++
  "  mul prod@sint64 a64 " ++ toString mult ++ "@sint64;\n" ++
  "  add s@sint64 prod 549755813888@sint64;\n" ++
  "  sars qhat@sint64 discard@uint40 s 40;\n" ++
  "  mul tq@sint64 qhat " ++ toString q ++ "@sint64;\n" ++
  "  sub diff@sint64 a64 tq;\n" ++
  "  vpc r@sint16 diff;\n" ++
  "{\n" ++
  "  eqmod (r) (a) (" ++ toString q ++ ")\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-" ++ toString half ++ ")@sint16 <=s r,\n" ++
  "    r <=s " ++ toString half ++ "@sint16\n" ++
  "  ]\n" ++
  "}\n\n"

private def clHQCBarrett (name : String) (n mult : Nat) : String :=
  "proc " ++ name ++ " (uint32 x) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  x <u 16777216@uint32\n" ++
  "}\n" ++
  "  vpc x64@uint64 x;\n" ++
  "  mul prod@uint64 x64 " ++ toString mult ++ "@uint64;\n" ++
  "  spl qh@uint24 discard@uint40 prod 40;\n" ++
  "  vpc qh64@uint64 qh;\n" ++
  "  mul qn@uint64 qh64 " ++ toString n ++ "@uint64;\n" ++
  "  sub r64@uint64 x64 qn;\n" ++
  "  vpc r32@uint32 r64;\n" ++
  "  subb b@bit diff@uint32 r32 " ++ toString n ++ "@uint32;\n" ++
  "  cmov red@uint32 b r32 diff;\n" ++
  "  assert true && or [and [b = 0@bit, " ++ toString n ++ "@uint32 <=u r32, red = r32 - " ++ toString n ++ "@uint32], and [b = 1@bit, r32 <u " ++ toString n ++ "@uint32, red = r32]];\n" ++
  "  assume eqmod (red) (r32) (" ++ toString n ++ ") && true;\n" ++
  "  vpc r@uint16 red;\n" ++
  "{\n" ++
  "  eqmod (r) (x) (" ++ toString n ++ ")\n" ++
  "  &&\n" ++
  "  r <u " ++ toString n ++ "@uint16\n" ++
  "}\n\n"

private def clSntrupFqReduce64 (name : String) (q mult half bound v1Bound : Nat) : String :=
  "proc " ++ name ++ " (sint64 v) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-" ++ toString bound ++ ")@sint64 <=s v,\n" ++
  "    v <=s " ++ toString bound ++ "@sint64\n" ++
  "  ]\n" ++
  "}\n" ++
  "  mul prod1@sint64 v " ++ toString mult ++ "@sint64;\n" ++
  "  add s1@sint64 prod1 549755813888@sint64;\n" ++
  "  sars qh1@sint64 discard1@uint40 s1 40;\n" ++
  "  mul tq1@sint64 qh1 " ++ toString q ++ "@sint64;\n" ++
  "  sub v1@sint64 v tq1;\n" ++
  "  rcut and [(-" ++ toString v1Bound ++ ")@sint64 <=s v1, v1 <=s " ++ toString v1Bound ++ "@sint64];\n" ++
  "  mul prod2@sint64 v1 " ++ toString mult ++ "@sint64;\n" ++
  "  add s2@sint64 prod2 549755813888@sint64;\n" ++
  "  sars qh2@sint64 discard2@uint40 s2 40;\n" ++
  "  mul tq2@sint64 qh2 " ++ toString q ++ "@sint64;\n" ++
  "  sub v2@sint64 v1 tq2;\n" ++
  "  vpc r@sint16 v2;\n" ++
  "{\n" ++
  "  eqmod (r) (v) (" ++ toString q ++ ")\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-" ++ toString half ++ ")@sint16 <=s r,\n" ++
  "    r <=s " ++ toString half ++ "@sint16\n" ++
  "  ]\n" ++
  "}\n\n"

private def clSntrupNTTMontMul (name : String) (aBound bBound : Nat) : String :=
  let pStr := toString Spec.SNTRUPNTT.nttPNat
  let twoPStr := toString Spec.SNTRUPNTT.nttTwoPNat
  let pInvStr := toString Spec.SNTRUPNTT.nttPInvNat
  "proc " ++ name ++ " (uint64 a, uint64 b) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    a <u " ++ toString aBound ++ "@uint64,\n" ++
  "    b <u " ++ toString bBound ++ "@uint64\n" ++
  "  ]\n" ++
  "}\n" ++
  "  mull hi@uint64 lo@uint64 a b;\n" ++
  "  rcut hi <u " ++ pStr ++ "@uint64;\n" ++
  "  mull mh@uint64 m@uint64 lo " ++ pInvStr ++ "@uint64;\n" ++
  "  mull mHi@uint64 mLo@uint64 m " ++ pStr ++ "@uint64;\n" ++
  "  assert true && mLo = lo;\n" ++
  "  assume mLo = lo && true;\n" ++
  "  rcut and [hi <u " ++ pStr ++ "@uint64, mHi <u " ++ pStr ++ "@uint64];\n" ++
  "  subb br@bit diff@uint64 hi mHi;\n" ++
  "  adds cy@bit res@uint64 diff " ++ pStr ++ "@uint64;\n" ++
  "  assert true && br = cy;\n" ++
  "  assume br = cy && true;\n" ++
  "{\n" ++
  "  eqmod (res * 18446744073709551616) (a * b) (" ++ pStr ++ ")\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    1@uint64 <=u res,\n" ++
  "    res <u " ++ twoPStr ++ "@uint64\n" ++
  "  ]\n" ++
  "}\n\n"

private def clSntrupR3LinComb (name : String) (isPos : Bool) (trailingBlank : Bool) : String :=
  let outBody :=
    if isPos then
      "  or res@uint64 t0 t1;\n" ++
      "  not ns0@uint64 s0;\n" ++
      "  and n0@uint64 s1 ns0;\n" ++
      "  and n1@uint64 ap bp;\n" ++
      "  or other@uint64 n0 n1;\n" ++
      "  and disj@uint64 res other;\n" ++
      "  spl posHi@uint63 posB@uint1 res 1;\n" ++
      "  spl negHi@uint63 negB@uint1 other 1;\n"
    else
      "  or other@uint64 t0 t1;\n" ++
      "  not ns0@uint64 s0;\n" ++
      "  and n0@uint64 s1 ns0;\n" ++
      "  and n1@uint64 ap bp;\n" ++
      "  or res@uint64 n0 n1;\n" ++
      "  and disj@uint64 other res;\n" ++
      "  spl posHi@uint63 posB@uint1 other 1;\n" ++
      "  spl negHi@uint63 negB@uint1 res 1;\n"
  "proc " ++ name ++ " (uint64 gp, uint64 gmRaw, uint64 fp, uint64 fmRaw, uint64 fp0, uint64 fm0Raw, uint64 gp0, uint64 gm0Raw) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  not ngp@uint64 gp;\n" ++
  "  and gm@uint64 gmRaw ngp;\n" ++
  "  not nfp@uint64 fp;\n" ++
  "  and fm@uint64 fmRaw nfp;\n" ++
  "  not nfp0@uint64 fp0;\n" ++
  "  and fm0@uint64 fm0Raw nfp0;\n" ++
  "  not ngp0@uint64 gp0;\n" ++
  "  and gm0@uint64 gm0Raw ngp0;\n" ++
  "  and ap0@uint64 gp fp0;\n" ++
  "  and ap1@uint64 gm fm0;\n" ++
  "  or ap@uint64 ap0 ap1;\n" ++
  "  and am0@uint64 gm fp0;\n" ++
  "  and am1@uint64 gp fm0;\n" ++
  "  or am@uint64 am0 am1;\n" ++
  "  and bp0@uint64 fp gm0;\n" ++
  "  and bp1@uint64 fm gp0;\n" ++
  "  or bp@uint64 bp0 bp1;\n" ++
  "  and bm0@uint64 fm gm0;\n" ++
  "  and bm1@uint64 fp gp0;\n" ++
  "  or bm@uint64 bm0 bm1;\n" ++
  "  xor s0@uint64 ap bp;\n" ++
  "  xor s1@uint64 am bm;\n" ++
  "  not ns1@uint64 s1;\n" ++
  "  and t0@uint64 s0 ns1;\n" ++
  "  and t1@uint64 am bm;\n" ++
  outBody ++
  "  and aDisj@uint64 ap am;\n" ++
  "  and bDisj@uint64 bp bm;\n" ++
  "  spl gpHi@uint63 gpB@uint1 gp 1;\n" ++
  "  spl gmHi@uint63 gmB@uint1 gm 1;\n" ++
  "  spl fpHi@uint63 fpB@uint1 fp 1;\n" ++
  "  spl fmHi@uint63 fmB@uint1 fm 1;\n" ++
  "  spl fp0Hi@uint63 fp0B@uint1 fp0 1;\n" ++
  "  spl fm0Hi@uint63 fm0B@uint1 fm0 1;\n" ++
  "  spl gp0Hi@uint63 gp0B@uint1 gp0 1;\n" ++
  "  spl gm0Hi@uint63 gm0B@uint1 gm0 1;\n" ++
  "  vpc gpI@sint8 gpB;\n" ++
  "  vpc gmI@sint8 gmB;\n" ++
  "  vpc fpI@sint8 fpB;\n" ++
  "  vpc fmI@sint8 fmB;\n" ++
  "  vpc fp0I@sint8 fp0B;\n" ++
  "  vpc fm0I@sint8 fm0B;\n" ++
  "  vpc gp0I@sint8 gp0B;\n" ++
  "  vpc gm0I@sint8 gm0B;\n" ++
  "  vpc posI@sint8 posB;\n" ++
  "  vpc negI@sint8 negB;\n" ++
  "  sub gVal@sint8 gpI gmI;\n" ++
  "  sub fVal@sint8 fpI fmI;\n" ++
  "  sub f0Val@sint8 fp0I fm0I;\n" ++
  "  sub g0Val@sint8 gp0I gm0I;\n" ++
  "  mul pGF0@sint8 gVal f0Val;\n" ++
  "  mul pFG0@sint8 fVal g0Val;\n" ++
  "  sub wantGF3@sint8 pGF0 pFG0;\n" ++
  "  sub gotGF3@sint8 posI negI;\n" ++
  "  add wantPlus3@sint8 wantGF3 3@sint8;\n" ++
  "  sub wantMinus3@sint8 wantGF3 3@sint8;\n" ++
  "  assert true && or [gotGF3 = wantGF3, gotGF3 = wantPlus3, gotGF3 = wantMinus3];\n" ++
  "  assume eqmod (gotGF3) (wantGF3) (3) && true;\n" ++
  "{\n" ++
  "  eqmod (gotGF3) (wantGF3) (3)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    aDisj = 0@uint64,\n" ++
  "    bDisj = 0@uint64,\n" ++
  "    disj = 0@uint64,\n" ++
  "    (-1)@sint8 <=s gotGF3,\n" ++
  "    gotGF3 <=s 1@sint8\n" ++
  "  ]\n" ++
  "}\n" ++ (if trailingBlank then "\n" else "")

def phase2ScalarCryptoLine : String :=
  "(* Auto-generated from spec/lean4/Spec/{Phase2,SNTRUPNTT}.lean (Layer 0 -> Layer 3 bridge) *)\n\n" ++
  "proc f3_freeze (sint16 a) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  vpc a32@sint32 a;\n" ++
  "  mul prod@sint32 a32 43691@sint32;\n" ++
  "  add s@sint32 prod 65536@sint32;\n" ++
  "  sars qhat@sint32 discard@uint17 s 17;\n" ++
  "  mul q3@sint32 qhat 3@sint32;\n" ++
  "  sub diff@sint32 a32 q3;\n" ++
  "  vpc r@sint16 diff;\n" ++
  "{\n" ++
  "  eqmod (r) (a) (3)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-1)@sint16 <=s r,\n" ++
  "    r <=s 1@sint16\n" ++
  "  ]\n" ++
  "}\n\n" ++
  clFqFreeze "fq_freeze_4591" Spec.Phase2.fq4591Q Spec.Phase2.fq4591Mult 2295 ++
  clFqFreeze "fq_freeze_7177" Spec.Phase2.fq7177Q Spec.Phase2.fq7177Mult 3588 ++
  clFqFreeze "fq_freeze_7879" Spec.Phase2.fq7879Q Spec.Phase2.fq7879Mult 3939 ++
  "proc divstep_inner (sint32 delta, sint16 g0) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-4096)@sint32 <=s delta,\n" ++
  "    delta <=s 4096@sint32,\n" ++
  "    (-4096)@sint16 <=s g0,\n" ++
  "    g0 <=s 4096@sint16\n" ++
  "  ]\n" ++
  "}\n" ++
  "  sub negD@sint32 0@sint32 delta;\n" ++
  "  cast negDu@uint32 negD;\n" ++
  "  spl dPos1@uint1 dLo0@uint31 negDu 31;\n" ++
  "  vpc dPos@uint32 dPos1;\n" ++
  "  vpc g32@sint32 g0;\n" ++
  "  sub negG@sint32 0@sint32 g32;\n" ++
  "  cast g32u@uint32 g32;\n" ++
  "  cast negGu@uint32 negG;\n" ++
  "  or gOr@uint32 g32u negGu;\n" ++
  "  spl gNZ1@uint1 gLo0@uint31 gOr 31;\n" ++
  "  vpc gNZ@uint32 gNZ1;\n" ++
  "  and swap@uint32 dPos gNZ;\n" ++
  "  vpc swapI@sint32 swap;\n" ++
  "  mul twoSwap@sint32 2@sint32 swapI;\n" ++
  "  sub sign@sint32 1@sint32 twoSwap;\n" ++
  "  mul dsign@sint32 delta sign;\n" ++
  "  add dNew@sint32 1@sint32 dsign;\n" ++
  "  cast dNewU@uint32 dNew;\n" ++
  "  spl dHi@uint16 d16@uint16 dNewU 16;\n" ++
  "  vpc dLo@uint32 d16;\n" ++
  "  shl sHi@uint32 swap 31;\n" ++
  "  or res@uint32 sHi dLo;\n" ++
  "{\n" ++
  "  dNew = 1 + delta * (1 - 2 * swapI)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    swap <=u 1@uint32,\n" ++
  "    (-4095)@sint32 <=s dNew,\n" ++
  "    dNew <=s 4097@sint32\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc hqc_gf_mul (uint8 a, uint8 b) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  vpc a16@uint16 a;\n" ++
  "  vpc b16@uint16 b;\n" ++
  "  and bt0@uint16 b16 1@uint16;\n" ++
  "  subb bm0@bit mk0@uint16 0@uint16 bt0;\n" ++
  "  and p1@uint16 a16 mk0;\n" ++
  "  shrs bsh1@uint16 bsh1_lo@uint1 b16 1;\n" ++
  "  and bt1@uint16 bsh1 1@uint16;\n" ++
  "  subb bm1@bit mk1@uint16 0@uint16 bt1;\n" ++
  "  shl ash1@uint16 a16 1;\n" ++
  "  and tm1@uint16 ash1 mk1;\n" ++
  "  xor p2@uint16 p1 tm1;\n" ++
  "  shrs bsh2@uint16 bsh2_lo@uint2 b16 2;\n" ++
  "  and bt2@uint16 bsh2 1@uint16;\n" ++
  "  subb bm2@bit mk2@uint16 0@uint16 bt2;\n" ++
  "  shl ash2@uint16 a16 2;\n" ++
  "  and tm2@uint16 ash2 mk2;\n" ++
  "  xor p3@uint16 p2 tm2;\n" ++
  "  shrs bsh3@uint16 bsh3_lo@uint3 b16 3;\n" ++
  "  and bt3@uint16 bsh3 1@uint16;\n" ++
  "  subb bm3@bit mk3@uint16 0@uint16 bt3;\n" ++
  "  shl ash3@uint16 a16 3;\n" ++
  "  and tm3@uint16 ash3 mk3;\n" ++
  "  xor p4@uint16 p3 tm3;\n" ++
  "  shrs bsh4@uint16 bsh4_lo@uint4 b16 4;\n" ++
  "  and bt4@uint16 bsh4 1@uint16;\n" ++
  "  subb bm4@bit mk4@uint16 0@uint16 bt4;\n" ++
  "  shl ash4@uint16 a16 4;\n" ++
  "  and tm4@uint16 ash4 mk4;\n" ++
  "  xor p5@uint16 p4 tm4;\n" ++
  "  shrs bsh5@uint16 bsh5_lo@uint5 b16 5;\n" ++
  "  and bt5@uint16 bsh5 1@uint16;\n" ++
  "  subb bm5@bit mk5@uint16 0@uint16 bt5;\n" ++
  "  shl ash5@uint16 a16 5;\n" ++
  "  and tm5@uint16 ash5 mk5;\n" ++
  "  xor p6@uint16 p5 tm5;\n" ++
  "  shrs bsh6@uint16 bsh6_lo@uint6 b16 6;\n" ++
  "  and bt6@uint16 bsh6 1@uint16;\n" ++
  "  subb bm6@bit mk6@uint16 0@uint16 bt6;\n" ++
  "  shl ash6@uint16 a16 6;\n" ++
  "  and tm6@uint16 ash6 mk6;\n" ++
  "  xor p7@uint16 p6 tm6;\n" ++
  "  shrs bsh7@uint16 bsh7_lo@uint7 b16 7;\n" ++
  "  and bt7@uint16 bsh7 1@uint16;\n" ++
  "  subb bm7@bit mk7@uint16 0@uint16 bt7;\n" ++
  "  shl ash7@uint16 a16 7;\n" ++
  "  and tm7@uint16 ash7 mk7;\n" ++
  "  xor p8@uint16 p7 tm7;\n" ++
  "  shrs hb14@uint16 hb14_lo@uint14 p8 14;\n" ++
  "  subb br14@bit rm14@uint16 0@uint16 hb14;\n" ++
  "  and pm14@uint16 18112@uint16 rm14;\n" ++
  "  xor r14@uint16 p8 pm14;\n" ++
  "  shrs hb13@uint16 hb13_lo@uint13 r14 13;\n" ++
  "  subb br13@bit rm13@uint16 0@uint16 hb13;\n" ++
  "  and pm13@uint16 9056@uint16 rm13;\n" ++
  "  xor r13@uint16 r14 pm13;\n" ++
  "  shrs hb12@uint16 hb12_lo@uint12 r13 12;\n" ++
  "  subb br12@bit rm12@uint16 0@uint16 hb12;\n" ++
  "  and pm12@uint16 4528@uint16 rm12;\n" ++
  "  xor r12@uint16 r13 pm12;\n" ++
  "  shrs hb11@uint16 hb11_lo@uint11 r12 11;\n" ++
  "  subb br11@bit rm11@uint16 0@uint16 hb11;\n" ++
  "  and pm11@uint16 2264@uint16 rm11;\n" ++
  "  xor r11@uint16 r12 pm11;\n" ++
  "  shrs hb10@uint16 hb10_lo@uint10 r11 10;\n" ++
  "  subb br10@bit rm10@uint16 0@uint16 hb10;\n" ++
  "  and pm10@uint16 1132@uint16 rm10;\n" ++
  "  xor r10@uint16 r11 pm10;\n" ++
  "  shrs hb9@uint16 hb9_lo@uint9 r10 9;\n" ++
  "  subb br9@bit rm9@uint16 0@uint16 hb9;\n" ++
  "  and pm9@uint16 566@uint16 rm9;\n" ++
  "  xor r9@uint16 r10 pm9;\n" ++
  "  shrs hb8@uint16 hb8_lo@uint8 r9 8;\n" ++
  "  subb br8@bit rm8@uint16 0@uint16 hb8;\n" ++
  "  and pm8@uint16 283@uint16 rm8;\n" ++
  "  xor r8@uint16 r9 pm8;\n" ++
  "  spl rHi@uint8 res@uint8 r8 8;\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    rHi = 0@uint8,\n" ++
  "    r8 <u 256@uint16\n" ++
  "  ]\n" ++
  "}\n\n" ++
  clHQCBarrett "hqc_barrett_17669" Spec.Phase2.hqc17669N Spec.Phase2.hqc17669Mult ++
  clHQCBarrett "hqc_barrett_35851" Spec.Phase2.hqc35851N Spec.Phase2.hqc35851Mult ++
  clHQCBarrett "hqc_barrett_57637" Spec.Phase2.hqc57637N Spec.Phase2.hqc57637Mult ++
  "proc hqc_rm_hadamard_step (sint16 a, sint16 b) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-16383)@sint16 <=s a,\n" ++
  "    a <=s 16383@sint16,\n" ++
  "    (-16383)@sint16 <=s b,\n" ++
  "    b <=s 16383@sint16\n" ++
  "  ]\n" ++
  "}\n" ++
  "  add s@sint16 a b;\n" ++
  "  sub d@sint16 a b;\n" ++
  "{\n" ++
  "  and [s = a + b, d = a - b]\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-32766)@sint16 <=s s,\n" ++
  "    s <=s 32766@sint16,\n" ++
  "    (-32766)@sint16 <=s d,\n" ++
  "    d <=s 32766@sint16\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc hqc_ct_dup_check_step (uint32 cand, uint32 existing, uint32 found) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    cand <u 65536@uint32,\n" ++
  "    existing <u 65536@uint32,\n" ++
  "    found <=u 1@uint32\n" ++
  "  ]\n" ++
  "}\n" ++
  "  xor diff@uint32 cand existing;\n" ++
  "  subb b0@bit negDiff@uint32 0@uint32 diff;\n" ++
  "  or orVal@uint32 diff negDiff;\n" ++
  "  spl nz1@uint1 nzLo@uint31 orVal 31;\n" ++
  "  vpc nz@uint32 nz1;\n" ++
  "  xor isEq@uint32 1@uint32 nz;\n" ++
  "  or res@uint32 found isEq;\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    res <=u 1@uint32,\n" ++
  "    or [\n" ++
  "      and [found = 1@uint32, res = 1@uint32],\n" ++
  "      and [cand = existing, res = 1@uint32],\n" ++
  "      and [found = 0@uint32, 1@uint32 <=u diff, res = 0@uint32]\n" ++
  "    ]\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc frodo_mac_4x8_lane (uint16 acc, uint16 a0, uint16 b0, uint16 a1, uint16 b1, uint16 a2, uint16 b2, uint16 a3, uint16 b3) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  mull h0@uint16 p0@uint16 a0 b0;\n" ++
  "  adds c0@bit s0@uint16 acc p0;\n" ++
  "  mull h1@uint16 p1@uint16 a1 b1;\n" ++
  "  adds c1@bit s1@uint16 s0 p1;\n" ++
  "  mull h2@uint16 p2@uint16 a2 b2;\n" ++
  "  adds c2@bit s2@uint16 s1 p2;\n" ++
  "  mull h3@uint16 p3@uint16 a3 b3;\n" ++
  "  adds c3@bit s3@uint16 s2 p3;\n" ++
  "{\n" ++
  "  eqmod (s3) (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) (65536)\n" ++
  "  &&\n" ++
  "  true\n" ++
  "}\n\n" ++
  "proc x448_carry_step (uint64 lo, uint64 hi, uint64 carryIn) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    hi <u 36028797018963968@uint64,\n" ++
  "    carryIn <u 4611686018427387904@uint64\n" ++
  "  ]\n" ++
  "}\n" ++
  "  adds cBit@bit sumLo@uint64 lo carryIn;\n" ++
  "  and ab@uint64 lo carryIn;\n" ++
  "  or aob@uint64 lo carryIn;\n" ++
  "  not ns@uint64 sumLo;\n" ++
  "  and cMid@uint64 aob ns;\n" ++
  "  or cOr@uint64 ab cMid;\n" ++
  "  spl c64_1@uint1 c64_lo@uint63 cOr 63;\n" ++
  "  vpc c64@uint64 c64_1;\n" ++
  "  vpc cBit64@uint64 cBit;\n" ++
  "  assert true && c64 = cBit64;\n" ++
  "  assume c64 = cBit64 && true;\n" ++
  "  add sumHi@uint64 hi c64;\n" ++
  "  spl loSh8@uint8 lo56@uint56 sumLo 56;\n" ++
  "  vpc loSh@uint64 loSh8;\n" ++
  "  vpc lo56_64@uint64 lo56;\n" ++
  "  shl hiSh@uint64 sumHi 8;\n" ++
  "  or carryOut@uint64 loSh hiSh;\n" ++
  "  assert true && carryOut = loSh + hiSh;\n" ++
  "  assume carryOut = loSh + hiSh && true;\n" ++
  "{\n" ++
  "  lo56_64 + carryOut * 72057594037927936 = lo + hi * 18446744073709551616 + carryIn\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    lo56_64 <u 72057594037927936@uint64,\n" ++
  "    sumHi <=u 36028797018963968@uint64\n" ++
  "  ]\n" ++
  "}\n\n" ++
  clSntrupFqReduce64 "sntrup_fq_reduce64_4591" Spec.SNTRUPNTT.fq4591Q Spec.SNTRUPNTT.fq4591Mult Spec.SNTRUPNTT.fq4591Half Spec.SNTRUPNTT.fq4591Bound 2319 ++
  clSntrupFqReduce64 "sntrup_fq_reduce64_7177" Spec.SNTRUPNTT.fq7177Q Spec.SNTRUPNTT.fq7177Mult Spec.SNTRUPNTT.fq7177Half Spec.SNTRUPNTT.fq7177Bound 3613 ++
  clSntrupFqReduce64 "sntrup_fq_reduce64_7879" Spec.SNTRUPNTT.fq7879Q Spec.SNTRUPNTT.fq7879Mult Spec.SNTRUPNTT.fq7879Half Spec.SNTRUPNTT.fq7879Bound 4024 ++
  clSntrupNTTMontMul "sntrup_ntt_mont_mul" Spec.SNTRUPNTT.nttTwoPNat Spec.SNTRUPNTT.nttTwoPNat ++
  clSntrupNTTMontMul "sntrup_ntt_mont_mul_4p_p" Spec.SNTRUPNTT.nttFourPNat Spec.SNTRUPNTT.nttPNat ++
  "proc sntrup_ntt_reduce2p (uint64 s) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  s <u " ++ toString Spec.SNTRUPNTT.nttFourPNat ++ "@uint64\n" ++
  "}\n" ++
  "  subb b@bit d@uint64 s " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64;\n" ++
  "  spl sign1@uint1 dLo@uint63 d 63;\n" ++
  "  vpc sign@uint64 sign1;\n" ++
  "  subb bm@bit mask@uint64 0@uint64 sign;\n" ++
  "  and adj@uint64 " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64 mask;\n" ++
  "  adds cy@bit res@uint64 d adj;\n" ++
  "  assert true && and [b = cy, or [adj = 0@uint64, adj = " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64]];\n" ++
  "  assume b = cy && true;\n" ++
  "  assume eqmod (adj) (0) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ") && true;\n" ++
  "{\n" ++
  "  eqmod (res) (s) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ")\n" ++
  "  &&\n" ++
  "  res <u " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64\n" ++
  "}\n\n" ++
  "proc sntrup_ntt_sub2p (uint64 u, uint64 v) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    u <u " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64,\n" ++
  "    v <u " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64\n" ++
  "  ]\n" ++
  "}\n" ++
  "  subb b@bit d@uint64 u v;\n" ++
  "  spl sign1@uint1 dLo@uint63 d 63;\n" ++
  "  vpc sign@uint64 sign1;\n" ++
  "  subb bm@bit mask@uint64 0@uint64 sign;\n" ++
  "  and adj@uint64 " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64 mask;\n" ++
  "  adds cy@bit res@uint64 d adj;\n" ++
  "  assert true && and [b = cy, or [adj = 0@uint64, adj = " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64]];\n" ++
  "  assume b = cy && true;\n" ++
  "  assume eqmod (adj) (0) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ") && true;\n" ++
  "{\n" ++
  "  eqmod (res) (u - v) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ")\n" ++
  "  &&\n" ++
  "  res <u " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64\n" ++
  "}\n\n" ++
  "proc sntrup_ntt_canon (uint64 v) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  v <u " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64\n" ++
  "}\n" ++
  "  subb b@bit d@uint64 v " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64;\n" ++
  "  spl sign1@uint1 dLo@uint63 d 63;\n" ++
  "  vpc sign@uint64 sign1;\n" ++
  "  subb bm@bit mask@uint64 0@uint64 sign;\n" ++
  "  and adj@uint64 " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64 mask;\n" ++
  "  adds cy@bit res@uint64 d adj;\n" ++
  "  assert true && and [b = cy, or [adj = 0@uint64, adj = " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64]];\n" ++
  "  assume b = cy && true;\n" ++
  "  assume eqmod (adj) (0) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ") && true;\n" ++
  "{\n" ++
  "  eqmod (res) (v) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ")\n" ++
  "  &&\n" ++
  "  res <u " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64\n" ++
  "}\n\n" ++
  "proc sntrup_ntt_from_i16 (sint16 v) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  vpc v32@sint32 v;\n" ++
  "  sars sign@sint32 slo@uint31 v32 31;\n" ++
  "  xor xv@sint32 v32 sign;\n" ++
  "  sub abs32@sint32 xv sign;\n" ++
  "  vpc abs@uint64 abs32;\n" ++
  "  and sbit32@sint32 sign 1@sint32;\n" ++
  "  vpc sbit@uint64 sbit32;\n" ++
  "  subb bm@bit mask@uint64 0@uint64 sbit;\n" ++
  "  not nmask@uint64 mask;\n" ++
  "  and pPos@uint64 abs nmask;\n" ++
  "  sub pNegVal@uint64 " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64 abs;\n" ++
  "  and pNeg@uint64 pNegVal mask;\n" ++
  "  or res@uint64 pPos pNeg;\n" ++
  "  vpc v64@sint64 v;\n" ++
  "  add vPlusP@sint64 v64 " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@sint64;\n" ++
  "  vpc resS@sint64 res;\n" ++
  "  assert true && or [and [0@sint64 <=s v64, resS = v64], and [v64 <s 0@sint64, resS = vPlusP]];\n" ++
  "  assume eqmod (resS) (v64) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ") && true;\n" ++
  "{\n" ++
  "  eqmod (res) (v) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ")\n" ++
  "  &&\n" ++
  "  res <u " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64\n" ++
  "}\n\n" ++
  "proc sntrup_ntt_to_i64 (uint64 x) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  x <u " ++ toString Spec.SNTRUPNTT.nttTwoPNat ++ "@uint64\n" ++
  "}\n" ++
  "  subb b0@bit d@uint64 x " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64;\n" ++
  "  spl s0_1@uint1 dLo@uint63 d 63;\n" ++
  "  vpc s0@uint64 s0_1;\n" ++
  "  subb bm0@bit cm@uint64 0@uint64 s0;\n" ++
  "  and adj0@uint64 " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64 cm;\n" ++
  "  adds cy0@bit xc@uint64 d adj0;\n" ++
  "  assert true && and [b0 = cy0, or [adj0 = 0@uint64, adj0 = " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64]];\n" ++
  "  assume b0 = cy0 && true;\n" ++
  "  assume eqmod (adj0) (0) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ") && true;\n" ++
  "  subb b1@bit t@uint64 xc " ++ toString Spec.SNTRUPNTT.nttHalfPNat ++ "@uint64;\n" ++
  "  spl t1@uint1 tLo@uint63 t 63;\n" ++
  "  vpc tHi@uint64 t1;\n" ++
  "  xor isNeg@uint64 1@uint64 tHi;\n" ++
  "  subb bm1@bit mask@uint64 0@uint64 isNeg;\n" ++
  "  and adj1@uint64 " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@uint64 mask;\n" ++
  "  vpc xcS@sint64 xc;\n" ++
  "  vpc adj1S@sint64 adj1;\n" ++
  "  assert true && or [adj1S = 0@sint64, adj1S = " ++ toString Spec.SNTRUPNTT.nttPNat ++ "@sint64];\n" ++
  "  assume eqmod (adj1S) (0) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ") && true;\n" ++
  "  sub res@sint64 xcS adj1S;\n" ++
  "{\n" ++
  "  eqmod (res) (x) (" ++ toString Spec.SNTRUPNTT.nttPNat ++ ")\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-" ++ toString (Spec.SNTRUPNTT.nttHalfPNat - 1) ++ ")@sint64 <=s res,\n" ++
  "    res <=s " ++ toString (Spec.SNTRUPNTT.nttHalfPNat - 1) ++ "@sint64\n" ++
  "  ]\n" ++
  "}\n\n" ++
  clSntrupR3LinComb "sntrup_r3_lincomb_pos" true true ++
  clSntrupR3LinComb "sntrup_r3_lincomb_neg" false false

def phase2GobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/Phase2.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv and Layer 3 CryptoLine.\n" ++
  "package kernels\n\n" ++
  "ensures -1 <= r && r <= 1\n" ++
  "decreases\n" ++
  "pure func F3Freeze(a int16) (r int16)\n\n" ++
  "requires -33554432 <= a && a <= 33554432\n" ++
  "ensures  -2295 <= r && r <= 2295\n" ++
  "decreases\n" ++
  "pure func FqFreeze4591(a int32) (r int16)\n\n" ++
  "requires -33554432 <= a && a <= 33554432\n" ++
  "ensures  -3588 <= r && r <= 3588\n" ++
  "decreases\n" ++
  "pure func FqFreeze7177(a int32) (r int16)\n\n" ++
  "requires -33554432 <= a && a <= 33554432\n" ++
  "ensures  -3939 <= r && r <= 3939\n" ++
  "decreases\n" ++
  "pure func FqFreeze7879(a int32) (r int16)\n\n" ++
  "requires -4096 <= delta && delta <= 4096 && -4096 <= g0 && g0 <= 4096\n" ++
  "decreases\n" ++
  "pure func DivStepInner(delta int32, g0 int16) (r uint32)\n\n" ++
  "decreases\n" ++
  "pure func HQCGFMul(a, b uint8) (r uint8)\n\n" ++
  "requires x < 16777216\n" ++
  "ensures  r < 17669\n" ++
  "decreases\n" ++
  "pure func HQCBarrettReduce17669(x uint32) (r uint16)\n\n" ++
  "requires x < 16777216\n" ++
  "ensures  r < 35851\n" ++
  "decreases\n" ++
  "pure func HQCBarrettReduce35851(x uint32) (r uint16)\n\n" ++
  "requires x < 16777216\n" ++
  "ensures  r < 57637\n" ++
  "decreases\n" ++
  "pure func HQCBarrettReduce57637(x uint32) (r uint16)\n\n" ++
  "requires -16383 <= a && a <= 16383 && -16383 <= b && b <= 16383\n" ++
  "decreases\n" ++
  "pure func HQCRMHadamardStep(a, b int16) (r uint32)\n\n" ++
  "requires cand < 65536 && existing < 65536 && found <= 1\n" ++
  "ensures  r <= 1\n" ++
  "decreases\n" ++
  "pure func HQCCTDupCheckStep(cand, existing, found uint32) (r uint32)\n\n" ++
  "decreases\n" ++
  "pure func FrodoMAC4x8Lane(sum, a0, b0, a1, b1, a2, b2, a3, b3 uint16) (r uint16)\n\n" ++
  "requires acc(dst) && acc(src) && dst != src\n" ++
  "ensures  acc(dst) && acc(src)\n" ++
  "func GF2XorBlock8(dst, src *[8]uint64)\n"

def checkPhase2ExportConsistency (clText gobraText : String) : Bool :=
  let smtDefs : List String := [
    "spec_f3_freeze", "spec_fq_freeze_4591", "spec_fq_freeze_7177", "spec_fq_freeze_7879",
    "spec_divstep_inner", "spec_hqc_gf_mul", "spec_hqc_barrett_17669", "spec_hqc_barrett_35851",
    "spec_hqc_barrett_57637", "spec_hqc_rm_hadamard_step", "spec_hqc_ct_dup_check_step",
    "spec_frodo_mac_4x8_lane", "spec_x448_carry_step", "spec_gf2_xor_lane"
  ]
  let smtMultHex : List String := [
    hexBV 16 Spec.Phase2.fq4591Mult,
    hexBV 16 Spec.Phase2.fq7177Mult,
    hexBV 16 Spec.Phase2.fq7879Mult,
    hexBV 16 Spec.Phase2.hqc17669Mult,
    hexBV 16 Spec.Phase2.hqc35851Mult,
    hexBV 16 Spec.Phase2.hqc57637Mult
  ]
  let clProcs : List String := [
    "proc f3_freeze", "proc fq_freeze_4591", "proc fq_freeze_7177", "proc fq_freeze_7879",
    "proc divstep_inner", "proc hqc_gf_mul", "proc hqc_barrett_17669", "proc hqc_barrett_35851",
    "proc hqc_barrett_57637", "proc hqc_rm_hadamard_step", "proc hqc_ct_dup_check_step",
    "proc frodo_mac_4x8_lane", "proc x448_carry_step",
    "proc sntrup_fq_reduce64_4591", "proc sntrup_fq_reduce64_7177", "proc sntrup_fq_reduce64_7879",
    "proc sntrup_ntt_mont_mul", "proc sntrup_ntt_mont_mul_4p_p",
    "proc sntrup_ntt_reduce2p", "proc sntrup_ntt_sub2p", "proc sntrup_ntt_canon",
    "proc sntrup_ntt_from_i16", "proc sntrup_ntt_to_i64",
    "proc sntrup_r3_lincomb_pos", "proc sntrup_r3_lincomb_neg"
  ]
  let gobraFuncs : List String := [
    "F3Freeze", "FqFreeze4591", "FqFreeze7177", "FqFreeze7879",
    "DivStepInner", "HQCGFMul", "HQCBarrettReduce17669", "HQCBarrettReduce35851",
    "HQCBarrettReduce57637", "HQCRMHadamardStep", "HQCCTDupCheckStep",
    "FrodoMAC4x8Lane", "GF2XorBlock8"
  ]
  smtDefs.all (containsSubstr phase2ScalarSMTLib) &&
  smtMultHex.all (containsSubstr phase2ScalarSMTLib) &&
  clProcs.all (containsSubstr clText) &&
  gobraFuncs.all (containsSubstr gobraText)

end Spec.ExportPhase2
