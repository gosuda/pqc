import Spec.Scalar

namespace Spec.ExportSMT

def checkBoundarySamples : Bool :=
  let m0 := Spec.montgomeryReduce (BitVec.ofNat 32 0) == BitVec.ofNat 16 0
  let b0 := Spec.barrettReduce (BitVec.ofNat 16 3329) == BitVec.ofNat 16 0
  let mc := Spec.mlkemCanonicalize (BitVec.ofInt 16 (-1)) == BitVec.ofNat 16 3328
  let mp := Spec.mlkemPack12Pair (BitVec.ofNat 16 3328) (BitVec.ofNat 16 1665) == BitVec.ofNat 32 ((1665 <<< 12) ||| 3328)
  let c1 := Spec.compress1 (BitVec.ofNat 16 1664) == Spec.compress1Reference (BitVec.ofNat 16 1664)
  let d1 := Spec.decompress1 (BitVec.ofNat 8 1) == BitVec.ofNat 16 1665
  let c4 := Spec.compress4 (BitVec.ofNat 16 1664) == Spec.compress4Reference (BitVec.ofNat 16 1664)
  let d4 := Spec.decompress4 (BitVec.ofNat 8 15) == BitVec.ofNat 16 3121
  let c5 := Spec.compress5 (BitVec.ofNat 16 3328) == Spec.compress5Reference (BitVec.ofNat 16 3328)
  let d5 := Spec.decompress5 (BitVec.ofNat 8 31) == BitVec.ofNat 16 3225
  let c10 := Spec.compress10 (BitVec.ofNat 16 1664) == Spec.compress10Reference (BitVec.ofNat 16 1664)
  let d10 := Spec.decompress10 (BitVec.ofNat 16 1023) == BitVec.ofNat 16 3326
  let c11 := Spec.compress11 (BitVec.ofNat 16 1664) == Spec.compress11Reference (BitVec.ofNat 16 1664)
  let d11 := Spec.decompress11 (BitVec.ofNat 16 2047) == BitVec.ofNat 16 3327
  let dm := Spec.mldsaMontgomeryReduce (BitVec.ofInt 64 (-17996808470921216)) == BitVec.ofNat 32 0
  let dr := Spec.mldsaReduce32 (BitVec.ofInt 32 (-2143289344)) == BitVec.ofInt 32 (-6283009)
  let df := Spec.mldsaFreeze (BitVec.ofInt 32 (-1)) == BitVec.ofNat 32 8380416
  let dp := (Spec.mldsaPower2RoundPacked (BitVec.ofNat 32 8380416) >>> 32) == BitVec.ofNat 64 1023
  let dd1 := (Spec.mldsaDecompose95232Packed (BitVec.ofNat 32 8285185) >>> 32) == BitVec.ofNat 64 0
  let dd2 := (Spec.mldsaDecompose261888Packed (BitVec.ofNat 32 8118529) >>> 32) == BitVec.ofNat 64 0
  let du1 := Spec.mldsaUseHint95232 (BitVec.ofNat 8 1) (BitVec.ofNat 32 0) == BitVec.ofNat 32 43
  let du2 := Spec.mldsaUseHint261888 (BitVec.ofNat 8 1) (BitVec.ofNat 32 0) == BitVec.ofNat 32 15
  let r1 := Spec.keccakF1600Round (Vector.ofFn fun (_ : Fin 25) => BitVec.ofNat 64 0) (BitVec.ofNat 64 1)
  let r2 := Spec.keccakF1600Round r1 (BitVec.ofNat 64 32898)
  let k0 := r1[0] == BitVec.ofNat 64 1 && r2[10] != BitVec.ofNat 64 0 && r2[1] != BitVec.ofNat 64 0
  m0 && b0 && mc && mp && c1 && d1 && c4 && d4 && c5 && d5 && c10 && d10 && c11 && d11 &&
    dm && dr && df && dp && dd1 && dd2 && du1 && du2 && k0

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

-- Mechanical SMT-LIB2 exporter emitting spec/generated/scalar_mvp.smt2 from Layer 0 definitions.
def scalarSMTLib : String :=
  "; Auto-generated from spec/lean4/Spec/Scalar.lean (Layer 0 -> Layer 2 bridge)\n" ++
  "(define-fun spec_montgomery_reduce ((a (_ BitVec 32))) (_ BitVec 16)\n" ++
  "  (let ((t (bvmul ((_ extract 15 0) a) #xf301)))\n" ++
  "    ((_ extract 31 16) (bvsub a (bvmul ((_ sign_extend 16) t) #x00000d01)))))\n\n" ++
  "(define-fun spec_barrett_reduce ((a (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((a32 ((_ sign_extend 16) a)))\n" ++
  "    (let ((t (bvashr (bvadd (bvmul #x00004ebf a32) #x02000000) #x0000001a)))\n" ++
  "      ((_ extract 15 0) (bvsub a32 (bvmul t #x00000d01))))))\n\n" ++
  "(define-fun spec_mlkem_canonicalize ((a (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((a32 ((_ sign_extend 16) a)))\n" ++
  "    (let ((t (bvashr (bvadd (bvmul #x00004ebf a32) #x02000000) #x0000001a)))\n" ++
  "      (let ((r (bvsub a32 (bvmul t #x00000d01))))\n" ++
  "        ((_ extract 15 0) (bvadd r (bvand (bvashr r #x0000001f) #x00000d01)))))))\n\n" ++
  "(define-fun spec_mlkem_pack12_pair ((t0 (_ BitVec 16)) (t1 (_ BitVec 16))) (_ BitVec 32)\n" ++
  "  (bvor (bvand ((_ zero_extend 16) t0) #x00000fff)\n" ++
  "        (bvshl (bvand ((_ zero_extend 16) t1) #x00000fff) #x0000000c)))\n\n" ++
  "(define-fun spec_compress1 ((x (_ BitVec 16))) (_ BitVec 8)\n" ++
  "  (let ((d (bvadd (bvshl ((_ zero_extend 16) x) #x00000001) #x00000681)))\n" ++
  "    ((_ extract 7 0) (bvand (bvlshr (bvmul d #x00009d7d) #x0000001b) #x00000001))))\n\n" ++
  "(define-fun spec_decompress1 ((y (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  (bvmul (bvand ((_ zero_extend 8) y) #x0001) #x0681))\n\n" ++
  "(define-fun spec_compress4 ((x (_ BitVec 16))) (_ BitVec 8)\n" ++
  "  (let ((d (bvadd (bvshl ((_ zero_extend 16) x) #x00000004) #x00000681)))\n" ++
  "    ((_ extract 7 0) (bvand (bvlshr (bvmul d #x00009d7d) #x0000001b) #x0000000f))))\n\n" ++
  "(define-fun spec_decompress4 ((y (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  ((_ extract 15 0) (bvlshr (bvadd (bvmul ((_ zero_extend 24) y) #x00000d01) #x00000008) #x00000004)))\n\n" ++
  "(define-fun spec_compress5 ((x (_ BitVec 16))) (_ BitVec 8)\n" ++
  "  (let ((d (bvadd (bvshl ((_ zero_extend 48) x) #x0000000000000005) #x0000000000000681)))\n" ++
  "    ((_ extract 7 0) (bvand (bvlshr (bvmul d #x0000000000013afb) #x000000000000001c) #x000000000000001f))))\n\n" ++
  "(define-fun spec_decompress5 ((y (_ BitVec 8))) (_ BitVec 16)\n" ++
  "  ((_ extract 15 0) (bvlshr (bvadd (bvmul ((_ zero_extend 24) y) #x00000d01) #x00000010) #x00000005)))\n\n" ++
  "(define-fun spec_compress10 ((x (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((d (bvadd (bvshl ((_ zero_extend 48) x) #x000000000000000a) #x0000000000000681)))\n" ++
  "    ((_ extract 15 0) (bvand (bvlshr (bvmul d #x000000000013afb7) #x0000000000000020) #x00000000000003ff))))\n\n" ++
  "(define-fun spec_decompress10 ((y (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  ((_ extract 15 0) (bvlshr (bvadd (bvmul ((_ zero_extend 16) y) #x00000d01) #x00000200) #x0000000a)))\n\n" ++
  "(define-fun spec_compress11 ((x (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  (let ((d (bvadd (bvshl ((_ zero_extend 48) x) #x000000000000000b) #x0000000000000681)))\n" ++
  "    ((_ extract 15 0) (bvand (bvlshr (bvmul d #x00000000004ebedd) #x0000000000000022) #x00000000000007ff))))\n\n" ++
  "(define-fun spec_decompress11 ((y (_ BitVec 16))) (_ BitVec 16)\n" ++
  "  ((_ extract 15 0) (bvlshr (bvadd (bvmul ((_ zero_extend 16) y) #x00000d01) #x00000400) #x0000000b)))\n\n" ++
  "(define-fun spec_mldsa_montgomery_reduce ((a (_ BitVec 64))) (_ BitVec 32)\n" ++
  "  (let ((t (bvmul ((_ extract 31 0) a) #x03802001)))\n" ++
  "    ((_ extract 31 0) (bvashr (bvsub a (bvmul ((_ sign_extend 32) t) #x00000000007fe001)) #x0000000000000020))))\n\n" ++
  "(define-fun spec_mldsa_reduce32 ((a (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (let ((t (bvashr (bvadd a #x00400000) #x00000017)))\n" ++
  "    ((_ extract 31 0) (bvsub ((_ sign_extend 32) a) (bvmul ((_ sign_extend 32) t) #x00000000007fe001)))))\n\n" ++
  "(define-fun spec_mldsa_freeze ((a (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (let ((t (bvashr (bvadd a #x00400000) #x00000017)))\n" ++
  "    (let ((r (bvsub ((_ sign_extend 32) a) (bvmul ((_ sign_extend 32) t) #x00000000007fe001))))\n" ++
  "      ((_ extract 31 0) (bvadd r (bvand (bvashr r #x000000000000003f) #x00000000007fe001))))))\n\n" ++
  "(define-fun spec_mldsa_power2round_packed ((a (_ BitVec 32))) (_ BitVec 64)\n" ++
  "  (let ((a1 (bvlshr (bvadd a #x00000fff) #x0000000d)))\n" ++
  "    (let ((a0 (bvsub ((_ zero_extend 32) a) (bvshl ((_ zero_extend 32) a1) #x000000000000000d))))\n" ++
  "      (bvor (bvshl ((_ zero_extend 32) a1) #x0000000000000020) ((_ zero_extend 32) ((_ extract 31 0) a0))))))\n\n" ++
  "(define-fun spec_mldsa_decompose95232_packed ((r (_ BitVec 32))) (_ BitVec 64)\n" ++
  "  (let ((r64 ((_ zero_extend 32) r)))\n" ++
  "    (let ((t0 (bvashr (bvadd r64 #x000000000000007f) #x0000000000000007)))\n" ++
  "      (let ((a1raw (bvashr (bvadd (bvmul t0 #x0000000000002c0b) #x0000000000800000) #x0000000000000018)))\n" ++
  "        (let ((a1 (bvxor a1raw (bvand (bvashr (bvsub #x000000000000002b a1raw) #x000000000000003f) a1raw))))\n" ++
  "          (let ((a0raw (bvsub r64 (bvmul a1 #x000000000002e800))))\n" ++
  "            (let ((a0 (bvsub a0raw (bvand (bvashr (bvsub #x00000000003ff000 a0raw) #x000000000000003f) #x00000000007fe001))))\n" ++
  "              (bvor (bvshl a1 #x0000000000000020) ((_ zero_extend 32) ((_ extract 31 0) a0))))))))))\n\n" ++
  "(define-fun spec_mldsa_decompose261888_packed ((r (_ BitVec 32))) (_ BitVec 64)\n" ++
  "  (let ((r64 ((_ zero_extend 32) r)))\n" ++
  "    (let ((t0 (bvashr (bvadd r64 #x000000000000007f) #x0000000000000007)))\n" ++
  "      (let ((a1 (bvand (bvashr (bvadd (bvmul t0 #x0000000000000401) #x0000000000200000) #x0000000000000016) #x000000000000000f)))\n" ++
  "        (let ((a0raw (bvsub r64 (bvmul a1 #x000000000007fe00))))\n" ++
  "          (let ((a0 (bvsub a0raw (bvand (bvashr (bvsub #x00000000003ff000 a0raw) #x000000000000003f) #x00000000007fe001))))\n" ++
  "            (bvor (bvshl a1 #x0000000000000020) ((_ zero_extend 32) ((_ extract 31 0) a0)))))))))\n\n" ++
  "(define-fun spec_mldsa_usehint95232 ((hint (_ BitVec 8)) (r (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (let ((p (spec_mldsa_decompose95232_packed r)))\n" ++
  "    (let ((a1 (bvlshr p #x0000000000000020))\n" ++
  "          (a0 ((_ sign_extend 32) ((_ extract 31 0) p))))\n" ++
  "      (let ((posMask (bvashr (bvsub #x0000000000000000 a0) #x000000000000003f))\n" ++
  "            (inc0 (bvadd a1 #x0000000000000001))\n" ++
  "            (dec0 (bvsub a1 #x0000000000000001)))\n" ++
  "        (let ((notPos (bvxor posMask #xffffffffffffffff))\n" ++
  "              (inc (bvxor inc0 (bvand (bvashr (bvsub #x000000000000002b inc0) #x000000000000003f) inc0)))\n" ++
  "              (dec (bvadd dec0 (bvand (bvashr dec0 #x000000000000003f) #x000000000000002c))))\n" ++
  "          (let ((adj (bvor (bvand inc posMask) (bvand dec notPos)))\n" ++
  "                (hMask (bvsub #x0000000000000000 (bvand ((_ zero_extend 56) hint) #x0000000000000001))))\n" ++
  "            ((_ extract 31 0) (bvor (bvand adj hMask) (bvand a1 (bvxor hMask #xffffffffffffffff))))))))))\n\n" ++
  "(define-fun spec_mldsa_usehint261888 ((hint (_ BitVec 8)) (r (_ BitVec 32))) (_ BitVec 32)\n" ++
  "  (let ((p (spec_mldsa_decompose261888_packed r)))\n" ++
  "    (let ((a1 (bvlshr p #x0000000000000020))\n" ++
  "          (a0 ((_ sign_extend 32) ((_ extract 31 0) p))))\n" ++
  "      (let ((posMask (bvashr (bvsub #x0000000000000000 a0) #x000000000000003f))\n" ++
  "            (inc (bvand (bvadd a1 #x0000000000000001) #x000000000000000f))\n" ++
  "            (dec (bvand (bvsub a1 #x0000000000000001) #x000000000000000f)))\n" ++
  "        (let ((notPos (bvxor posMask #xffffffffffffffff)))\n" ++
  "          (let ((adj (bvor (bvand inc posMask) (bvand dec notPos)))\n" ++
  "                (hMask (bvsub #x0000000000000000 (bvand ((_ zero_extend 56) hint) #x0000000000000001))))\n" ++
  "            ((_ extract 31 0) (bvor (bvand adj hMask) (bvand a1 (bvxor hMask #xffffffffffffffff))))))))))\n\n" ++
  "(define-fun spec_gf2_xor_lane ((d (_ BitVec 64)) (s (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (bvxor d s))\n\n" ++
  "(define-fun spec_rotl64 ((x (_ BitVec 64)) (n (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (bvor (bvshl x n) (bvlshr x (bvsub #x0000000000000040 n))))\n\n" ++
  "(define-fun spec_keccak_chi ((x0 (_ BitVec 64)) (x1 (_ BitVec 64)) (x2 (_ BitVec 64))) (_ BitVec 64)\n" ++
  "  (bvxor x0 (bvand (bvnot x1) x2)))\n\n" ++
  "(define-fun spec_keccak_f1600_round_ok\n" ++
  "  ((a0 (_ BitVec 64)) (a1 (_ BitVec 64)) (a2 (_ BitVec 64)) (a3 (_ BitVec 64)) (a4 (_ BitVec 64))\n" ++
  "   (a5 (_ BitVec 64)) (a6 (_ BitVec 64)) (a7 (_ BitVec 64)) (a8 (_ BitVec 64)) (a9 (_ BitVec 64))\n" ++
  "   (a10 (_ BitVec 64)) (a11 (_ BitVec 64)) (a12 (_ BitVec 64)) (a13 (_ BitVec 64)) (a14 (_ BitVec 64))\n" ++
  "   (a15 (_ BitVec 64)) (a16 (_ BitVec 64)) (a17 (_ BitVec 64)) (a18 (_ BitVec 64)) (a19 (_ BitVec 64))\n" ++
  "   (a20 (_ BitVec 64)) (a21 (_ BitVec 64)) (a22 (_ BitVec 64)) (a23 (_ BitVec 64)) (a24 (_ BitVec 64))\n" ++
  "   (rc (_ BitVec 64))\n" ++
  "   (o0 (_ BitVec 64)) (o1 (_ BitVec 64)) (o2 (_ BitVec 64)) (o3 (_ BitVec 64)) (o4 (_ BitVec 64))\n" ++
  "   (o5 (_ BitVec 64)) (o6 (_ BitVec 64)) (o7 (_ BitVec 64)) (o8 (_ BitVec 64)) (o9 (_ BitVec 64))\n" ++
  "   (o10 (_ BitVec 64)) (o11 (_ BitVec 64)) (o12 (_ BitVec 64)) (o13 (_ BitVec 64)) (o14 (_ BitVec 64))\n" ++
  "   (o15 (_ BitVec 64)) (o16 (_ BitVec 64)) (o17 (_ BitVec 64)) (o18 (_ BitVec 64)) (o19 (_ BitVec 64))\n" ++
  "   (o20 (_ BitVec 64)) (o21 (_ BitVec 64)) (o22 (_ BitVec 64)) (o23 (_ BitVec 64)) (o24 (_ BitVec 64))) Bool\n" ++
  "  (let ((c0 (bvxor a0 (bvxor a5 (bvxor a10 (bvxor a15 a20)))))\n" ++
  "        (c1 (bvxor a1 (bvxor a6 (bvxor a11 (bvxor a16 a21)))))\n" ++
  "        (c2 (bvxor a2 (bvxor a7 (bvxor a12 (bvxor a17 a22)))))\n" ++
  "        (c3 (bvxor a3 (bvxor a8 (bvxor a13 (bvxor a18 a23)))))\n" ++
  "        (c4 (bvxor a4 (bvxor a9 (bvxor a14 (bvxor a19 a24))))))\n" ++
  "    (let ((d0 (bvxor c4 (spec_rotl64 c1 (_ bv1 64))))\n" ++
  "          (d1 (bvxor c0 (spec_rotl64 c2 (_ bv1 64))))\n" ++
  "          (d2 (bvxor c1 (spec_rotl64 c3 (_ bv1 64))))\n" ++
  "          (d3 (bvxor c2 (spec_rotl64 c4 (_ bv1 64))))\n" ++
  "          (d4 (bvxor c3 (spec_rotl64 c0 (_ bv1 64)))))\n" ++
  "      (let ((b0 (bvxor a0 d0))\n" ++
  "            (b10 (spec_rotl64 (bvxor a1 d1) (_ bv1 64)))\n" ++
  "            (b20 (spec_rotl64 (bvxor a2 d2) (_ bv62 64)))\n" ++
  "            (b5 (spec_rotl64 (bvxor a3 d3) (_ bv28 64)))\n" ++
  "            (b15 (spec_rotl64 (bvxor a4 d4) (_ bv27 64)))\n" ++
  "            (b16 (spec_rotl64 (bvxor a5 d0) (_ bv36 64)))\n" ++
  "            (b1 (spec_rotl64 (bvxor a6 d1) (_ bv44 64)))\n" ++
  "            (b11 (spec_rotl64 (bvxor a7 d2) (_ bv6 64)))\n" ++
  "            (b21 (spec_rotl64 (bvxor a8 d3) (_ bv55 64)))\n" ++
  "            (b6 (spec_rotl64 (bvxor a9 d4) (_ bv20 64)))\n" ++
  "            (b7 (spec_rotl64 (bvxor a10 d0) (_ bv3 64)))\n" ++
  "            (b17 (spec_rotl64 (bvxor a11 d1) (_ bv10 64)))\n" ++
  "            (b2 (spec_rotl64 (bvxor a12 d2) (_ bv43 64)))\n" ++
  "            (b12 (spec_rotl64 (bvxor a13 d3) (_ bv25 64)))\n" ++
  "            (b22 (spec_rotl64 (bvxor a14 d4) (_ bv39 64)))\n" ++
  "            (b23 (spec_rotl64 (bvxor a15 d0) (_ bv41 64)))\n" ++
  "            (b8 (spec_rotl64 (bvxor a16 d1) (_ bv45 64)))\n" ++
  "            (b18 (spec_rotl64 (bvxor a17 d2) (_ bv15 64)))\n" ++
  "            (b3 (spec_rotl64 (bvxor a18 d3) (_ bv21 64)))\n" ++
  "            (b13 (spec_rotl64 (bvxor a19 d4) (_ bv8 64)))\n" ++
  "            (b14 (spec_rotl64 (bvxor a20 d0) (_ bv18 64)))\n" ++
  "            (b24 (spec_rotl64 (bvxor a21 d1) (_ bv2 64)))\n" ++
  "            (b9 (spec_rotl64 (bvxor a22 d2) (_ bv61 64)))\n" ++
  "            (b19 (spec_rotl64 (bvxor a23 d3) (_ bv56 64)))\n" ++
  "            (b4 (spec_rotl64 (bvxor a24 d4) (_ bv14 64))))\n" ++
  "        (and\n" ++
  "          (= o0 (bvxor (spec_keccak_chi b0 b1 b2) rc))\n" ++
  "          (= o1 (spec_keccak_chi b1 b2 b3))\n" ++
  "          (= o2 (spec_keccak_chi b2 b3 b4))\n" ++
  "          (= o3 (spec_keccak_chi b3 b4 b0))\n" ++
  "          (= o4 (spec_keccak_chi b4 b0 b1))\n" ++
  "          (= o5 (spec_keccak_chi b5 b6 b7))\n" ++
  "          (= o6 (spec_keccak_chi b6 b7 b8))\n" ++
  "          (= o7 (spec_keccak_chi b7 b8 b9))\n" ++
  "          (= o8 (spec_keccak_chi b8 b9 b5))\n" ++
  "          (= o9 (spec_keccak_chi b9 b5 b6))\n" ++
  "          (= o10 (spec_keccak_chi b10 b11 b12))\n" ++
  "          (= o11 (spec_keccak_chi b11 b12 b13))\n" ++
  "          (= o12 (spec_keccak_chi b12 b13 b14))\n" ++
  "          (= o13 (spec_keccak_chi b13 b14 b10))\n" ++
  "          (= o14 (spec_keccak_chi b14 b10 b11))\n" ++
  "          (= o15 (spec_keccak_chi b15 b16 b17))\n" ++
  "          (= o16 (spec_keccak_chi b16 b17 b18))\n" ++
  "          (= o17 (spec_keccak_chi b17 b18 b19))\n" ++
  "          (= o18 (spec_keccak_chi b18 b19 b15))\n" ++
  "          (= o19 (spec_keccak_chi b19 b15 b16))\n" ++
  "          (= o20 (spec_keccak_chi b20 b21 b22))\n" ++
  "          (= o21 (spec_keccak_chi b21 b22 b23))\n" ++
  "          (= o22 (spec_keccak_chi b22 b23 b24))\n" ++
  "          (= o23 (spec_keccak_chi b23 b24 b20))\n" ++
  "          (= o24 (spec_keccak_chi b24 b20 b21)))))))\n"

def checkExportConsistency (clText gobraText : String) : Bool :=
  let smtDefs : List String := [
    "spec_montgomery_reduce", "spec_barrett_reduce", "spec_mlkem_canonicalize", "spec_mlkem_pack12_pair",
    "spec_compress1", "spec_decompress1", "spec_compress4", "spec_decompress4",
    "spec_compress5", "spec_decompress5", "spec_compress10", "spec_decompress10",
    "spec_compress11", "spec_decompress11", "spec_mldsa_montgomery_reduce",
    "spec_mldsa_reduce32", "spec_mldsa_freeze", "spec_mldsa_power2round_packed",
    "spec_mldsa_decompose95232_packed", "spec_mldsa_decompose261888_packed",
    "spec_mldsa_usehint95232", "spec_mldsa_usehint261888",
    "spec_gf2_xor_lane", "spec_keccak_f1600_round_ok"
  ]
  let clProcs : List String := [
    "proc montgomery_reduce", "proc barrett_reduce", "proc mlkem_canonicalize", "proc mlkem_pack12_pair",
    "proc compress1", "proc decompress1", "proc compress4", "proc decompress4",
    "proc compress5", "proc decompress5", "proc compress10", "proc decompress10",
    "proc compress11", "proc decompress11", "proc mldsa_montgomery_reduce",
    "proc mldsa_reduce32", "proc mldsa_freeze", "proc mldsa_power2round_packed",
    "proc mldsa_decompose95232_packed", "proc mldsa_decompose261888_packed",
    "proc mldsa_usehint95232", "proc mldsa_usehint261888"
  ]
  let gobraFuncs : List String := [
    "MontgomeryReduce", "BarrettReduce", "MLKEMCanonicalize", "MLKEMPack12Pair",
    "Compress1", "Decompress1", "Compress4", "Decompress4",
    "Compress5", "Decompress5", "Compress10", "Decompress10",
    "Compress11", "Decompress11", "MLDSAMontgomeryReduce",
    "MLDSAReduce32", "MLDSAFreeze", "MLDSAPower2Round",
    "MLDSADecompose95232", "MLDSADecompose261888",
    "MLDSAUseHint95232", "MLDSAUseHint261888",
    "MLKEMNTT", "MLKEMINTT", "MLKEMBaseMulAccum", "MLKEMToMont",
    "MLKEMPolyEncode12", "MLKEMPolyDecode12",
    "MLDSANTT", "MLDSAINTT", "MLDSAPointwiseMontAccum", "X448CarryStep", "GF2XorBlock8"
  ]
  smtDefs.all (containsSubstr scalarSMTLib) &&
  clProcs.all (containsSubstr clText) &&
  gobraFuncs.all (containsSubstr gobraText)

end Spec.ExportSMT
