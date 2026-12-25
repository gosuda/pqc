import Spec.Scalar

namespace Spec.ExportSMT

def checkBoundarySamples : Bool :=
  let m0 := Spec.montgomeryReduce (BitVec.ofNat 32 0) == BitVec.ofNat 16 0
  let b0 := Spec.barrettReduce (BitVec.ofNat 16 3329) == BitVec.ofNat 16 0
  let c0 := Spec.compress4 (BitVec.ofNat 16 0) == Spec.compress4Reference (BitVec.ofNat 16 0)
  let c1 := Spec.compress4 (BitVec.ofNat 16 1664) == Spec.compress4Reference (BitVec.ofNat 16 1664)
  let c2 := Spec.compress4 (BitVec.ofNat 16 3328) == Spec.compress4Reference (BitVec.ofNat 16 3328)
  let r1 := Spec.keccakF1600Round (Vector.replicate 25 (BitVec.ofNat 64 0)) (BitVec.ofNat 64 1)
  let r2 := Spec.keccakF1600Round r1 (BitVec.ofNat 64 32898)
  let k0 := r1[0] == BitVec.ofNat 64 1 && r2[10] != BitVec.ofNat 64 0 && r2[1] != BitVec.ofNat 64 0
  m0 && b0 && c0 && c1 && c2 && k0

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
  "(define-fun spec_compress4 ((x (_ BitVec 16))) (_ BitVec 8)\n" ++
  "  (let ((d (bvadd (bvshl ((_ zero_extend 16) x) #x00000004) #x00000681)))\n" ++
  "    ((_ extract 7 0) (bvand (bvlshr (bvmul d #x00009d7d) #x0000001b) #x0000000f))))\n\n" ++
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

end Spec.ExportSMT
