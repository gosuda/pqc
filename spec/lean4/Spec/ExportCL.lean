import Spec.Scalar

namespace Spec.ExportCL

-- Mechanical CryptoLine specification exporter covering all 22 Layer 0 scalar kernels.
-- Strictly separates algebraic predicates (ebexp) and range predicates (rbexp) with &&.
def scalarCryptoLine : String :=
  "(* Auto-generated from spec/lean4/Spec/Scalar.lean (Layer 0 -> Layer 3 bridge) *)\n" ++
  "proc montgomery_reduce (sint32 a) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-109084672)@sint32 <=s a,\n" ++
  "    a <s 109084672@sint32\n" ++
  "  ]\n" ++
  "}\n" ++
  "  spl a_hi@sint16 a16@uint16 a 16;\n" ++
  "  cast a16s@sint16 a16;\n" ++
  "  mulj t_full@sint32 a16s (-3327)@sint16;\n" ++
  "  spl t_hi@sint16 t_lo@uint16 t_full 16;\n" ++
  "  cast t@sint16 t_lo;\n" ++
  "  vpc t32@sint32 t;\n" ++
  "  mul prod@sint32 t32 3329@sint32;\n" ++
  "  sub diff@sint32 a prod;\n" ++
  "  sars shifted@sint32 sar_lo@uint16 diff 16;\n" ++
  "  assert true && sar_lo = 0@uint16;\n" ++
  "  assume sar_lo = 0 && true;\n" ++
  "  vpc r@sint16 shifted;\n" ++
  "{\n" ++
  "  eqmod (r * 65536) (a) (3329)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-3329)@sint16 <s r,\n" ++
  "    r <s 3329@sint16\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc barrett_reduce (sint16 a) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  vpc a32@sint32 a;\n" ++
  "  mul va@sint32 20159@sint32 a32;\n" ++
  "  add sum@sint32 va 33554432@sint32;\n" ++
  "  sars qhat@sint32 sar_lo@uint26 sum 26;\n" ++
  "  mul tq@sint32 qhat 3329@sint32;\n" ++
  "  sub diff@sint32 a32 tq;\n" ++
  "  vpc r@sint16 diff;\n" ++
  "{\n" ++
  "  eqmod (r) (a) (3329)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-1664)@sint16 <=s r,\n" ++
  "    r <=s 1664@sint16\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc mlkem_canonicalize (sint16 a) =\n" ++
  "{\n" ++
  "  true && true\n" ++
  "}\n" ++
  "  vpc a32@sint32 a;\n" ++
  "  mul va@sint32 20159@sint32 a32;\n" ++
  "  add sum@sint32 va 33554432@sint32;\n" ++
  "  sars qhat@sint32 sar_lo@uint26 sum 26;\n" ++
  "  mul tq@sint32 qhat 3329@sint32;\n" ++
  "  sub diff@sint32 a32 tq;\n" ++
  "  sars mask@sint32 mlo@uint31 diff 31;\n" ++
  "  and adj@sint32 mask 3329@sint32;\n" ++
  "  assert true && or [adj = 0@sint32, adj = 3329@sint32];\n" ++
  "  assume eqmod (adj) (0) (3329) && true;\n" ++
  "  add canon@sint32 diff adj;\n" ++
  "  vpc r@uint16 canon;\n" ++
  "{\n" ++
  "  eqmod (r) (a) (3329)\n" ++
  "  &&\n" ++
  "  r <u 3329@uint16\n" ++
  "}\n\n" ++
  "proc mlkem_pack12_pair (uint16 t0, uint16 t1) =\n" ++
  "{\n" ++
  "  true && and [t0 <u 3329@uint16, t1 <u 3329@uint16]\n" ++
  "}\n" ++
  "  vpc a0@uint32 t0;\n" ++
  "  vpc a1@uint32 t1;\n" ++
  "  and m0@uint32 a0 4095@uint32;\n" ++
  "  and m1@uint32 a1 4095@uint32;\n" ++
  "  shl hi@uint32 m1 12;\n" ++
  "  or r@uint32 m0 hi;\n" ++
  "  assert true && r = (a0 + (a1 * 4096@uint32));\n" ++
  "  assume (r = a0 + a1 * 4096) && true;\n" ++
  "  spl r_hi@uint20 r_lo@uint12 r 12;\n" ++
  "  vpc r_lo32@uint32 r_lo;\n" ++
  "  vpc r_hi32@uint32 r_hi;\n" ++
  "{\n" ++
  "  (r = a0 + a1 * 4096)\n" ++
  "  &&\n" ++
  "  and [r <u 16777216@uint32, r_lo32 = a0, r_hi32 = a1]\n" ++
  "}\n\n" ++
  "proc compress1 (uint16 x) =\n" ++
  "{\n" ++
  "  true && x <u 3329@uint16\n" ++
  "}\n" ++
  "  vpc x32@uint32 x;\n" ++
  "  shl s@uint32 x32 1;\n" ++
  "  add d@uint32 s 1665@uint32;\n" ++
  "  mul p@uint32 d 40317@uint32;\n" ++
  "  shrs q@uint32 q_lo@uint27 p 27;\n" ++
  "  and masked@uint32 q 1@uint32;\n" ++
  "  vpc r@uint8 masked;\n" ++
  "  vpc post_x@uint64 x;\n" ++
  "  mul post_xs@uint64 post_x 4@uint64;\n" ++
  "  add post_num@uint64 post_xs 3329@uint64;\n" ++
  "  vpc post_r@uint64 r;\n" ++
  "  subb post_nowrap@bit post_wdiff@uint64 post_num 13316@uint64;\n" ++
  "  cmov post_q@uint64 post_nowrap post_r 2@uint64;\n" ++
  "  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 2@uint64]];\n" ++
  "  assume eqmod (post_q) (post_r) (2) && true;\n" ++
  "  mul post_q6658@uint64 post_q 6658@uint64;\n" ++
  "  sub post_rem@uint64 post_num post_q6658;\n" ++
  "{\n" ++
  "  eqmod (post_r * 6658 + post_rem) (post_x * 4 + 3329) (13316)\n" ++
  "  &&\n" ++
  "  and [r <u 2@uint8, post_rem <u 6658@uint64]\n" ++
  "}\n\n" ++
  "proc decompress1 (uint8 y) =\n" ++
  "{\n" ++
  "  true && y <u 2@uint8\n" ++
  "}\n" ++
  "  vpc y16@uint16 y;\n" ++
  "  and bit0@uint16 y16 1@uint16;\n" ++
  "  assert true && bit0 = y16;\n" ++
  "  assume (bit0 = y16) && true;\n" ++
  "  mul r@uint16 bit0 1665@uint16;\n" ++
  "{\n" ++
  "  (r = y * 1665) && r <u 3329@uint16\n" ++
  "}\n\n" ++
  "proc compress4 (uint16 x) =\n" ++
  "{\n" ++
  "  true && x <u 3329@uint16\n" ++
  "}\n" ++
  "  vpc x32@uint32 x;\n" ++
  "  shl s@uint32 x32 4;\n" ++
  "  add d@uint32 s 1665@uint32;\n" ++
  "  mul p@uint32 d 40317@uint32;\n" ++
  "  shrs q@uint32 q_lo@uint27 p 27;\n" ++
  "  and masked@uint32 q 15@uint32;\n" ++
  "  vpc r@uint8 masked;\n" ++
  "  vpc post_x@uint64 x;\n" ++
  "  mul post_xs@uint64 post_x 32@uint64;\n" ++
  "  add post_num@uint64 post_xs 3329@uint64;\n" ++
  "  vpc post_r@uint64 r;\n" ++
  "  subb post_nowrap@bit post_wdiff@uint64 post_num 106528@uint64;\n" ++
  "  cmov post_q@uint64 post_nowrap post_r 16@uint64;\n" ++
  "  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 16@uint64]];\n" ++
  "  assume eqmod (post_q) (post_r) (16) && true;\n" ++
  "  mul post_q6658@uint64 post_q 6658@uint64;\n" ++
  "  sub post_rem@uint64 post_num post_q6658;\n" ++
  "{\n" ++
  "  eqmod (post_r * 6658 + post_rem) (post_x * 32 + 3329) (106528)\n" ++
  "  &&\n" ++
  "  and [r <u 16@uint8, post_rem <u 6658@uint64]\n" ++
  "}\n\n" ++
  "proc decompress4 (uint8 y) =\n" ++
  "{\n" ++
  "  true && y <u 16@uint8\n" ++
  "}\n" ++
  "  vpc y32@uint32 y;\n" ++
  "  mul p@uint32 y32 3329@uint32;\n" ++
  "  add s@uint32 p 8@uint32;\n" ++
  "  spl q@uint28 rem4@uint4 s 4;\n" ++
  "  vpc r@uint16 q;\n" ++
  "  vpc post_r@uint32 r;\n" ++
  "  vpc post_rem@uint32 rem4;\n" ++
  "{\n" ++
  "  (post_r * 16 + post_rem = y32 * 3329 + 8)\n" ++
  "  &&\n" ++
  "  and [r <u 3329@uint16, post_rem <u 16@uint32]\n" ++
  "}\n\n" ++
  "proc compress5 (uint16 x) =\n" ++
  "{\n" ++
  "  true && x <u 3329@uint16\n" ++
  "}\n" ++
  "  vpc x64@uint64 x;\n" ++
  "  shl s@uint64 x64 5;\n" ++
  "  add d@uint64 s 1665@uint64;\n" ++
  "  mul p@uint64 d 80635@uint64;\n" ++
  "  shrs q@uint64 q_lo@uint28 p 28;\n" ++
  "  and masked@uint64 q 31@uint64;\n" ++
  "  vpc r@uint8 masked;\n" ++
  "  vpc post_x@uint64 x;\n" ++
  "  mul post_xs@uint64 post_x 64@uint64;\n" ++
  "  add post_num@uint64 post_xs 3329@uint64;\n" ++
  "  vpc post_r@uint64 r;\n" ++
  "  subb post_nowrap@bit post_wdiff@uint64 post_num 213056@uint64;\n" ++
  "  cmov post_q@uint64 post_nowrap post_r 32@uint64;\n" ++
  "  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 32@uint64]];\n" ++
  "  assume eqmod (post_q) (post_r) (32) && true;\n" ++
  "  mul post_q6658@uint64 post_q 6658@uint64;\n" ++
  "  sub post_rem@uint64 post_num post_q6658;\n" ++
  "{\n" ++
  "  eqmod (post_r * 6658 + post_rem) (post_x * 64 + 3329) (213056)\n" ++
  "  &&\n" ++
  "  and [r <u 32@uint8, post_rem <u 6658@uint64]\n" ++
  "}\n\n" ++
  "proc decompress5 (uint8 y) =\n" ++
  "{\n" ++
  "  true && y <u 32@uint8\n" ++
  "}\n" ++
  "  vpc y32@uint32 y;\n" ++
  "  mul p@uint32 y32 3329@uint32;\n" ++
  "  add s@uint32 p 16@uint32;\n" ++
  "  spl q@uint27 rem5@uint5 s 5;\n" ++
  "  vpc r@uint16 q;\n" ++
  "  vpc post_r@uint32 r;\n" ++
  "  vpc post_rem@uint32 rem5;\n" ++
  "{\n" ++
  "  (post_r * 32 + post_rem = y32 * 3329 + 16)\n" ++
  "  &&\n" ++
  "  and [r <u 3329@uint16, post_rem <u 32@uint32]\n" ++
  "}\n\n" ++
  "proc compress10 (uint16 x) =\n" ++
  "{\n" ++
  "  true && x <u 3329@uint16\n" ++
  "}\n" ++
  "  vpc x64@uint64 x;\n" ++
  "  shl s@uint64 x64 10;\n" ++
  "  add d@uint64 s 1665@uint64;\n" ++
  "  mul p@uint64 d 1290167@uint64;\n" ++
  "  shrs q@uint64 q_lo@uint32 p 32;\n" ++
  "  and masked@uint64 q 1023@uint64;\n" ++
  "  vpc r@uint16 masked;\n" ++
  "  vpc post_x@uint64 x;\n" ++
  "  mul post_xs@uint64 post_x 2048@uint64;\n" ++
  "  add post_num@uint64 post_xs 3329@uint64;\n" ++
  "  vpc post_r@uint64 r;\n" ++
  "  subb post_nowrap@bit post_wdiff@uint64 post_num 6817792@uint64;\n" ++
  "  cmov post_q@uint64 post_nowrap post_r 1024@uint64;\n" ++
  "  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 1024@uint64]];\n" ++
  "  assume eqmod (post_q) (post_r) (1024) && true;\n" ++
  "  mul post_q6658@uint64 post_q 6658@uint64;\n" ++
  "  sub post_rem@uint64 post_num post_q6658;\n" ++
  "{\n" ++
  "  eqmod (post_r * 6658 + post_rem) (post_x * 2048 + 3329) (6817792)\n" ++
  "  &&\n" ++
  "  and [r <u 1024@uint16, post_rem <u 6658@uint64]\n" ++
  "}\n\n" ++
  "proc decompress10 (uint16 y) =\n" ++
  "{\n" ++
  "  true && y <u 1024@uint16\n" ++
  "}\n" ++
  "  vpc y32@uint32 y;\n" ++
  "  mul p@uint32 y32 3329@uint32;\n" ++
  "  add s@uint32 p 512@uint32;\n" ++
  "  spl q@uint22 rem10@uint10 s 10;\n" ++
  "  vpc r@uint16 q;\n" ++
  "  vpc post_r@uint32 r;\n" ++
  "  vpc post_rem@uint32 rem10;\n" ++
  "{\n" ++
  "  (post_r * 1024 + post_rem = y32 * 3329 + 512)\n" ++
  "  &&\n" ++
  "  and [r <u 3329@uint16, post_rem <u 1024@uint32]\n" ++
  "}\n\n" ++
  "proc compress11 (uint16 x) =\n" ++
  "{\n" ++
  "  true && x <u 3329@uint16\n" ++
  "}\n" ++
  "  vpc x64@uint64 x;\n" ++
  "  shl s@uint64 x64 11;\n" ++
  "  add d@uint64 s 1665@uint64;\n" ++
  "  mul p@uint64 d 5160669@uint64;\n" ++
  "  shrs q@uint64 q_lo@uint34 p 34;\n" ++
  "  and masked@uint64 q 2047@uint64;\n" ++
  "  vpc r@uint16 masked;\n" ++
  "  vpc post_x@uint64 x;\n" ++
  "  mul post_xs@uint64 post_x 4096@uint64;\n" ++
  "  add post_num@uint64 post_xs 3329@uint64;\n" ++
  "  vpc post_r@uint64 r;\n" ++
  "  subb post_nowrap@bit post_wdiff@uint64 post_num 13635584@uint64;\n" ++
  "  cmov post_q@uint64 post_nowrap post_r 2048@uint64;\n" ++
  "  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 2048@uint64]];\n" ++
  "  assume eqmod (post_q) (post_r) (2048) && true;\n" ++
  "  mul post_q6658@uint64 post_q 6658@uint64;\n" ++
  "  sub post_rem@uint64 post_num post_q6658;\n" ++
  "{\n" ++
  "  eqmod (post_r * 6658 + post_rem) (post_x * 4096 + 3329) (13635584)\n" ++
  "  &&\n" ++
  "  and [r <u 2048@uint16, post_rem <u 6658@uint64]\n" ++
  "}\n\n" ++
  "proc decompress11 (uint16 y) =\n" ++
  "{\n" ++
  "  true && y <u 2048@uint16\n" ++
  "}\n" ++
  "  vpc y32@uint32 y;\n" ++
  "  mul p@uint32 y32 3329@uint32;\n" ++
  "  add s@uint32 p 1024@uint32;\n" ++
  "  spl q@uint21 rem11@uint11 s 11;\n" ++
  "  vpc r@uint16 q;\n" ++
  "  vpc post_r@uint32 r;\n" ++
  "  vpc post_rem@uint32 rem11;\n" ++
  "{\n" ++
  "  (post_r * 2048 + post_rem = y32 * 3329 + 1024)\n" ++
  "  &&\n" ++
  "  and [r <u 3329@uint16, post_rem <u 2048@uint32]\n" ++
  "}\n\n" ++
  "proc mldsa_montgomery_reduce (sint64 a) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-17996808470921216)@sint64 <=s a,\n" ++
  "    a <s 17996808470921216@sint64\n" ++
  "  ]\n" ++
  "}\n" ++
  "  spl a_hi@sint32 a32@uint32 a 32;\n" ++
  "  cast a32s@sint32 a32;\n" ++
  "  mulj t_full@sint64 a32s 58728449@sint32;\n" ++
  "  spl t_hi@sint32 t_lo@uint32 t_full 32;\n" ++
  "  cast t@sint32 t_lo;\n" ++
  "  vpc t64@sint64 t;\n" ++
  "  mul prod@sint64 t64 8380417@sint64;\n" ++
  "  sub diff@sint64 a prod;\n" ++
  "  sars shifted@sint64 sar_lo@uint32 diff 32;\n" ++
  "  assert true && sar_lo = 0@uint32;\n" ++
  "  assume sar_lo = 0 && true;\n" ++
  "  vpc r@sint32 shifted;\n" ++
  "{\n" ++
  "  eqmod (r * 4294967296) (a) (8380417)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-8380417)@sint32 <s r,\n" ++
  "    r <s 8380417@sint32\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc mldsa_reduce32 (sint32 a) =\n" ++
  "{\n" ++
  "  true\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    a <=s 2143289343@sint32\n" ++
  "  ]\n" ++
  "}\n" ++
  "  add sum@sint32 a 4194304@sint32;\n" ++
  "  sars t@sint32 sar_lo@uint23 sum 23;\n" ++
  "  vpc a64@sint64 a;\n" ++
  "  vpc t64@sint64 t;\n" ++
  "  mul tq@sint64 t64 8380417@sint64;\n" ++
  "  sub diff@sint64 a64 tq;\n" ++
  "  vpc r@sint32 diff;\n" ++
  "{\n" ++
  "  eqmod (r) (a) (8380417)\n" ++
  "  &&\n" ++
  "  and [\n" ++
  "    (-6283009)@sint32 <=s r,\n" ++
  "    r <=s 6283008@sint32\n" ++
  "  ]\n" ++
  "}\n\n" ++
  "proc mldsa_freeze (sint32 a) =\n" ++
  "{\n" ++
  "  true && a <=s 2143289343@sint32\n" ++
  "}\n" ++
  "  add sum@sint32 a 4194304@sint32;\n" ++
  "  sars t@sint32 sar_lo@uint23 sum 23;\n" ++
  "  vpc a64@sint64 a;\n" ++
  "  vpc t64@sint64 t;\n" ++
  "  mul tq@sint64 t64 8380417@sint64;\n" ++
  "  sub diff@sint64 a64 tq;\n" ++
  "  sars mask@sint64 mlo@uint63 diff 63;\n" ++
  "  and adj@sint64 mask 8380417@sint64;\n" ++
  "  assert true && or [adj = 0@sint64, adj = 8380417@sint64];\n" ++
  "  assume eqmod (adj) (0) (8380417) && true;\n" ++
  "  add canon@sint64 diff adj;\n" ++
  "  vpc r@uint32 canon;\n" ++
  "{\n" ++
  "  eqmod (r) (a) (8380417)\n" ++
  "  &&\n" ++
  "  r <u 8380417@uint32\n" ++
  "}\n\n" ++
  "proc mldsa_power2round_packed (uint32 a) =\n" ++
  "{\n" ++
  "  true && a <u 8380417@uint32\n" ++
  "}\n" ++
  "  add sum@uint32 a 4095@uint32;\n" ++
  "  shrs a1@uint32 a1_lo@uint13 sum 13;\n" ++
  "  vpc a64@sint64 a;\n" ++
  "  vpc a1_64@sint64 a1;\n" ++
  "  mul a1_sh@sint64 a1_64 8192@sint64;\n" ++
  "  sub a0_s@sint64 a64 a1_sh;\n" ++
  "  cast a0_u64@uint64 a0_s;\n" ++
  "  spl a0_hi@uint32 a0_lo@uint32 a0_u64 32;\n" ++
  "  vpc a0_z@uint64 a0_lo;\n" ++
  "  vpc a1_u64@uint64 a1;\n" ++
  "  shl hi@uint64 a1_u64 32;\n" ++
  "  or r@uint64 hi a0_z;\n" ++
  "  spl post_a1@uint32 post_a0_u@uint32 r 32;\n" ++
  "  cast post_a0@sint32 post_a0_u;\n" ++
  "  vpc post_a1_64@sint64 post_a1;\n" ++
  "  vpc post_a0_64@sint64 post_a0;\n" ++
  "  assert true && and [post_a1_64 = a1_64, post_a0_64 = a0_s];\n" ++
  "  assume and [post_a1_64 = a1_64, post_a0_64 = a0_s] && true;\n" ++
  "{\n" ++
  "  (post_a1_64 * 8192 + post_a0_64 = a)\n" ++
  "  &&\n" ++
  "  and [post_a1 <u 1024@uint32, (-4095)@sint32 <=s post_a0, post_a0 <=s 4096@sint32]\n" ++
  "}\n\n" ++
  "proc mldsa_decompose95232_packed (uint32 a) =\n" ++
  "{\n" ++
  "  true && a <u 8380417@uint32\n" ++
  "}\n" ++
  "  vpc r64@sint64 a;\n" ++
  "  add t0_in@sint64 r64 127@sint64;\n" ++
  "  sars t0@sint64 d0@uint7 t0_in 7;\n" ++
  "  mul p0@sint64 t0 11275@sint64;\n" ++
  "  add p1@sint64 p0 8388608@sint64;\n" ++
  "  sars a1raw@sint64 d1@uint24 p1 24;\n" ++
  "  sub w0@sint64 43@sint64 a1raw;\n" ++
  "  sars wmask@sint64 d2@uint63 w0 63;\n" ++
  "  and w1@sint64 wmask a1raw;\n" ++
  "  xor a1@sint64 a1raw w1;\n" ++
  "  mul a1m@sint64 a1 190464@sint64;\n" ++
  "  sub a0raw@sint64 r64 a1m;\n" ++
  "  sub q0@sint64 4190208@sint64 a0raw;\n" ++
  "  sars qmask@sint64 d3@uint63 q0 63;\n" ++
  "  and qadj@sint64 qmask 8380417@sint64;\n" ++
  "  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];\n" ++
  "  assume eqmod (qadj) (0) (8380417) && true;\n" ++
  "  sub a0@sint64 a0raw qadj;\n" ++
  "  cast a1u@uint64 a1;\n" ++
  "  cast a0u@uint64 a0;\n" ++
  "  spl a0hi@uint32 a0lo@uint32 a0u 32;\n" ++
  "  vpc a0z@uint64 a0lo;\n" ++
  "  shl hi@uint64 a1u 32;\n" ++
  "  or r@uint64 hi a0z;\n" ++
  "  spl post_r1@uint32 post_r0_u@uint32 r 32;\n" ++
  "  cast post_r0@sint32 post_r0_u;\n" ++
  "  vpc post_r1_64@sint64 post_r1;\n" ++
  "  vpc post_r0_64@sint64 post_r0;\n" ++
  "  assert true && and [post_r1_64 = a1, post_r0_64 = a0];\n" ++
  "  assume and [post_r1_64 = a1, post_r0_64 = a0] && true;\n" ++
  "{\n" ++
  "  eqmod (post_r1_64 * 190464 + post_r0_64) (a) (8380417)\n" ++
  "  &&\n" ++
  "  and [post_r1 <u 44@uint32, (-95232)@sint32 <=s post_r0, post_r0 <=s 95232@sint32]\n" ++
  "}\n\n" ++
  "proc mldsa_decompose261888_packed (uint32 a) =\n" ++
  "{\n" ++
  "  true && a <u 8380417@uint32\n" ++
  "}\n" ++
  "  vpc r64@sint64 a;\n" ++
  "  add t0_in@sint64 r64 127@sint64;\n" ++
  "  sars t0@sint64 d0@uint7 t0_in 7;\n" ++
  "  mul p0@sint64 t0 1025@sint64;\n" ++
  "  add p1@sint64 p0 2097152@sint64;\n" ++
  "  sars a1raw@sint64 d1@uint22 p1 22;\n" ++
  "  and a1@sint64 a1raw 15@sint64;\n" ++
  "  mul a1m@sint64 a1 523776@sint64;\n" ++
  "  sub a0raw@sint64 r64 a1m;\n" ++
  "  sub q0@sint64 4190208@sint64 a0raw;\n" ++
  "  sars qmask@sint64 d3@uint63 q0 63;\n" ++
  "  and qadj@sint64 qmask 8380417@sint64;\n" ++
  "  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];\n" ++
  "  assume eqmod (qadj) (0) (8380417) && true;\n" ++
  "  sub a0@sint64 a0raw qadj;\n" ++
  "  cast a1u@uint64 a1;\n" ++
  "  cast a0u@uint64 a0;\n" ++
  "  spl a0hi@uint32 a0lo@uint32 a0u 32;\n" ++
  "  vpc a0z@uint64 a0lo;\n" ++
  "  shl hi@uint64 a1u 32;\n" ++
  "  or r@uint64 hi a0z;\n" ++
  "  spl post_r1@uint32 post_r0_u@uint32 r 32;\n" ++
  "  cast post_r0@sint32 post_r0_u;\n" ++
  "  vpc post_r1_64@sint64 post_r1;\n" ++
  "  vpc post_r0_64@sint64 post_r0;\n" ++
  "  assert true && and [post_r1_64 = a1, post_r0_64 = a0];\n" ++
  "  assume and [post_r1_64 = a1, post_r0_64 = a0] && true;\n" ++
  "{\n" ++
  "  eqmod (post_r1_64 * 523776 + post_r0_64) (a) (8380417)\n" ++
  "  &&\n" ++
  "  and [post_r1 <u 16@uint32, (-261888)@sint32 <=s post_r0, post_r0 <=s 261888@sint32]\n" ++
  "}\n\n" ++
  "proc mldsa_usehint95232 (uint8 h, uint32 a) =\n" ++
  "{\n" ++
  "  true && and [h <u 2@uint8, a <u 8380417@uint32]\n" ++
  "}\n" ++
  "  vpc r64@sint64 a;\n" ++
  "  add t0_in@sint64 r64 127@sint64;\n" ++
  "  sars t0@sint64 d0@uint7 t0_in 7;\n" ++
  "  mul p0@sint64 t0 11275@sint64;\n" ++
  "  add p1@sint64 p0 8388608@sint64;\n" ++
  "  sars a1raw@sint64 d1@uint24 p1 24;\n" ++
  "  sub w0@sint64 43@sint64 a1raw;\n" ++
  "  sars wmask@sint64 d2@uint63 w0 63;\n" ++
  "  and w1@sint64 wmask a1raw;\n" ++
  "  xor a1@sint64 a1raw w1;\n" ++
  "  mul a1m@sint64 a1 190464@sint64;\n" ++
  "  sub a0raw@sint64 r64 a1m;\n" ++
  "  sub q0@sint64 4190208@sint64 a0raw;\n" ++
  "  sars qmask@sint64 d3@uint63 q0 63;\n" ++
  "  and qadj@sint64 qmask 8380417@sint64;\n" ++
  "  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];\n" ++
  "  assume eqmod (qadj) (0) (8380417) && true;\n" ++
  "  sub a0@sint64 a0raw qadj;\n" ++
  "  sub neg_a0@sint64 0@sint64 a0;\n" ++
  "  sars posMask@sint64 d4@uint63 neg_a0 63;\n" ++
  "  xor notPos@sint64 posMask (-1)@sint64;\n" ++
  "  add inc0@sint64 a1 1@sint64;\n" ++
  "  sub incw@sint64 43@sint64 inc0;\n" ++
  "  sars incM@sint64 d5@uint63 incw 63;\n" ++
  "  and incx@sint64 incM inc0;\n" ++
  "  xor inc@sint64 inc0 incx;\n" ++
  "  sub dec0@sint64 a1 1@sint64;\n" ++
  "  sars decM@sint64 d6@uint63 dec0 63;\n" ++
  "  and decAdj@sint64 decM 44@sint64;\n" ++
  "  add dec@sint64 dec0 decAdj;\n" ++
  "  and p1v@sint64 inc posMask;\n" ++
  "  and p2v@sint64 dec notPos;\n" ++
  "  or adj@sint64 p1v p2v;\n" ++
  "  vpc h64@sint64 h;\n" ++
  "  and hBit@sint64 h64 1@sint64;\n" ++
  "  sub hMask@sint64 0@sint64 hBit;\n" ++
  "  xor notH@sint64 hMask (-1)@sint64;\n" ++
  "  and r1v@sint64 adj hMask;\n" ++
  "  and r2v@sint64 a1 notH;\n" ++
  "  or res@sint64 r1v r2v;\n" ++
  "  vpc r@uint32 res;\n" ++
  "  vpc post_r64@sint64 r;\n" ++
  "  mul post_prod@sint64 post_r64 190464@sint64;\n" ++
  "  sub post_raw@sint64 r64 post_prod;\n" ++
  "  sub post_hi_t@sint64 4190208@sint64 post_raw;\n" ++
  "  sars post_hi_m@sint64 post_d_hi@uint63 post_hi_t 63;\n" ++
  "  and post_hi_adj@sint64 post_hi_m 8380417@sint64;\n" ++
  "  assert true && or [post_hi_adj = 0@sint64, post_hi_adj = 8380417@sint64];\n" ++
  "  assume eqmod (post_hi_adj) (0) (8380417) && true;\n" ++
  "  sub post_c1@sint64 post_raw post_hi_adj;\n" ++
  "  add post_lo_t@sint64 post_c1 4190208@sint64;\n" ++
  "  sars post_lo_m@sint64 post_d_lo@uint63 post_lo_t 63;\n" ++
  "  and post_lo_adj@sint64 post_lo_m 8380417@sint64;\n" ++
  "  assert true && or [post_lo_adj = 0@sint64, post_lo_adj = 8380417@sint64];\n" ++
  "  assume eqmod (post_lo_adj) (0) (8380417) && true;\n" ++
  "  add post_diff@sint64 post_c1 post_lo_adj;\n" ++
  "{\n" ++
  "  eqmod (post_r64 * 190464 + post_diff) (r64) (8380417)\n" ++
  "  &&\n" ++
  "  and [r <u 44@uint32, (-190465)@sint64 <=s post_diff, post_diff <=s 190465@sint64]\n" ++
  "}\n\n" ++
  "proc mldsa_usehint261888 (uint8 h, uint32 a) =\n" ++
  "{\n" ++
  "  true && and [h <u 2@uint8, a <u 8380417@uint32]\n" ++
  "}\n" ++
  "  vpc r64@sint64 a;\n" ++
  "  add t0_in@sint64 r64 127@sint64;\n" ++
  "  sars t0@sint64 d0@uint7 t0_in 7;\n" ++
  "  mul p0@sint64 t0 1025@sint64;\n" ++
  "  add p1@sint64 p0 2097152@sint64;\n" ++
  "  sars a1raw@sint64 d1@uint22 p1 22;\n" ++
  "  and a1@sint64 a1raw 15@sint64;\n" ++
  "  mul a1m@sint64 a1 523776@sint64;\n" ++
  "  sub a0raw@sint64 r64 a1m;\n" ++
  "  sub q0@sint64 4190208@sint64 a0raw;\n" ++
  "  sars qmask@sint64 d3@uint63 q0 63;\n" ++
  "  and qadj@sint64 qmask 8380417@sint64;\n" ++
  "  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];\n" ++
  "  assume eqmod (qadj) (0) (8380417) && true;\n" ++
  "  sub a0@sint64 a0raw qadj;\n" ++
  "  sub neg_a0@sint64 0@sint64 a0;\n" ++
  "  sars posMask@sint64 d4@uint63 neg_a0 63;\n" ++
  "  xor notPos@sint64 posMask (-1)@sint64;\n" ++
  "  add inc0@sint64 a1 1@sint64;\n" ++
  "  and inc@sint64 inc0 15@sint64;\n" ++
  "  sub dec0@sint64 a1 1@sint64;\n" ++
  "  and dec@sint64 dec0 15@sint64;\n" ++
  "  and p1v@sint64 inc posMask;\n" ++
  "  and p2v@sint64 dec notPos;\n" ++
  "  or adj@sint64 p1v p2v;\n" ++
  "  vpc h64@sint64 h;\n" ++
  "  and hBit@sint64 h64 1@sint64;\n" ++
  "  sub hMask@sint64 0@sint64 hBit;\n" ++
  "  xor notH@sint64 hMask (-1)@sint64;\n" ++
  "  and r1v@sint64 adj hMask;\n" ++
  "  and r2v@sint64 a1 notH;\n" ++
  "  or res@sint64 r1v r2v;\n" ++
  "  vpc r@uint32 res;\n" ++
  "  vpc post_r64@sint64 r;\n" ++
  "  mul post_prod@sint64 post_r64 523776@sint64;\n" ++
  "  sub post_raw@sint64 r64 post_prod;\n" ++
  "  sub post_hi_t@sint64 4190208@sint64 post_raw;\n" ++
  "  sars post_hi_m@sint64 post_d_hi@uint63 post_hi_t 63;\n" ++
  "  and post_hi_adj@sint64 post_hi_m 8380417@sint64;\n" ++
  "  assert true && or [post_hi_adj = 0@sint64, post_hi_adj = 8380417@sint64];\n" ++
  "  assume eqmod (post_hi_adj) (0) (8380417) && true;\n" ++
  "  sub post_c1@sint64 post_raw post_hi_adj;\n" ++
  "  add post_lo_t@sint64 post_c1 4190208@sint64;\n" ++
  "  sars post_lo_m@sint64 post_d_lo@uint63 post_lo_t 63;\n" ++
  "  and post_lo_adj@sint64 post_lo_m 8380417@sint64;\n" ++
  "  assert true && or [post_lo_adj = 0@sint64, post_lo_adj = 8380417@sint64];\n" ++
  "  assume eqmod (post_lo_adj) (0) (8380417) && true;\n" ++
  "  add post_diff@sint64 post_c1 post_lo_adj;\n" ++
  "{\n" ++
  "  eqmod (post_r64 * 523776 + post_diff) (r64) (8380417)\n" ++
  "  &&\n" ++
  "  and [r <u 16@uint32, (-523777)@sint64 <=s post_diff, post_diff <=s 523777@sint64]\n" ++
  "}\n"

end Spec.ExportCL
