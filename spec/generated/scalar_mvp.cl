(* Auto-generated from spec/lean4/Spec/Scalar.lean (Layer 0 -> Layer 3 bridge) *)
proc montgomery_reduce (sint32 a) =
{
  true
  &&
  and [
    (-109084672)@sint32 <=s a,
    a <s 109084672@sint32
  ]
}
  spl a_hi@sint16 a16@uint16 a 16;
  cast a16s@sint16 a16;
  mulj t_full@sint32 a16s (-3327)@sint16;
  spl t_hi@sint16 t_lo@uint16 t_full 16;
  cast t@sint16 t_lo;
  vpc t32@sint32 t;
  mul prod@sint32 t32 3329@sint32;
  sub diff@sint32 a prod;
  sars shifted@sint32 sar_lo@uint16 diff 16;
  assert true && sar_lo = 0@uint16;
  assume sar_lo = 0 && true;
  vpc r@sint16 shifted;
{
  eqmod (r * 65536) (a) (3329)
  &&
  and [
    (-3329)@sint16 <s r,
    r <s 3329@sint16
  ]
}

proc barrett_reduce (sint16 a) =
{
  true && true
}
  vpc a32@sint32 a;
  mul va@sint32 20159@sint32 a32;
  add sum@sint32 va 33554432@sint32;
  sars qhat@sint32 sar_lo@uint26 sum 26;
  mul tq@sint32 qhat 3329@sint32;
  sub diff@sint32 a32 tq;
  vpc r@sint16 diff;
{
  eqmod (r) (a) (3329)
  &&
  and [
    (-1664)@sint16 <=s r,
    r <=s 1664@sint16
  ]
}

proc mlkem_canonicalize (sint16 a) =
{
  true && true
}
  vpc a32@sint32 a;
  mul va@sint32 20159@sint32 a32;
  add sum@sint32 va 33554432@sint32;
  sars qhat@sint32 sar_lo@uint26 sum 26;
  mul tq@sint32 qhat 3329@sint32;
  sub diff@sint32 a32 tq;
  sars mask@sint32 mlo@uint31 diff 31;
  and adj@sint32 mask 3329@sint32;
  assert true && or [adj = 0@sint32, adj = 3329@sint32];
  assume eqmod (adj) (0) (3329) && true;
  add canon@sint32 diff adj;
  vpc r@uint16 canon;
{
  eqmod (r) (a) (3329)
  &&
  r <u 3329@uint16
}

proc mlkem_pack12_pair (uint16 t0, uint16 t1) =
{
  true && and [t0 <u 3329@uint16, t1 <u 3329@uint16]
}
  vpc a0@uint32 t0;
  vpc a1@uint32 t1;
  and m0@uint32 a0 4095@uint32;
  and m1@uint32 a1 4095@uint32;
  shl hi@uint32 m1 12;
  or r@uint32 m0 hi;
  assert true && r = (a0 + (a1 * 4096@uint32));
  assume (r = a0 + a1 * 4096) && true;
  spl r_hi@uint20 r_lo@uint12 r 12;
  vpc r_lo32@uint32 r_lo;
  vpc r_hi32@uint32 r_hi;
{
  (r = a0 + a1 * 4096)
  &&
  and [r <u 16777216@uint32, r_lo32 = a0, r_hi32 = a1]
}

proc compress1 (uint16 x) =
{
  true && x <u 3329@uint16
}
  vpc x32@uint32 x;
  shl s@uint32 x32 1;
  add d@uint32 s 1665@uint32;
  mul p@uint32 d 40317@uint32;
  shrs q@uint32 q_lo@uint27 p 27;
  and masked@uint32 q 1@uint32;
  vpc r@uint8 masked;
  vpc post_x@uint64 x;
  mul post_xs@uint64 post_x 4@uint64;
  add post_num@uint64 post_xs 3329@uint64;
  vpc post_r@uint64 r;
  subb post_nowrap@bit post_wdiff@uint64 post_num 13316@uint64;
  cmov post_q@uint64 post_nowrap post_r 2@uint64;
  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 2@uint64]];
  assume eqmod (post_q) (post_r) (2) && true;
  mul post_q6658@uint64 post_q 6658@uint64;
  sub post_rem@uint64 post_num post_q6658;
{
  eqmod (post_r * 6658 + post_rem) (post_x * 4 + 3329) (13316)
  &&
  and [r <u 2@uint8, post_rem <u 6658@uint64]
}

proc decompress1 (uint8 y) =
{
  true && y <u 2@uint8
}
  vpc y16@uint16 y;
  and bit0@uint16 y16 1@uint16;
  assert true && bit0 = y16;
  assume (bit0 = y16) && true;
  mul r@uint16 bit0 1665@uint16;
{
  (r = y * 1665) && r <u 3329@uint16
}

proc compress4 (uint16 x) =
{
  true && x <u 3329@uint16
}
  vpc x32@uint32 x;
  shl s@uint32 x32 4;
  add d@uint32 s 1665@uint32;
  mul p@uint32 d 40317@uint32;
  shrs q@uint32 q_lo@uint27 p 27;
  and masked@uint32 q 15@uint32;
  vpc r@uint8 masked;
  vpc post_x@uint64 x;
  mul post_xs@uint64 post_x 32@uint64;
  add post_num@uint64 post_xs 3329@uint64;
  vpc post_r@uint64 r;
  subb post_nowrap@bit post_wdiff@uint64 post_num 106528@uint64;
  cmov post_q@uint64 post_nowrap post_r 16@uint64;
  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 16@uint64]];
  assume eqmod (post_q) (post_r) (16) && true;
  mul post_q6658@uint64 post_q 6658@uint64;
  sub post_rem@uint64 post_num post_q6658;
{
  eqmod (post_r * 6658 + post_rem) (post_x * 32 + 3329) (106528)
  &&
  and [r <u 16@uint8, post_rem <u 6658@uint64]
}

proc decompress4 (uint8 y) =
{
  true && y <u 16@uint8
}
  vpc y32@uint32 y;
  mul p@uint32 y32 3329@uint32;
  add s@uint32 p 8@uint32;
  spl q@uint28 rem4@uint4 s 4;
  vpc r@uint16 q;
  vpc post_r@uint32 r;
  vpc post_rem@uint32 rem4;
{
  (post_r * 16 + post_rem = y32 * 3329 + 8)
  &&
  and [r <u 3329@uint16, post_rem <u 16@uint32]
}

proc compress5 (uint16 x) =
{
  true && x <u 3329@uint16
}
  vpc x64@uint64 x;
  shl s@uint64 x64 5;
  add d@uint64 s 1665@uint64;
  mul p@uint64 d 80635@uint64;
  shrs q@uint64 q_lo@uint28 p 28;
  and masked@uint64 q 31@uint64;
  vpc r@uint8 masked;
  vpc post_x@uint64 x;
  mul post_xs@uint64 post_x 64@uint64;
  add post_num@uint64 post_xs 3329@uint64;
  vpc post_r@uint64 r;
  subb post_nowrap@bit post_wdiff@uint64 post_num 213056@uint64;
  cmov post_q@uint64 post_nowrap post_r 32@uint64;
  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 32@uint64]];
  assume eqmod (post_q) (post_r) (32) && true;
  mul post_q6658@uint64 post_q 6658@uint64;
  sub post_rem@uint64 post_num post_q6658;
{
  eqmod (post_r * 6658 + post_rem) (post_x * 64 + 3329) (213056)
  &&
  and [r <u 32@uint8, post_rem <u 6658@uint64]
}

proc decompress5 (uint8 y) =
{
  true && y <u 32@uint8
}
  vpc y32@uint32 y;
  mul p@uint32 y32 3329@uint32;
  add s@uint32 p 16@uint32;
  spl q@uint27 rem5@uint5 s 5;
  vpc r@uint16 q;
  vpc post_r@uint32 r;
  vpc post_rem@uint32 rem5;
{
  (post_r * 32 + post_rem = y32 * 3329 + 16)
  &&
  and [r <u 3329@uint16, post_rem <u 32@uint32]
}

proc compress10 (uint16 x) =
{
  true && x <u 3329@uint16
}
  vpc x64@uint64 x;
  shl s@uint64 x64 10;
  add d@uint64 s 1665@uint64;
  mul p@uint64 d 1290167@uint64;
  shrs q@uint64 q_lo@uint32 p 32;
  and masked@uint64 q 1023@uint64;
  vpc r@uint16 masked;
  vpc post_x@uint64 x;
  mul post_xs@uint64 post_x 2048@uint64;
  add post_num@uint64 post_xs 3329@uint64;
  vpc post_r@uint64 r;
  subb post_nowrap@bit post_wdiff@uint64 post_num 6817792@uint64;
  cmov post_q@uint64 post_nowrap post_r 1024@uint64;
  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 1024@uint64]];
  assume eqmod (post_q) (post_r) (1024) && true;
  mul post_q6658@uint64 post_q 6658@uint64;
  sub post_rem@uint64 post_num post_q6658;
{
  eqmod (post_r * 6658 + post_rem) (post_x * 2048 + 3329) (6817792)
  &&
  and [r <u 1024@uint16, post_rem <u 6658@uint64]
}

proc decompress10 (uint16 y) =
{
  true && y <u 1024@uint16
}
  vpc y32@uint32 y;
  mul p@uint32 y32 3329@uint32;
  add s@uint32 p 512@uint32;
  spl q@uint22 rem10@uint10 s 10;
  vpc r@uint16 q;
  vpc post_r@uint32 r;
  vpc post_rem@uint32 rem10;
{
  (post_r * 1024 + post_rem = y32 * 3329 + 512)
  &&
  and [r <u 3329@uint16, post_rem <u 1024@uint32]
}

proc compress11 (uint16 x) =
{
  true && x <u 3329@uint16
}
  vpc x64@uint64 x;
  shl s@uint64 x64 11;
  add d@uint64 s 1665@uint64;
  mul p@uint64 d 5160669@uint64;
  shrs q@uint64 q_lo@uint34 p 34;
  and masked@uint64 q 2047@uint64;
  vpc r@uint16 masked;
  vpc post_x@uint64 x;
  mul post_xs@uint64 post_x 4096@uint64;
  add post_num@uint64 post_xs 3329@uint64;
  vpc post_r@uint64 r;
  subb post_nowrap@bit post_wdiff@uint64 post_num 13635584@uint64;
  cmov post_q@uint64 post_nowrap post_r 2048@uint64;
  assert true && or [and [post_nowrap = 1@bit, post_q = post_r], and [post_nowrap = 0@bit, post_r = 0@uint64, post_q = 2048@uint64]];
  assume eqmod (post_q) (post_r) (2048) && true;
  mul post_q6658@uint64 post_q 6658@uint64;
  sub post_rem@uint64 post_num post_q6658;
{
  eqmod (post_r * 6658 + post_rem) (post_x * 4096 + 3329) (13635584)
  &&
  and [r <u 2048@uint16, post_rem <u 6658@uint64]
}

proc decompress11 (uint16 y) =
{
  true && y <u 2048@uint16
}
  vpc y32@uint32 y;
  mul p@uint32 y32 3329@uint32;
  add s@uint32 p 1024@uint32;
  spl q@uint21 rem11@uint11 s 11;
  vpc r@uint16 q;
  vpc post_r@uint32 r;
  vpc post_rem@uint32 rem11;
{
  (post_r * 2048 + post_rem = y32 * 3329 + 1024)
  &&
  and [r <u 3329@uint16, post_rem <u 2048@uint32]
}

proc mldsa_montgomery_reduce (sint64 a) =
{
  true
  &&
  and [
    (-17996808470921216)@sint64 <=s a,
    a <s 17996808470921216@sint64
  ]
}
  spl a_hi@sint32 a32@uint32 a 32;
  cast a32s@sint32 a32;
  mulj t_full@sint64 a32s 58728449@sint32;
  spl t_hi@sint32 t_lo@uint32 t_full 32;
  cast t@sint32 t_lo;
  vpc t64@sint64 t;
  mul prod@sint64 t64 8380417@sint64;
  sub diff@sint64 a prod;
  sars shifted@sint64 sar_lo@uint32 diff 32;
  assert true && sar_lo = 0@uint32;
  assume sar_lo = 0 && true;
  vpc r@sint32 shifted;
{
  eqmod (r * 4294967296) (a) (8380417)
  &&
  and [
    (-8380417)@sint32 <s r,
    r <s 8380417@sint32
  ]
}

proc mldsa_reduce32 (sint32 a) =
{
  true
  &&
  and [
    a <=s 2143289343@sint32
  ]
}
  add sum@sint32 a 4194304@sint32;
  sars t@sint32 sar_lo@uint23 sum 23;
  vpc a64@sint64 a;
  vpc t64@sint64 t;
  mul tq@sint64 t64 8380417@sint64;
  sub diff@sint64 a64 tq;
  vpc r@sint32 diff;
{
  eqmod (r) (a) (8380417)
  &&
  and [
    (-6283009)@sint32 <=s r,
    r <=s 6283008@sint32
  ]
}

proc mldsa_freeze (sint32 a) =
{
  true && a <=s 2143289343@sint32
}
  add sum@sint32 a 4194304@sint32;
  sars t@sint32 sar_lo@uint23 sum 23;
  vpc a64@sint64 a;
  vpc t64@sint64 t;
  mul tq@sint64 t64 8380417@sint64;
  sub diff@sint64 a64 tq;
  sars mask@sint64 mlo@uint63 diff 63;
  and adj@sint64 mask 8380417@sint64;
  assert true && or [adj = 0@sint64, adj = 8380417@sint64];
  assume eqmod (adj) (0) (8380417) && true;
  add canon@sint64 diff adj;
  vpc r@uint32 canon;
{
  eqmod (r) (a) (8380417)
  &&
  r <u 8380417@uint32
}

proc mldsa_power2round_packed (uint32 a) =
{
  true && a <u 8380417@uint32
}
  add sum@uint32 a 4095@uint32;
  shrs a1@uint32 a1_lo@uint13 sum 13;
  vpc a64@sint64 a;
  vpc a1_64@sint64 a1;
  mul a1_sh@sint64 a1_64 8192@sint64;
  sub a0_s@sint64 a64 a1_sh;
  cast a0_u64@uint64 a0_s;
  spl a0_hi@uint32 a0_lo@uint32 a0_u64 32;
  vpc a0_z@uint64 a0_lo;
  vpc a1_u64@uint64 a1;
  shl hi@uint64 a1_u64 32;
  or r@uint64 hi a0_z;
  spl post_a1@uint32 post_a0_u@uint32 r 32;
  cast post_a0@sint32 post_a0_u;
  vpc post_a1_64@sint64 post_a1;
  vpc post_a0_64@sint64 post_a0;
  assert true && and [post_a1_64 = a1_64, post_a0_64 = a0_s];
  assume and [post_a1_64 = a1_64, post_a0_64 = a0_s] && true;
{
  (post_a1_64 * 8192 + post_a0_64 = a)
  &&
  and [post_a1 <u 1024@uint32, (-4095)@sint32 <=s post_a0, post_a0 <=s 4096@sint32]
}

proc mldsa_decompose95232_packed (uint32 a) =
{
  true && a <u 8380417@uint32
}
  vpc r64@sint64 a;
  add t0_in@sint64 r64 127@sint64;
  sars t0@sint64 d0@uint7 t0_in 7;
  mul p0@sint64 t0 11275@sint64;
  add p1@sint64 p0 8388608@sint64;
  sars a1raw@sint64 d1@uint24 p1 24;
  sub w0@sint64 43@sint64 a1raw;
  sars wmask@sint64 d2@uint63 w0 63;
  and w1@sint64 wmask a1raw;
  xor a1@sint64 a1raw w1;
  mul a1m@sint64 a1 190464@sint64;
  sub a0raw@sint64 r64 a1m;
  sub q0@sint64 4190208@sint64 a0raw;
  sars qmask@sint64 d3@uint63 q0 63;
  and qadj@sint64 qmask 8380417@sint64;
  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];
  assume eqmod (qadj) (0) (8380417) && true;
  sub a0@sint64 a0raw qadj;
  cast a1u@uint64 a1;
  cast a0u@uint64 a0;
  spl a0hi@uint32 a0lo@uint32 a0u 32;
  vpc a0z@uint64 a0lo;
  shl hi@uint64 a1u 32;
  or r@uint64 hi a0z;
  spl post_r1@uint32 post_r0_u@uint32 r 32;
  cast post_r0@sint32 post_r0_u;
  vpc post_r1_64@sint64 post_r1;
  vpc post_r0_64@sint64 post_r0;
  assert true && and [post_r1_64 = a1, post_r0_64 = a0];
  assume and [post_r1_64 = a1, post_r0_64 = a0] && true;
{
  eqmod (post_r1_64 * 190464 + post_r0_64) (a) (8380417)
  &&
  and [post_r1 <u 44@uint32, (-95232)@sint32 <=s post_r0, post_r0 <=s 95232@sint32]
}

proc mldsa_decompose261888_packed (uint32 a) =
{
  true && a <u 8380417@uint32
}
  vpc r64@sint64 a;
  add t0_in@sint64 r64 127@sint64;
  sars t0@sint64 d0@uint7 t0_in 7;
  mul p0@sint64 t0 1025@sint64;
  add p1@sint64 p0 2097152@sint64;
  sars a1raw@sint64 d1@uint22 p1 22;
  and a1@sint64 a1raw 15@sint64;
  mul a1m@sint64 a1 523776@sint64;
  sub a0raw@sint64 r64 a1m;
  sub q0@sint64 4190208@sint64 a0raw;
  sars qmask@sint64 d3@uint63 q0 63;
  and qadj@sint64 qmask 8380417@sint64;
  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];
  assume eqmod (qadj) (0) (8380417) && true;
  sub a0@sint64 a0raw qadj;
  cast a1u@uint64 a1;
  cast a0u@uint64 a0;
  spl a0hi@uint32 a0lo@uint32 a0u 32;
  vpc a0z@uint64 a0lo;
  shl hi@uint64 a1u 32;
  or r@uint64 hi a0z;
  spl post_r1@uint32 post_r0_u@uint32 r 32;
  cast post_r0@sint32 post_r0_u;
  vpc post_r1_64@sint64 post_r1;
  vpc post_r0_64@sint64 post_r0;
  assert true && and [post_r1_64 = a1, post_r0_64 = a0];
  assume and [post_r1_64 = a1, post_r0_64 = a0] && true;
{
  eqmod (post_r1_64 * 523776 + post_r0_64) (a) (8380417)
  &&
  and [post_r1 <u 16@uint32, (-261888)@sint32 <=s post_r0, post_r0 <=s 261888@sint32]
}

proc mldsa_usehint95232 (uint8 h, uint32 a) =
{
  true && and [h <u 2@uint8, a <u 8380417@uint32]
}
  vpc r64@sint64 a;
  add t0_in@sint64 r64 127@sint64;
  sars t0@sint64 d0@uint7 t0_in 7;
  mul p0@sint64 t0 11275@sint64;
  add p1@sint64 p0 8388608@sint64;
  sars a1raw@sint64 d1@uint24 p1 24;
  sub w0@sint64 43@sint64 a1raw;
  sars wmask@sint64 d2@uint63 w0 63;
  and w1@sint64 wmask a1raw;
  xor a1@sint64 a1raw w1;
  mul a1m@sint64 a1 190464@sint64;
  sub a0raw@sint64 r64 a1m;
  sub q0@sint64 4190208@sint64 a0raw;
  sars qmask@sint64 d3@uint63 q0 63;
  and qadj@sint64 qmask 8380417@sint64;
  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];
  assume eqmod (qadj) (0) (8380417) && true;
  sub a0@sint64 a0raw qadj;
  sub neg_a0@sint64 0@sint64 a0;
  sars posMask@sint64 d4@uint63 neg_a0 63;
  xor notPos@sint64 posMask (-1)@sint64;
  add inc0@sint64 a1 1@sint64;
  sub incw@sint64 43@sint64 inc0;
  sars incM@sint64 d5@uint63 incw 63;
  and incx@sint64 incM inc0;
  xor inc@sint64 inc0 incx;
  sub dec0@sint64 a1 1@sint64;
  sars decM@sint64 d6@uint63 dec0 63;
  and decAdj@sint64 decM 44@sint64;
  add dec@sint64 dec0 decAdj;
  and p1v@sint64 inc posMask;
  and p2v@sint64 dec notPos;
  or adj@sint64 p1v p2v;
  vpc h64@sint64 h;
  and hBit@sint64 h64 1@sint64;
  sub hMask@sint64 0@sint64 hBit;
  xor notH@sint64 hMask (-1)@sint64;
  and r1v@sint64 adj hMask;
  and r2v@sint64 a1 notH;
  or res@sint64 r1v r2v;
  vpc r@uint32 res;
  vpc post_r64@sint64 r;
  mul post_prod@sint64 post_r64 190464@sint64;
  sub post_raw@sint64 r64 post_prod;
  sub post_hi_t@sint64 4190208@sint64 post_raw;
  sars post_hi_m@sint64 post_d_hi@uint63 post_hi_t 63;
  and post_hi_adj@sint64 post_hi_m 8380417@sint64;
  assert true && or [post_hi_adj = 0@sint64, post_hi_adj = 8380417@sint64];
  assume eqmod (post_hi_adj) (0) (8380417) && true;
  sub post_c1@sint64 post_raw post_hi_adj;
  add post_lo_t@sint64 post_c1 4190208@sint64;
  sars post_lo_m@sint64 post_d_lo@uint63 post_lo_t 63;
  and post_lo_adj@sint64 post_lo_m 8380417@sint64;
  assert true && or [post_lo_adj = 0@sint64, post_lo_adj = 8380417@sint64];
  assume eqmod (post_lo_adj) (0) (8380417) && true;
  add post_diff@sint64 post_c1 post_lo_adj;
{
  eqmod (post_r64 * 190464 + post_diff) (r64) (8380417)
  &&
  and [r <u 44@uint32, (-190465)@sint64 <=s post_diff, post_diff <=s 190465@sint64]
}

proc mldsa_usehint261888 (uint8 h, uint32 a) =
{
  true && and [h <u 2@uint8, a <u 8380417@uint32]
}
  vpc r64@sint64 a;
  add t0_in@sint64 r64 127@sint64;
  sars t0@sint64 d0@uint7 t0_in 7;
  mul p0@sint64 t0 1025@sint64;
  add p1@sint64 p0 2097152@sint64;
  sars a1raw@sint64 d1@uint22 p1 22;
  and a1@sint64 a1raw 15@sint64;
  mul a1m@sint64 a1 523776@sint64;
  sub a0raw@sint64 r64 a1m;
  sub q0@sint64 4190208@sint64 a0raw;
  sars qmask@sint64 d3@uint63 q0 63;
  and qadj@sint64 qmask 8380417@sint64;
  assert true && or [qadj = 0@sint64, qadj = 8380417@sint64];
  assume eqmod (qadj) (0) (8380417) && true;
  sub a0@sint64 a0raw qadj;
  sub neg_a0@sint64 0@sint64 a0;
  sars posMask@sint64 d4@uint63 neg_a0 63;
  xor notPos@sint64 posMask (-1)@sint64;
  add inc0@sint64 a1 1@sint64;
  and inc@sint64 inc0 15@sint64;
  sub dec0@sint64 a1 1@sint64;
  and dec@sint64 dec0 15@sint64;
  and p1v@sint64 inc posMask;
  and p2v@sint64 dec notPos;
  or adj@sint64 p1v p2v;
  vpc h64@sint64 h;
  and hBit@sint64 h64 1@sint64;
  sub hMask@sint64 0@sint64 hBit;
  xor notH@sint64 hMask (-1)@sint64;
  and r1v@sint64 adj hMask;
  and r2v@sint64 a1 notH;
  or res@sint64 r1v r2v;
  vpc r@uint32 res;
  vpc post_r64@sint64 r;
  mul post_prod@sint64 post_r64 523776@sint64;
  sub post_raw@sint64 r64 post_prod;
  sub post_hi_t@sint64 4190208@sint64 post_raw;
  sars post_hi_m@sint64 post_d_hi@uint63 post_hi_t 63;
  and post_hi_adj@sint64 post_hi_m 8380417@sint64;
  assert true && or [post_hi_adj = 0@sint64, post_hi_adj = 8380417@sint64];
  assume eqmod (post_hi_adj) (0) (8380417) && true;
  sub post_c1@sint64 post_raw post_hi_adj;
  add post_lo_t@sint64 post_c1 4190208@sint64;
  sars post_lo_m@sint64 post_d_lo@uint63 post_lo_t 63;
  and post_lo_adj@sint64 post_lo_m 8380417@sint64;
  assert true && or [post_lo_adj = 0@sint64, post_lo_adj = 8380417@sint64];
  assume eqmod (post_lo_adj) (0) (8380417) && true;
  add post_diff@sint64 post_c1 post_lo_adj;
{
  eqmod (post_r64 * 523776 + post_diff) (r64) (8380417)
  &&
  and [r <u 16@uint32, (-523777)@sint64 <=s post_diff, post_diff <=s 523777@sint64]
}
