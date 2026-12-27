(* Auto-generated from spec/lean4/Spec/{Phase2,SNTRUPNTT}.lean (Layer 0 -> Layer 3 bridge) *)

proc f3_freeze (sint16 a) =
{
  true && true
}
  vpc a32@sint32 a;
  mul prod@sint32 a32 43691@sint32;
  add s@sint32 prod 65536@sint32;
  sars qhat@sint32 discard@uint17 s 17;
  mul q3@sint32 qhat 3@sint32;
  sub diff@sint32 a32 q3;
  vpc r@sint16 diff;
{
  eqmod (r) (a) (3)
  &&
  and [
    (-1)@sint16 <=s r,
    r <=s 1@sint16
  ]
}

proc fq_freeze_4591 (sint32 a) =
{
  true
  &&
  and [
    (-33554432)@sint32 <=s a,
    a <=s 33554432@sint32
  ]
}
  vpc a64@sint64 a;
  mul prod@sint64 a64 239492840@sint64;
  add s@sint64 prod 549755813888@sint64;
  sars qhat@sint64 discard@uint40 s 40;
  mul tq@sint64 qhat 4591@sint64;
  sub diff@sint64 a64 tq;
  vpc r@sint16 diff;
{
  eqmod (r) (a) (4591)
  &&
  and [
    (-2295)@sint16 <=s r,
    r <=s 2295@sint16
  ]
}

proc fq_freeze_7177 (sint32 a) =
{
  true
  &&
  and [
    (-33554432)@sint32 <=s a,
    a <=s 33554432@sint32
  ]
}
  vpc a64@sint64 a;
  mul prod@sint64 a64 153199335@sint64;
  add s@sint64 prod 549755813888@sint64;
  sars qhat@sint64 discard@uint40 s 40;
  mul tq@sint64 qhat 7177@sint64;
  sub diff@sint64 a64 tq;
  vpc r@sint16 diff;
{
  eqmod (r) (a) (7177)
  &&
  and [
    (-3588)@sint16 <=s r,
    r <=s 3588@sint16
  ]
}

proc fq_freeze_7879 (sint32 a) =
{
  true
  &&
  and [
    (-33554432)@sint32 <=s a,
    a <=s 33554432@sint32
  ]
}
  vpc a64@sint64 a;
  mul prod@sint64 a64 139549642@sint64;
  add s@sint64 prod 549755813888@sint64;
  sars qhat@sint64 discard@uint40 s 40;
  mul tq@sint64 qhat 7879@sint64;
  sub diff@sint64 a64 tq;
  vpc r@sint16 diff;
{
  eqmod (r) (a) (7879)
  &&
  and [
    (-3939)@sint16 <=s r,
    r <=s 3939@sint16
  ]
}

proc divstep_inner (sint32 delta, sint16 g0) =
{
  true
  &&
  and [
    (-4096)@sint32 <=s delta,
    delta <=s 4096@sint32,
    (-4096)@sint16 <=s g0,
    g0 <=s 4096@sint16
  ]
}
  sub negD@sint32 0@sint32 delta;
  cast negDu@uint32 negD;
  spl dPos1@uint1 dLo0@uint31 negDu 31;
  vpc dPos@uint32 dPos1;
  vpc g32@sint32 g0;
  sub negG@sint32 0@sint32 g32;
  cast g32u@uint32 g32;
  cast negGu@uint32 negG;
  or gOr@uint32 g32u negGu;
  spl gNZ1@uint1 gLo0@uint31 gOr 31;
  vpc gNZ@uint32 gNZ1;
  and swap@uint32 dPos gNZ;
  vpc swapI@sint32 swap;
  mul twoSwap@sint32 2@sint32 swapI;
  sub sign@sint32 1@sint32 twoSwap;
  mul dsign@sint32 delta sign;
  add dNew@sint32 1@sint32 dsign;
  cast dNewU@uint32 dNew;
  spl dHi@uint16 d16@uint16 dNewU 16;
  vpc dLo@uint32 d16;
  shl sHi@uint32 swap 31;
  or res@uint32 sHi dLo;
{
  dNew = 1 + delta * (1 - 2 * swapI)
  &&
  and [
    swap <=u 1@uint32,
    (-4095)@sint32 <=s dNew,
    dNew <=s 4097@sint32
  ]
}

proc hqc_gf_mul (uint8 a, uint8 b) =
{
  true && true
}
  vpc a16@uint16 a;
  vpc b16@uint16 b;
  and bt0@uint16 b16 1@uint16;
  subb bm0@bit mk0@uint16 0@uint16 bt0;
  and p1@uint16 a16 mk0;
  shrs bsh1@uint16 bsh1_lo@uint1 b16 1;
  and bt1@uint16 bsh1 1@uint16;
  subb bm1@bit mk1@uint16 0@uint16 bt1;
  shl ash1@uint16 a16 1;
  and tm1@uint16 ash1 mk1;
  xor p2@uint16 p1 tm1;
  shrs bsh2@uint16 bsh2_lo@uint2 b16 2;
  and bt2@uint16 bsh2 1@uint16;
  subb bm2@bit mk2@uint16 0@uint16 bt2;
  shl ash2@uint16 a16 2;
  and tm2@uint16 ash2 mk2;
  xor p3@uint16 p2 tm2;
  shrs bsh3@uint16 bsh3_lo@uint3 b16 3;
  and bt3@uint16 bsh3 1@uint16;
  subb bm3@bit mk3@uint16 0@uint16 bt3;
  shl ash3@uint16 a16 3;
  and tm3@uint16 ash3 mk3;
  xor p4@uint16 p3 tm3;
  shrs bsh4@uint16 bsh4_lo@uint4 b16 4;
  and bt4@uint16 bsh4 1@uint16;
  subb bm4@bit mk4@uint16 0@uint16 bt4;
  shl ash4@uint16 a16 4;
  and tm4@uint16 ash4 mk4;
  xor p5@uint16 p4 tm4;
  shrs bsh5@uint16 bsh5_lo@uint5 b16 5;
  and bt5@uint16 bsh5 1@uint16;
  subb bm5@bit mk5@uint16 0@uint16 bt5;
  shl ash5@uint16 a16 5;
  and tm5@uint16 ash5 mk5;
  xor p6@uint16 p5 tm5;
  shrs bsh6@uint16 bsh6_lo@uint6 b16 6;
  and bt6@uint16 bsh6 1@uint16;
  subb bm6@bit mk6@uint16 0@uint16 bt6;
  shl ash6@uint16 a16 6;
  and tm6@uint16 ash6 mk6;
  xor p7@uint16 p6 tm6;
  shrs bsh7@uint16 bsh7_lo@uint7 b16 7;
  and bt7@uint16 bsh7 1@uint16;
  subb bm7@bit mk7@uint16 0@uint16 bt7;
  shl ash7@uint16 a16 7;
  and tm7@uint16 ash7 mk7;
  xor p8@uint16 p7 tm7;
  shrs hb14@uint16 hb14_lo@uint14 p8 14;
  subb br14@bit rm14@uint16 0@uint16 hb14;
  and pm14@uint16 18112@uint16 rm14;
  xor r14@uint16 p8 pm14;
  shrs hb13@uint16 hb13_lo@uint13 r14 13;
  subb br13@bit rm13@uint16 0@uint16 hb13;
  and pm13@uint16 9056@uint16 rm13;
  xor r13@uint16 r14 pm13;
  shrs hb12@uint16 hb12_lo@uint12 r13 12;
  subb br12@bit rm12@uint16 0@uint16 hb12;
  and pm12@uint16 4528@uint16 rm12;
  xor r12@uint16 r13 pm12;
  shrs hb11@uint16 hb11_lo@uint11 r12 11;
  subb br11@bit rm11@uint16 0@uint16 hb11;
  and pm11@uint16 2264@uint16 rm11;
  xor r11@uint16 r12 pm11;
  shrs hb10@uint16 hb10_lo@uint10 r11 10;
  subb br10@bit rm10@uint16 0@uint16 hb10;
  and pm10@uint16 1132@uint16 rm10;
  xor r10@uint16 r11 pm10;
  shrs hb9@uint16 hb9_lo@uint9 r10 9;
  subb br9@bit rm9@uint16 0@uint16 hb9;
  and pm9@uint16 566@uint16 rm9;
  xor r9@uint16 r10 pm9;
  shrs hb8@uint16 hb8_lo@uint8 r9 8;
  subb br8@bit rm8@uint16 0@uint16 hb8;
  and pm8@uint16 283@uint16 rm8;
  xor r8@uint16 r9 pm8;
  spl rHi@uint8 res@uint8 r8 8;
{
  true
  &&
  and [
    rHi = 0@uint8,
    r8 <u 256@uint16
  ]
}

proc hqc_barrett_17669 (uint32 x) =
{
  true
  &&
  x <u 16777216@uint32
}
  vpc x64@uint64 x;
  mul prod@uint64 x64 62228288@uint64;
  spl qh@uint24 discard@uint40 prod 40;
  vpc qh64@uint64 qh;
  mul qn@uint64 qh64 17669@uint64;
  sub r64@uint64 x64 qn;
  vpc r32@uint32 r64;
  subb b@bit diff@uint32 r32 17669@uint32;
  cmov red@uint32 b r32 diff;
  assert true && or [and [b = 0@bit, 17669@uint32 <=u r32, red = r32 - 17669@uint32], and [b = 1@bit, r32 <u 17669@uint32, red = r32]];
  assume eqmod (red) (r32) (17669) && true;
  vpc r@uint16 red;
{
  eqmod (r) (x) (17669)
  &&
  r <u 17669@uint16
}

proc hqc_barrett_35851 (uint32 x) =
{
  true
  &&
  x <u 16777216@uint32
}
  vpc x64@uint64 x;
  mul prod@uint64 x64 30668924@uint64;
  spl qh@uint24 discard@uint40 prod 40;
  vpc qh64@uint64 qh;
  mul qn@uint64 qh64 35851@uint64;
  sub r64@uint64 x64 qn;
  vpc r32@uint32 r64;
  subb b@bit diff@uint32 r32 35851@uint32;
  cmov red@uint32 b r32 diff;
  assert true && or [and [b = 0@bit, 35851@uint32 <=u r32, red = r32 - 35851@uint32], and [b = 1@bit, r32 <u 35851@uint32, red = r32]];
  assume eqmod (red) (r32) (35851) && true;
  vpc r@uint16 red;
{
  eqmod (r) (x) (35851)
  &&
  r <u 35851@uint16
}

proc hqc_barrett_57637 (uint32 x) =
{
  true
  &&
  x <u 16777216@uint32
}
  vpc x64@uint64 x;
  mul prod@uint64 x64 19076489@uint64;
  spl qh@uint24 discard@uint40 prod 40;
  vpc qh64@uint64 qh;
  mul qn@uint64 qh64 57637@uint64;
  sub r64@uint64 x64 qn;
  vpc r32@uint32 r64;
  subb b@bit diff@uint32 r32 57637@uint32;
  cmov red@uint32 b r32 diff;
  assert true && or [and [b = 0@bit, 57637@uint32 <=u r32, red = r32 - 57637@uint32], and [b = 1@bit, r32 <u 57637@uint32, red = r32]];
  assume eqmod (red) (r32) (57637) && true;
  vpc r@uint16 red;
{
  eqmod (r) (x) (57637)
  &&
  r <u 57637@uint16
}

proc hqc_rm_hadamard_step (sint16 a, sint16 b) =
{
  true
  &&
  and [
    (-16383)@sint16 <=s a,
    a <=s 16383@sint16,
    (-16383)@sint16 <=s b,
    b <=s 16383@sint16
  ]
}
  add s@sint16 a b;
  sub d@sint16 a b;
{
  and [s = a + b, d = a - b]
  &&
  and [
    (-32766)@sint16 <=s s,
    s <=s 32766@sint16,
    (-32766)@sint16 <=s d,
    d <=s 32766@sint16
  ]
}

proc hqc_ct_dup_check_step (uint32 cand, uint32 existing, uint32 found) =
{
  true
  &&
  and [
    cand <u 65536@uint32,
    existing <u 65536@uint32,
    found <=u 1@uint32
  ]
}
  xor diff@uint32 cand existing;
  subb b0@bit negDiff@uint32 0@uint32 diff;
  or orVal@uint32 diff negDiff;
  spl nz1@uint1 nzLo@uint31 orVal 31;
  vpc nz@uint32 nz1;
  xor isEq@uint32 1@uint32 nz;
  or res@uint32 found isEq;
{
  true
  &&
  and [
    res <=u 1@uint32,
    or [
      and [found = 1@uint32, res = 1@uint32],
      and [cand = existing, res = 1@uint32],
      and [found = 0@uint32, 1@uint32 <=u diff, res = 0@uint32]
    ]
  ]
}

proc frodo_mac_4x8_lane (uint16 acc, uint16 a0, uint16 b0, uint16 a1, uint16 b1, uint16 a2, uint16 b2, uint16 a3, uint16 b3) =
{
  true && true
}
  mull h0@uint16 p0@uint16 a0 b0;
  adds c0@bit s0@uint16 acc p0;
  mull h1@uint16 p1@uint16 a1 b1;
  adds c1@bit s1@uint16 s0 p1;
  mull h2@uint16 p2@uint16 a2 b2;
  adds c2@bit s2@uint16 s1 p2;
  mull h3@uint16 p3@uint16 a3 b3;
  adds c3@bit s3@uint16 s2 p3;
{
  eqmod (s3) (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) (65536)
  &&
  true
}

proc x448_carry_step (uint64 lo, uint64 hi, uint64 carryIn) =
{
  true
  &&
  and [
    hi <u 36028797018963968@uint64,
    carryIn <u 4611686018427387904@uint64
  ]
}
  adds cBit@bit sumLo@uint64 lo carryIn;
  and ab@uint64 lo carryIn;
  or aob@uint64 lo carryIn;
  not ns@uint64 sumLo;
  and cMid@uint64 aob ns;
  or cOr@uint64 ab cMid;
  spl c64_1@uint1 c64_lo@uint63 cOr 63;
  vpc c64@uint64 c64_1;
  vpc cBit64@uint64 cBit;
  assert true && c64 = cBit64;
  assume c64 = cBit64 && true;
  add sumHi@uint64 hi c64;
  spl loSh8@uint8 lo56@uint56 sumLo 56;
  vpc loSh@uint64 loSh8;
  vpc lo56_64@uint64 lo56;
  shl hiSh@uint64 sumHi 8;
  or carryOut@uint64 loSh hiSh;
  assert true && carryOut = loSh + hiSh;
  assume carryOut = loSh + hiSh && true;
{
  lo56_64 + carryOut * 72057594037927936 = lo + hi * 18446744073709551616 + carryIn
  &&
  and [
    lo56_64 <u 72057594037927936@uint64,
    sumHi <=u 36028797018963968@uint64
  ]
}

proc sntrup_fq_reduce64_4591 (sint64 v) =
{
  true
  &&
  and [
    (-38000000000)@sint64 <=s v,
    v <=s 38000000000@sint64
  ]
}
  mul prod1@sint64 v 239492840@sint64;
  add s1@sint64 prod1 549755813888@sint64;
  sars qh1@sint64 discard1@uint40 s1 40;
  mul tq1@sint64 qh1 4591@sint64;
  sub v1@sint64 v tq1;
  rcut and [(-2319)@sint64 <=s v1, v1 <=s 2319@sint64];
  mul prod2@sint64 v1 239492840@sint64;
  add s2@sint64 prod2 549755813888@sint64;
  sars qh2@sint64 discard2@uint40 s2 40;
  mul tq2@sint64 qh2 4591@sint64;
  sub v2@sint64 v1 tq2;
  vpc r@sint16 v2;
{
  eqmod (r) (v) (4591)
  &&
  and [
    (-2295)@sint16 <=s r,
    r <=s 2295@sint16
  ]
}

proc sntrup_fq_reduce64_7177 (sint64 v) =
{
  true
  &&
  and [
    (-55000000000)@sint64 <=s v,
    v <=s 55000000000@sint64
  ]
}
  mul prod1@sint64 v 153199335@sint64;
  add s1@sint64 prod1 549755813888@sint64;
  sars qh1@sint64 discard1@uint40 s1 40;
  mul tq1@sint64 qh1 7177@sint64;
  sub v1@sint64 v tq1;
  rcut and [(-3613)@sint64 <=s v1, v1 <=s 3613@sint64];
  mul prod2@sint64 v1 153199335@sint64;
  add s2@sint64 prod2 549755813888@sint64;
  sars qh2@sint64 discard2@uint40 s2 40;
  mul tq2@sint64 qh2 7177@sint64;
  sub v2@sint64 v1 tq2;
  vpc r@sint16 v2;
{
  eqmod (r) (v) (7177)
  &&
  and [
    (-3588)@sint16 <=s r,
    r <=s 3588@sint16
  ]
}

proc sntrup_fq_reduce64_7879 (sint64 v) =
{
  true
  &&
  and [
    (-60000000000)@sint64 <=s v,
    v <=s 60000000000@sint64
  ]
}
  mul prod1@sint64 v 139549642@sint64;
  add s1@sint64 prod1 549755813888@sint64;
  sars qh1@sint64 discard1@uint40 s1 40;
  mul tq1@sint64 qh1 7879@sint64;
  sub v1@sint64 v tq1;
  rcut and [(-4024)@sint64 <=s v1, v1 <=s 4024@sint64];
  mul prod2@sint64 v1 139549642@sint64;
  add s2@sint64 prod2 549755813888@sint64;
  sars qh2@sint64 discard2@uint40 s2 40;
  mul tq2@sint64 qh2 7879@sint64;
  sub v2@sint64 v1 tq2;
  vpc r@sint16 v2;
{
  eqmod (r) (v) (7879)
  &&
  and [
    (-3939)@sint16 <=s r,
    r <=s 3939@sint16
  ]
}

proc sntrup_ntt_mont_mul (uint64 a, uint64 b) =
{
  true
  &&
  and [
    a <u 9223371882235953154@uint64,
    b <u 9223371882235953154@uint64
  ]
}
  mull hi@uint64 lo@uint64 a b;
  rcut hi <u 4611685941117976577@uint64;
  mull mh@uint64 m@uint64 lo 13835058132591575041@uint64;
  mull mHi@uint64 mLo@uint64 m 4611685941117976577@uint64;
  assert true && mLo = lo;
  assume mLo = lo && true;
  rcut and [hi <u 4611685941117976577@uint64, mHi <u 4611685941117976577@uint64];
  subb br@bit diff@uint64 hi mHi;
  adds cy@bit res@uint64 diff 4611685941117976577@uint64;
  assert true && br = cy;
  assume br = cy && true;
{
  eqmod (res * 18446744073709551616) (a * b) (4611685941117976577)
  &&
  and [
    1@uint64 <=u res,
    res <u 9223371882235953154@uint64
  ]
}

proc sntrup_ntt_mont_mul_4p_p (uint64 a, uint64 b) =
{
  true
  &&
  and [
    a <u 18446743764471906308@uint64,
    b <u 4611685941117976577@uint64
  ]
}
  mull hi@uint64 lo@uint64 a b;
  rcut hi <u 4611685941117976577@uint64;
  mull mh@uint64 m@uint64 lo 13835058132591575041@uint64;
  mull mHi@uint64 mLo@uint64 m 4611685941117976577@uint64;
  assert true && mLo = lo;
  assume mLo = lo && true;
  rcut and [hi <u 4611685941117976577@uint64, mHi <u 4611685941117976577@uint64];
  subb br@bit diff@uint64 hi mHi;
  adds cy@bit res@uint64 diff 4611685941117976577@uint64;
  assert true && br = cy;
  assume br = cy && true;
{
  eqmod (res * 18446744073709551616) (a * b) (4611685941117976577)
  &&
  and [
    1@uint64 <=u res,
    res <u 9223371882235953154@uint64
  ]
}

proc sntrup_ntt_reduce2p (uint64 s) =
{
  true
  &&
  s <u 18446743764471906308@uint64
}
  subb b@bit d@uint64 s 9223371882235953154@uint64;
  spl sign1@uint1 dLo@uint63 d 63;
  vpc sign@uint64 sign1;
  subb bm@bit mask@uint64 0@uint64 sign;
  and adj@uint64 9223371882235953154@uint64 mask;
  adds cy@bit res@uint64 d adj;
  assert true && and [b = cy, or [adj = 0@uint64, adj = 9223371882235953154@uint64]];
  assume b = cy && true;
  assume eqmod (adj) (0) (4611685941117976577) && true;
{
  eqmod (res) (s) (4611685941117976577)
  &&
  res <u 9223371882235953154@uint64
}

proc sntrup_ntt_sub2p (uint64 u, uint64 v) =
{
  true
  &&
  and [
    u <u 9223371882235953154@uint64,
    v <u 9223371882235953154@uint64
  ]
}
  subb b@bit d@uint64 u v;
  spl sign1@uint1 dLo@uint63 d 63;
  vpc sign@uint64 sign1;
  subb bm@bit mask@uint64 0@uint64 sign;
  and adj@uint64 9223371882235953154@uint64 mask;
  adds cy@bit res@uint64 d adj;
  assert true && and [b = cy, or [adj = 0@uint64, adj = 9223371882235953154@uint64]];
  assume b = cy && true;
  assume eqmod (adj) (0) (4611685941117976577) && true;
{
  eqmod (res) (u - v) (4611685941117976577)
  &&
  res <u 9223371882235953154@uint64
}

proc sntrup_ntt_canon (uint64 v) =
{
  true
  &&
  v <u 9223371882235953154@uint64
}
  subb b@bit d@uint64 v 4611685941117976577@uint64;
  spl sign1@uint1 dLo@uint63 d 63;
  vpc sign@uint64 sign1;
  subb bm@bit mask@uint64 0@uint64 sign;
  and adj@uint64 4611685941117976577@uint64 mask;
  adds cy@bit res@uint64 d adj;
  assert true && and [b = cy, or [adj = 0@uint64, adj = 4611685941117976577@uint64]];
  assume b = cy && true;
  assume eqmod (adj) (0) (4611685941117976577) && true;
{
  eqmod (res) (v) (4611685941117976577)
  &&
  res <u 4611685941117976577@uint64
}

proc sntrup_ntt_from_i16 (sint16 v) =
{
  true && true
}
  vpc v32@sint32 v;
  sars sign@sint32 slo@uint31 v32 31;
  xor xv@sint32 v32 sign;
  sub abs32@sint32 xv sign;
  vpc abs@uint64 abs32;
  and sbit32@sint32 sign 1@sint32;
  vpc sbit@uint64 sbit32;
  subb bm@bit mask@uint64 0@uint64 sbit;
  not nmask@uint64 mask;
  and pPos@uint64 abs nmask;
  sub pNegVal@uint64 4611685941117976577@uint64 abs;
  and pNeg@uint64 pNegVal mask;
  or res@uint64 pPos pNeg;
  vpc v64@sint64 v;
  add vPlusP@sint64 v64 4611685941117976577@sint64;
  vpc resS@sint64 res;
  assert true && or [and [0@sint64 <=s v64, resS = v64], and [v64 <s 0@sint64, resS = vPlusP]];
  assume eqmod (resS) (v64) (4611685941117976577) && true;
{
  eqmod (res) (v) (4611685941117976577)
  &&
  res <u 4611685941117976577@uint64
}

proc sntrup_ntt_to_i64 (uint64 x) =
{
  true
  &&
  x <u 9223371882235953154@uint64
}
  subb b0@bit d@uint64 x 4611685941117976577@uint64;
  spl s0_1@uint1 dLo@uint63 d 63;
  vpc s0@uint64 s0_1;
  subb bm0@bit cm@uint64 0@uint64 s0;
  and adj0@uint64 4611685941117976577@uint64 cm;
  adds cy0@bit xc@uint64 d adj0;
  assert true && and [b0 = cy0, or [adj0 = 0@uint64, adj0 = 4611685941117976577@uint64]];
  assume b0 = cy0 && true;
  assume eqmod (adj0) (0) (4611685941117976577) && true;
  subb b1@bit t@uint64 xc 2305842970558988289@uint64;
  spl t1@uint1 tLo@uint63 t 63;
  vpc tHi@uint64 t1;
  xor isNeg@uint64 1@uint64 tHi;
  subb bm1@bit mask@uint64 0@uint64 isNeg;
  and adj1@uint64 4611685941117976577@uint64 mask;
  vpc xcS@sint64 xc;
  vpc adj1S@sint64 adj1;
  assert true && or [adj1S = 0@sint64, adj1S = 4611685941117976577@sint64];
  assume eqmod (adj1S) (0) (4611685941117976577) && true;
  sub res@sint64 xcS adj1S;
{
  eqmod (res) (x) (4611685941117976577)
  &&
  and [
    (-2305842970558988288)@sint64 <=s res,
    res <=s 2305842970558988288@sint64
  ]
}

proc sntrup_r3_lincomb_pos (uint64 gp, uint64 gmRaw, uint64 fp, uint64 fmRaw, uint64 fp0, uint64 fm0Raw, uint64 gp0, uint64 gm0Raw) =
{
  true && true
}
  not ngp@uint64 gp;
  and gm@uint64 gmRaw ngp;
  not nfp@uint64 fp;
  and fm@uint64 fmRaw nfp;
  not nfp0@uint64 fp0;
  and fm0@uint64 fm0Raw nfp0;
  not ngp0@uint64 gp0;
  and gm0@uint64 gm0Raw ngp0;
  and ap0@uint64 gp fp0;
  and ap1@uint64 gm fm0;
  or ap@uint64 ap0 ap1;
  and am0@uint64 gm fp0;
  and am1@uint64 gp fm0;
  or am@uint64 am0 am1;
  and bp0@uint64 fp gm0;
  and bp1@uint64 fm gp0;
  or bp@uint64 bp0 bp1;
  and bm0@uint64 fm gm0;
  and bm1@uint64 fp gp0;
  or bm@uint64 bm0 bm1;
  xor s0@uint64 ap bp;
  xor s1@uint64 am bm;
  not ns1@uint64 s1;
  and t0@uint64 s0 ns1;
  and t1@uint64 am bm;
  or res@uint64 t0 t1;
  not ns0@uint64 s0;
  and n0@uint64 s1 ns0;
  and n1@uint64 ap bp;
  or other@uint64 n0 n1;
  and disj@uint64 res other;
  spl posHi@uint63 posB@uint1 res 1;
  spl negHi@uint63 negB@uint1 other 1;
  and aDisj@uint64 ap am;
  and bDisj@uint64 bp bm;
  spl gpHi@uint63 gpB@uint1 gp 1;
  spl gmHi@uint63 gmB@uint1 gm 1;
  spl fpHi@uint63 fpB@uint1 fp 1;
  spl fmHi@uint63 fmB@uint1 fm 1;
  spl fp0Hi@uint63 fp0B@uint1 fp0 1;
  spl fm0Hi@uint63 fm0B@uint1 fm0 1;
  spl gp0Hi@uint63 gp0B@uint1 gp0 1;
  spl gm0Hi@uint63 gm0B@uint1 gm0 1;
  vpc gpI@sint8 gpB;
  vpc gmI@sint8 gmB;
  vpc fpI@sint8 fpB;
  vpc fmI@sint8 fmB;
  vpc fp0I@sint8 fp0B;
  vpc fm0I@sint8 fm0B;
  vpc gp0I@sint8 gp0B;
  vpc gm0I@sint8 gm0B;
  vpc posI@sint8 posB;
  vpc negI@sint8 negB;
  sub gVal@sint8 gpI gmI;
  sub fVal@sint8 fpI fmI;
  sub f0Val@sint8 fp0I fm0I;
  sub g0Val@sint8 gp0I gm0I;
  mul pGF0@sint8 gVal f0Val;
  mul pFG0@sint8 fVal g0Val;
  sub wantGF3@sint8 pGF0 pFG0;
  sub gotGF3@sint8 posI negI;
  add wantPlus3@sint8 wantGF3 3@sint8;
  sub wantMinus3@sint8 wantGF3 3@sint8;
  assert true && or [gotGF3 = wantGF3, gotGF3 = wantPlus3, gotGF3 = wantMinus3];
  assume eqmod (gotGF3) (wantGF3) (3) && true;
{
  eqmod (gotGF3) (wantGF3) (3)
  &&
  and [
    aDisj = 0@uint64,
    bDisj = 0@uint64,
    disj = 0@uint64,
    (-1)@sint8 <=s gotGF3,
    gotGF3 <=s 1@sint8
  ]
}

proc sntrup_r3_lincomb_neg (uint64 gp, uint64 gmRaw, uint64 fp, uint64 fmRaw, uint64 fp0, uint64 fm0Raw, uint64 gp0, uint64 gm0Raw) =
{
  true && true
}
  not ngp@uint64 gp;
  and gm@uint64 gmRaw ngp;
  not nfp@uint64 fp;
  and fm@uint64 fmRaw nfp;
  not nfp0@uint64 fp0;
  and fm0@uint64 fm0Raw nfp0;
  not ngp0@uint64 gp0;
  and gm0@uint64 gm0Raw ngp0;
  and ap0@uint64 gp fp0;
  and ap1@uint64 gm fm0;
  or ap@uint64 ap0 ap1;
  and am0@uint64 gm fp0;
  and am1@uint64 gp fm0;
  or am@uint64 am0 am1;
  and bp0@uint64 fp gm0;
  and bp1@uint64 fm gp0;
  or bp@uint64 bp0 bp1;
  and bm0@uint64 fm gm0;
  and bm1@uint64 fp gp0;
  or bm@uint64 bm0 bm1;
  xor s0@uint64 ap bp;
  xor s1@uint64 am bm;
  not ns1@uint64 s1;
  and t0@uint64 s0 ns1;
  and t1@uint64 am bm;
  or other@uint64 t0 t1;
  not ns0@uint64 s0;
  and n0@uint64 s1 ns0;
  and n1@uint64 ap bp;
  or res@uint64 n0 n1;
  and disj@uint64 other res;
  spl posHi@uint63 posB@uint1 other 1;
  spl negHi@uint63 negB@uint1 res 1;
  and aDisj@uint64 ap am;
  and bDisj@uint64 bp bm;
  spl gpHi@uint63 gpB@uint1 gp 1;
  spl gmHi@uint63 gmB@uint1 gm 1;
  spl fpHi@uint63 fpB@uint1 fp 1;
  spl fmHi@uint63 fmB@uint1 fm 1;
  spl fp0Hi@uint63 fp0B@uint1 fp0 1;
  spl fm0Hi@uint63 fm0B@uint1 fm0 1;
  spl gp0Hi@uint63 gp0B@uint1 gp0 1;
  spl gm0Hi@uint63 gm0B@uint1 gm0 1;
  vpc gpI@sint8 gpB;
  vpc gmI@sint8 gmB;
  vpc fpI@sint8 fpB;
  vpc fmI@sint8 fmB;
  vpc fp0I@sint8 fp0B;
  vpc fm0I@sint8 fm0B;
  vpc gp0I@sint8 gp0B;
  vpc gm0I@sint8 gm0B;
  vpc posI@sint8 posB;
  vpc negI@sint8 negB;
  sub gVal@sint8 gpI gmI;
  sub fVal@sint8 fpI fmI;
  sub f0Val@sint8 fp0I fm0I;
  sub g0Val@sint8 gp0I gm0I;
  mul pGF0@sint8 gVal f0Val;
  mul pFG0@sint8 fVal g0Val;
  sub wantGF3@sint8 pGF0 pFG0;
  sub gotGF3@sint8 posI negI;
  add wantPlus3@sint8 wantGF3 3@sint8;
  sub wantMinus3@sint8 wantGF3 3@sint8;
  assert true && or [gotGF3 = wantGF3, gotGF3 = wantPlus3, gotGF3 = wantMinus3];
  assume eqmod (gotGF3) (wantGF3) (3) && true;
{
  eqmod (gotGF3) (wantGF3) (3)
  &&
  and [
    aDisj = 0@uint64,
    bDisj = 0@uint64,
    disj = 0@uint64,
    (-1)@sint8 <=s gotGF3,
    gotGF3 <=s 1@sint8
  ]
}
