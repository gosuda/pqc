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
