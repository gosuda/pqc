import Spec.Scalar

namespace Spec.ExportCL

-- Mechanical CryptoLine specification exporter for Layer 3 algebraic leaves.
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
  "}\n"

end Spec.ExportCL
