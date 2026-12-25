import Spec.Scalar

namespace Spec.ExportGobra

-- Mechanical Gobra kernel stub exporter (Layer 0 -> Layer 1 bridge; never hand-edit generated stubs).
def scalarGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/Scalar.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv and Layer 3 CryptoLine.\n" ++
  "package kernels\n\n" ++
  "// requires -109084672 <= a && a < 109084672\n" ++
  "// ensures  -3329 < r && r < 3329\n" ++
  "pure func MontgomeryReduce(a int32) (r int16)\n\n" ++
  "// ensures -1664 <= r && r <= 1664\n" ++
  "pure func BarrettReduce(a int16) (r int16)\n\n" ++
  "// requires 0 <= x && x < 3329\n" ++
  "// ensures  0 <= r && r < 16\n" ++
  "pure func Compress4(x uint16) (r uint8)\n\n" ++
  "// requires acc(dst) && acc(src) && dst != src\n" ++
  "// ensures  acc(dst) && acc(src)\n" ++
  "func GF2XorBlock8(dst, src *[8]uint64)\n"

end Spec.ExportGobra
