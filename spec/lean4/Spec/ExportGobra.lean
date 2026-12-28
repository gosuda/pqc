import Spec.Scalar

namespace Spec.ExportGobra

-- Mechanical Gobra kernel stub exporter (Layer 0 -> Layer 1 bridge; never hand-edit generated stubs).
def scalarGobraStubs : String :=
  "// Auto-generated from spec/lean4/Spec/Scalar.lean (Layer 0 -> Layer 1 bridge)\n" ++
  "// Do not edit by hand; validated against Layer 2 pqctv and Layer 3 CryptoLine.\n" ++
  "package kernels\n\n" ++
  "requires -109084672 <= a && a < 109084672\n" ++
  "ensures  -3329 < r && r < 3329\n" ++
  "decreases\n" ++
  "pure func MontgomeryReduce(a int32) (r int16)\n\n" ++
  "ensures -1664 <= r && r <= 1664\n" ++
  "decreases\n" ++
  "pure func BarrettReduce(a int16) (r int16)\n\n" ++
  "ensures 0 <= r && r < 3329\n" ++
  "decreases\n" ++
  "pure func MLKEMCanonicalize(a int16) (r uint16)\n\n" ++
  "requires 0 <= t0 && t0 < 3329 && 0 <= t1 && t1 < 3329\n" ++
  "ensures  0 <= r && r < 16777216\n" ++
  "decreases\n" ++
  "pure func MLKEMPack12Pair(t0, t1 uint16) (r uint32)\n\n" ++
  "requires 0 <= x && x < 3329\n" ++
  "ensures  0 <= r && r < 2\n" ++
  "decreases\n" ++
  "pure func Compress1(x uint16) (r uint8)\n\n" ++
  "requires 0 <= y && y < 2\n" ++
  "ensures  r == 0 || r == 1665\n" ++
  "decreases\n" ++
  "pure func Decompress1(y uint8) (r uint16)\n\n" ++
  "requires 0 <= x && x < 3329\n" ++
  "ensures  0 <= r && r < 16\n" ++
  "decreases\n" ++
  "pure func Compress4(x uint16) (r uint8)\n\n" ++
  "requires 0 <= y && y < 16\n" ++
  "ensures  0 <= r && r < 3329\n" ++
  "decreases\n" ++
  "pure func Decompress4(y uint8) (r uint16)\n\n" ++
  "requires 0 <= x && x < 3329\n" ++
  "ensures  0 <= r && r < 32\n" ++
  "decreases\n" ++
  "pure func Compress5(x uint16) (r uint8)\n\n" ++
  "requires 0 <= y && y < 32\n" ++
  "ensures  0 <= r && r < 3329\n" ++
  "decreases\n" ++
  "pure func Decompress5(y uint8) (r uint16)\n\n" ++
  "requires 0 <= x && x < 3329\n" ++
  "ensures  0 <= r && r < 1024\n" ++
  "decreases\n" ++
  "pure func Compress10(x uint16) (r uint16)\n\n" ++
  "requires 0 <= y && y < 1024\n" ++
  "ensures  0 <= r && r < 3329\n" ++
  "decreases\n" ++
  "pure func Decompress10(y uint16) (r uint16)\n\n" ++
  "requires 0 <= x && x < 3329\n" ++
  "ensures  0 <= r && r < 2048\n" ++
  "decreases\n" ++
  "pure func Compress11(x uint16) (r uint16)\n\n" ++
  "requires 0 <= y && y < 2048\n" ++
  "ensures  0 <= r && r < 3329\n" ++
  "decreases\n" ++
  "pure func Decompress11(y uint16) (r uint16)\n\n" ++
  "requires acc(f) && forall i int :: 0 <= i && i < 256 ==> -3329 < f[i] && f[i] < 3329\n" ++
  "ensures  acc(f) && forall i int :: 0 <= i && i < 256 ==> -1664 <= f[i] && f[i] <= 1664\n" ++
  "func MLKEMNTT(f *[256]int16)\n\n" ++
  "requires acc(f) && forall i int :: 0 <= i && i < 256 ==> -16383 <= f[i] && f[i] <= 16383\n" ++
  "ensures  acc(f) && forall i int :: 0 <= i && i < 256 ==> -3329 < f[i] && f[i] < 3329\n" ++
  "func MLKEMINTT(f *[256]int16)\n\n" ++
  "requires acc(dst) && acc(a, 1/32) && acc(b, 1/32)\n" ++
  "requires forall i int :: 0 <= i && i < 256 ==> -16383 <= dst[i] && dst[i] <= 16383\n" ++
  "requires forall i int :: 0 <= i && i < 256 ==> -4095 <= a[i] && a[i] <= 4095 && -3329 < b[i] && b[i] < 3329\n" ++
  "ensures  acc(dst) && acc(a, 1/32) && acc(b, 1/32)\n" ++
  "ensures  forall i int :: 0 <= i && i < 256 ==> -1664 <= dst[i] && dst[i] <= 1664\n" ++
  "func MLKEMBaseMulAccum(dst, a, b *[256]int16)\n\n" ++
  "requires acc(f)\n" ++
  "ensures  acc(f) && forall i int :: 0 <= i && i < 256 ==> -3329 < f[i] && f[i] < 3329\n" ++
  "func MLKEMToMont(f *[256]int16)\n\n" ++
  "requires acc(dst) && acc(a, 1/32)\n" ++
  "ensures  acc(dst) && acc(a, 1/32)\n" ++
  "func MLKEMPolyEncode12(dst *[384]byte, a *[256]int16)\n\n" ++
  "requires acc(dst) && acc(src, 1/32)\n" ++
  "ensures  acc(dst) && acc(src, 1/32) && (ok == 0 || ok == 1)\n" ++
  "ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 4096\n" ++
  "ensures  ok == 1 ==> forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329\n" ++
  "func MLKEMPolyDecode12(dst *[256]int16, src *[384]byte) (ok uint8)\n\n" ++
  "requires -17996808470921216 <= a && a < 17996808470921216\n" ++
  "ensures  -8380417 < r && r < 8380417\n" ++
  "decreases\n" ++
  "pure func MLDSAMontgomeryReduce(a int64) (r int32)\n\n" ++
  "requires a <= 2143289343\n" ++
  "ensures  -6283009 <= r && r <= 6283008\n" ++
  "decreases\n" ++
  "pure func MLDSAReduce32(a int32) (r int32)\n\n" ++
  "requires a <= 2143289343\n" ++
  "ensures  0 <= r && r < 8380417\n" ++
  "decreases\n" ++
  "pure func MLDSAFreeze(a int32) (r uint32)\n\n" ++
  "requires 0 <= a && a < 8380417\n" ++
  "ensures  0 <= a1 && a1 < 1024 && -4095 <= a0 && a0 <= 4096\n" ++
  "func MLDSAPower2Round(a uint32) (a1 uint32, a0 int32)\n\n" ++
  "requires 0 <= r && r < 8380417\n" ++
  "ensures  0 <= r1 && r1 < 44 && -95232 <= r0 && r0 <= 95232 && (r1 == 0 || -95232 < r0)\n" ++
  "func MLDSADecompose95232(r uint32) (r1 uint32, r0 int32)\n\n" ++
  "requires 0 <= r && r < 8380417\n" ++
  "ensures  0 <= r1 && r1 < 16 && -261888 <= r0 && r0 <= 261888 && (r1 == 0 || -261888 < r0)\n" ++
  "func MLDSADecompose261888(r uint32) (r1 uint32, r0 int32)\n\n" ++
  "requires 0 <= hint && hint <= 1 && 0 <= r && r < 8380417\n" ++
  "ensures  0 <= res && res < 44\n" ++
  "decreases\n" ++
  "pure func MLDSAUseHint95232(hint uint8, r uint32) (res uint32)\n\n" ++
  "requires 0 <= hint && hint <= 1 && 0 <= r && r < 8380417\n" ++
  "ensures  0 <= res && res < 16\n" ++
  "decreases\n" ++
  "pure func MLDSAUseHint261888(hint uint8, r uint32) (res uint32)\n\n" ++
  "requires acc(f) && forall i int :: 0 <= i && i < 256 ==> -8380417 < f[i] && f[i] < 8380417\n" ++
  "ensures  acc(f) && forall i int :: 0 <= i && i < 256 ==> -75423753 <= f[i] && f[i] <= 75423753\n" ++
  "func MLDSANTT(f *[256]int32)\n\n" ++
  "requires acc(f) && forall i int :: 0 <= i && i < 256 ==> -6283009 <= f[i] && f[i] <= 6283009\n" ++
  "ensures  acc(f) && forall i int :: 0 <= i && i < 256 ==> -8380417 < f[i] && f[i] < 8380417\n" ++
  "func MLDSAINTT(f *[256]int32)\n\n" ++
  "requires acc(dst) && acc(a, 1/32) && acc(b, 1/32)\n" ++
  "requires forall i int :: 0 <= i && i < 256 ==> -2139095040 <= dst[i] && dst[i] <= 2139095040\n" ++
  "requires forall i int :: 0 <= i && i < 256 ==> -75423753 <= a[i] && a[i] <= 75423753 && -75423753 <= b[i] && b[i] <= 75423753\n" ++
  "ensures  acc(dst) && acc(a, 1/32) && acc(b, 1/32)\n" ++
  "ensures  forall i int :: 0 <= i && i < 256 ==> old(dst[i]) - 8380417 < dst[i] && dst[i] < old(dst[i]) + 8380417\n" ++
  "func MLDSAPointwiseMontAccum(dst, a, b *[256]int32)\n\n" ++
  "requires hi < 36028797018963968 && carryIn < 4611686018427387904\n" ++
  "decreases\n" ++
  "pure func X448CarryStep(lo, hi, carryIn uint64) (r uint64)\n\n" ++
  "ensures 0 <= r && r <= 252 && int(r) % 4 == 0\n" ++
  "decreases\n" ++
  "pure func X448ClampLow(b0 uint8) (r uint8)\n\n" ++
  "ensures 128 <= r && r <= 255\n" ++
  "decreases\n" ++
  "pure func X448ClampHigh(b55 uint8) (r uint8)\n\n" ++
  "requires acc(dst) && acc(src) && dst != src\n" ++
  "ensures  acc(dst) && acc(src)\n" ++
  "func GF2XorBlock8(dst, src *[8]uint64)\n"

end Spec.ExportGobra
