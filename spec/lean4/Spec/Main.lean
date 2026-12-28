import Spec.MLKEM
import Spec.MLDSA
import Spec.Phase2
import Spec.SliceAlias
import Spec.X448
import Spec.Ed448
import Spec.AEAD
import Spec.McEliece
import Spec.SNTRUPNTT
import Spec.Keccak
import Spec.RepresentationIndependence
import Spec.ExportSMT
import Spec.ExportCL
import Spec.ExportGobra
import Spec.ExportPhase2
import Spec.ExportPhase3
import Spec.ExportSIMD
import Spec.ExportBitopsRoot

def checkExports : Bool :=
  Spec.ExportSMT.checkBoundarySamples &&
  Spec.ExportPhase2.checkPhase2BoundarySamples &&
  Spec.ExportPhase3.checkPhase3BoundarySamples &&
  Spec.ExportSMT.checkExportConsistency Spec.ExportCL.scalarCryptoLine Spec.ExportGobra.scalarGobraStubs &&
  Spec.ExportPhase2.checkPhase2ExportConsistency Spec.ExportPhase2.phase2ScalarCryptoLine Spec.ExportPhase2.phase2GobraStubs &&
  Spec.ExportPhase3.checkPhase3ExportConsistency &&
  Spec.ExportSIMD.checkSIMDExportConsistency &&
  Spec.ExportBitopsRoot.checkBitopsRootBoundarySamples &&
  Spec.ExportBitopsRoot.checkBitopsRootExportConsistency

def writeOutputs : IO Unit :=
  Bind.bind (IO.FS.writeFile "../generated/scalar_mvp.smt2" Spec.ExportSMT.scalarSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/scalar_mvp.cl" Spec.ExportCL.scalarCryptoLine) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/internal/kernels/scalar.gobra" Spec.ExportGobra.scalarGobraStubs) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/phase2_scalar.smt2" Spec.ExportPhase2.phase2ScalarSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/phase2_scalar.cl" Spec.ExportPhase2.phase2ScalarCryptoLine) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/conservative/internal/kernels/scalar.gobra" Spec.ExportPhase2.phase2GobraStubs) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/phase3_scalar.smt2" Spec.ExportPhase3.phase3ScalarSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/simd_contracts.json" Spec.ExportSIMD.simdContractsJSON) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/aegis_asm.smt2" Spec.ExportSIMD.aegisAsmSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/keccak_rc.smt2" Spec.ExportSIMD.keccakRCSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/root_bitops.smt2" Spec.ExportBitopsRoot.rootBitopsSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/internal/subtleext/scalar_leaves.gobra" Spec.ExportBitopsRoot.subtleextScalarGobraStubs) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/kem/mlkem/bitpack_leaves.gobra" Spec.ExportBitopsRoot.mlkemBitpackGobraStubs) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/sign/mldsa/pack_leaves.gobra" Spec.ExportBitopsRoot.mldsaPackGobraStubs) (fun _ =>
  IO.println "exported Phase 1, Phase 2, Phase 3, SIMD/ASM, and Root Bitops SMT, CryptoLine, JSON, and Gobra artifacts"))))))))))))))

def main : IO Unit :=
  if checkExports then
    writeOutputs
  else
    throw (IO.userError "Lean 4 boundary sample or artifact consistency check failed")
