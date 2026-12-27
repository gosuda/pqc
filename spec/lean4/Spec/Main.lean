import Spec.MLKEM
import Spec.MLDSA
import Spec.Phase2
import Spec.SliceAlias
import Spec.X448
import Spec.Ed448
import Spec.AEAD
import Spec.McEliece
import Spec.SNTRUPNTT
import Spec.ExportSMT
import Spec.ExportCL
import Spec.ExportGobra
import Spec.ExportPhase2
import Spec.ExportPhase3

def checkExports : Bool :=
  Spec.ExportSMT.checkBoundarySamples &&
  Spec.ExportPhase2.checkPhase2BoundarySamples &&
  Spec.ExportPhase3.checkPhase3BoundarySamples &&
  Spec.ExportSMT.checkExportConsistency Spec.ExportCL.scalarCryptoLine Spec.ExportGobra.scalarGobraStubs &&
  Spec.ExportPhase2.checkPhase2ExportConsistency Spec.ExportPhase2.phase2ScalarCryptoLine Spec.ExportPhase2.phase2GobraStubs &&
  Spec.ExportPhase3.checkPhase3ExportConsistency

def writeOutputs : IO Unit :=
  Bind.bind (IO.FS.writeFile "../generated/scalar_mvp.smt2" Spec.ExportSMT.scalarSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/scalar_mvp.cl" Spec.ExportCL.scalarCryptoLine) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/internal/kernels/scalar.gobra" Spec.ExportGobra.scalarGobraStubs) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/phase2_scalar.smt2" Spec.ExportPhase2.phase2ScalarSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/phase2_scalar.cl" Spec.ExportPhase2.phase2ScalarCryptoLine) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/conservative/internal/kernels/scalar.gobra" Spec.ExportPhase2.phase2GobraStubs) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/phase3_scalar.smt2" Spec.ExportPhase3.phase3ScalarSMTLib) (fun _ =>
  IO.println "exported Phase 1, Phase 2, and Phase 3 SMT, CryptoLine, and Gobra artifacts")))))))

def main : IO Unit :=
  if checkExports then
    writeOutputs
  else
    throw (IO.userError "Lean 4 boundary sample or artifact consistency check failed")
