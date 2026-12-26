import Spec.MLKEM
import Spec.MLDSA
import Spec.ExportSMT
import Spec.ExportCL
import Spec.ExportGobra

def checkExports : Bool :=
  Spec.ExportSMT.checkBoundarySamples &&
  Spec.ExportSMT.checkExportConsistency Spec.ExportCL.scalarCryptoLine Spec.ExportGobra.scalarGobraStubs

def writeOutputs : IO Unit :=
  Bind.bind (IO.FS.writeFile "../generated/scalar_mvp.smt2" Spec.ExportSMT.scalarSMTLib) (fun _ =>
  Bind.bind (IO.FS.writeFile "../generated/scalar_mvp.cl" Spec.ExportCL.scalarCryptoLine) (fun _ =>
  Bind.bind (IO.FS.writeFile "../../verify/gobra/stubs/internal/kernels/scalar.gobra" Spec.ExportGobra.scalarGobraStubs) (fun _ =>
  IO.println "exported scalar_mvp.smt2, scalar_mvp.cl, and scalar.gobra")))

def main : IO Unit :=
  if checkExports then
    writeOutputs
  else
    throw (IO.userError "Lean 4 boundary sample or artifact consistency check failed")
