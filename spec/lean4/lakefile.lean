import Lake
open Lake DSL

package «pqc_spec» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Spec» where
  roots := #[`Spec.Scalar, `Spec.MLKEM, `Spec.MLDSA, `Spec.Phase2, `Spec.SliceAlias, `Spec.ExportSMT, `Spec.ExportCL, `Spec.ExportGobra, `Spec.ExportPhase2]

lean_exe «export_artifacts» where
  root := `Spec.Main
