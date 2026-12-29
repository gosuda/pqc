import Lake
open Lake DSL

package «pqc_spec» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Spec» where
  roots := #[`Spec.Scalar, `Spec.MLKEM, `Spec.MLDSA, `Spec.Phase2, `Spec.SliceAlias, `Spec.X448, `Spec.Ed448, `Spec.Decaf448, `Spec.WireV2, `Spec.AEAD, `Spec.McEliece, `Spec.SNTRUPNTT, `Spec.Keccak, `Spec.RepresentationIndependence, `Spec.ProbabilisticCT, `Spec.ExportSMT, `Spec.ExportCL, `Spec.ExportGobra, `Spec.ExportPhase2, `Spec.ExportPhase3, `Spec.ExportSIMD, `Spec.ExportBitopsRoot]

@[default_target]
lean_lib «GoModel» where
  roots := #[`Spec.GoModel.Runtime, `Spec.GoModel.StdCrypto, `Spec.GoModel]

lean_exe «export_artifacts» where
  root := `Spec.Main

lean_exe «verify_go_models» where
  root := `Spec.VerifyGoModels
