import Lake
open Lake DSL

package «pqc_spec» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Spec» where
  roots := #[`Spec.Scalar, `Spec.MLKEM, `Spec.MLDSA, `Spec.SLHDSA, `Spec.SubtleExt, `Spec.Phase2, `Spec.SliceAlias, `Spec.X448, `Spec.Ed448, `Spec.Decaf448, `Spec.WireV3, `Spec.AEAD, `Spec.AESGCMSIV, `Spec.HybridKEM, `Spec.HybridSign, `Spec.HPKE, `Spec.BoxProtocols, `Spec.McEliece, `Spec.SNTRUPNTT, `Spec.StatefulHBS, `Spec.ExpSigs, `Spec.Keccak, `Spec.RepresentationIndependence, `Spec.ProbabilisticCT, `Spec.ExportSMT, `Spec.ExportCL, `Spec.ExportGobra, `Spec.ExportPhase2, `Spec.ExportPhase3, `Spec.ExportSIMD, `Spec.ExportBitopsRoot]

@[default_target]
lean_lib «GoModel» where
  roots := #[`Spec.GoModel.Runtime, `Spec.GoModel.StdCrypto, `Spec.GoModel]

@[default_target]
lean_lib «Refinement» where
  roots := #[`Spec.Refinement.RootKEMSign, `Spec.Refinement.RootCurveAEAD,
             `Spec.Refinement.RootProtocols, `Spec.Refinement.Conservative, `Spec.Refinement.ExpSigs,
             `Spec.Refinement.WireTranslation, `Spec.Refinement.StreamHistory, `Spec.Refinement.CascadeHistory]

lean_exe «export_artifacts» where
  root := `Spec.Main

lean_exe «verify_go_models» where
  root := `Spec.VerifyGoModels
