; Auto-generated from spec/lean4/Spec/ExportSIMD.lean (Layer 0 -> Layer 3 SMT-ASM bridge)
; Source: spec/lean4/Spec/AEAD.lean (Spec.AEAD.aesRoundUF, Spec.AEAD.aegisUpdateUF)
; abi aesRoundAsm out:8:ptr:16:rw st:16:ptr:16:ro rk:24:ptr:16:ro
; abi aegisUpdateAsm s:8:ptr:96:rw m:16:ptr:16:ro
(declare-fun AESCore ((_ BitVec 128)) (_ BitVec 128))

(define-fun spec_aes_round ((st (_ BitVec 128)) (rk (_ BitVec 128))) (_ BitVec 128)
  (bvxor (AESCore st) rk))

(define-fun spec_aegis_update_ok
  ((s0 (_ BitVec 128)) (s1 (_ BitVec 128)) (s2 (_ BitVec 128))
   (s3 (_ BitVec 128)) (s4 (_ BitVec 128)) (s5 (_ BitVec 128))
   (m0 (_ BitVec 128))
   (o0 (_ BitVec 128)) (o1 (_ BitVec 128)) (o2 (_ BitVec 128))
   (o3 (_ BitVec 128)) (o4 (_ BitVec 128)) (o5 (_ BitVec 128))) Bool
  (and
    (= o0 (spec_aes_round s5 (bvxor s0 m0)))
    (= o1 (spec_aes_round s0 s1))
    (= o2 (spec_aes_round s1 s2))
    (= o3 (spec_aes_round s2 s3))
    (= o4 (spec_aes_round s3 s4))
    (= o5 (spec_aes_round s4 s5))))
