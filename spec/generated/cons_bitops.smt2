; Auto-generated from spec/lean4/Spec/ExportBitopsCons.lean (Layer 0 -> Layer 2 bridge)
(define-fun spec_cons_subtle_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)
  (ite (= v #x00) #x01 #x00))

(define-fun spec_cons_subtle_is_nonzero_u32 ((v (_ BitVec 32))) (_ BitVec 8)
  (ite (= v #x00000000) #x00 #x01))

(define-fun spec_cons_subtle_is_nonzero_u64 ((v (_ BitVec 64))) (_ BitVec 8)
  (ite (= v #x0000000000000000) #x00 #x01))

(define-fun spec_cons_subtle_select_mask_u8 ((cond (_ BitVec 8))) (_ BitVec 8)
  (ite (= cond #x00) #x00 #xff))

(define-fun spec_cons_subtle_select_mask_u16 ((cond (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) #x0000 #xffff))

(define-fun spec_cons_subtle_select_mask_u32 ((cond (_ BitVec 32))) (_ BitVec 32)
  (ite (= cond #x00000000) #x00000000 #xffffffff))

(define-fun spec_cons_subtle_select_i16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) b a))

(define-fun spec_cons_subtle_select_i32 ((cond (_ BitVec 32)) (a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
  (ite (= cond #x00000000) b a))

(define-fun spec_cons_subtle_to_i16 ((u (_ BitVec 16))) (_ BitVec 16)
  u)

(define-fun spec_cons_subtle_to_i8 ((u (_ BitVec 8))) (_ BitVec 8)
  u)
