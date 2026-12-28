; Auto-generated from spec/lean4/Spec/ExportBitopsExp.lean (Layer 0 -> Layer 2 bridge)
(define-fun spec_exp_subtle_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)
  (ite (= v #x00) #x01 #x00))

(define-fun spec_exp_subtle_is_nonzero_u8 ((v (_ BitVec 8))) (_ BitVec 8)
  (ite (= v #x00) #x00 #x01))

(define-fun spec_exp_subtle_is_nonzero_u32 ((v (_ BitVec 32))) (_ BitVec 8)
  (ite (= v #x00000000) #x00 #x01))

(define-fun spec_exp_subtle_select_mask_u8 ((cond (_ BitVec 8))) (_ BitVec 8)
  (ite (= cond #x00) #x00 #xff))

(define-fun spec_exp_subtle_select_mask_u16 ((cond (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) #x0000 #xffff))

(define-fun spec_exp_subtle_select_mask_u32 ((cond (_ BitVec 32))) (_ BitVec 32)
  (ite (= cond #x00000000) #x00000000 #xffffffff))

(define-fun spec_exp_subtle_select_u8 ((cond (_ BitVec 8)) (a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)
  (ite (= cond #x00) b a))

(define-fun spec_exp_subtle_select_u16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) b a))

(define-fun spec_exp_subtle_select_i16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) b a))

(define-fun spec_exp_subtle_select_i32 ((cond (_ BitVec 32)) (a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
  (ite (= cond #x00000000) b a))

(define-fun spec_exp_subtle_eq_mask_u8 ((a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)
  (ite (= a b) #xff #x00))

(define-fun spec_exp_subtle_eq_mask_u16 ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= a b) #xffff #x0000))
