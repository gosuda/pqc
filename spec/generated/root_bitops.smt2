; Auto-generated from spec/lean4/Spec/ExportBitopsRoot.lean (Layer 0 -> Layer 2 bridge)
(define-fun spec_subtle_is_zero_u8 ((v (_ BitVec 8))) (_ BitVec 8)
  (ite (= v #x00) #x01 #x00))

(define-fun spec_subtle_is_nonzero_u8 ((v (_ BitVec 8))) (_ BitVec 8)
  (ite (= v #x00) #x00 #x01))

(define-fun spec_subtle_is_nonzero_u32 ((v (_ BitVec 32))) (_ BitVec 8)
  (ite (= v #x00000000) #x00 #x01))

(define-fun spec_subtle_is_nonzero_u64 ((v (_ BitVec 64))) (_ BitVec 8)
  (ite (= v #x0000000000000000) #x00 #x01))

(define-fun spec_subtle_select_mask_u8 ((cond (_ BitVec 8))) (_ BitVec 8)
  (ite (= cond #x00) #x00 #xff))

(define-fun spec_subtle_select_mask_u16 ((cond (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) #x0000 #xffff))

(define-fun spec_subtle_select_mask_u32 ((cond (_ BitVec 32))) (_ BitVec 32)
  (ite (= cond #x00000000) #x00000000 #xffffffff))

(define-fun spec_subtle_select_u8 ((cond (_ BitVec 8)) (a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)
  (ite (= cond #x00) b a))

(define-fun spec_subtle_select_u16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) b a))

(define-fun spec_subtle_select_i16 ((cond (_ BitVec 16)) (a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= cond #x0000) b a))

(define-fun spec_subtle_select_i32 ((cond (_ BitVec 32)) (a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32)
  (ite (= cond #x00000000) b a))

(define-fun spec_subtle_eq_mask_u8 ((a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8)
  (ite (= a b) #xff #x00))

(define-fun spec_subtle_eq_mask_u16 ((a (_ BitVec 16)) (b (_ BitVec 16))) (_ BitVec 16)
  (ite (= a b) #xffff #x0000))

(define-fun spec_subtle_to_i16 ((u (_ BitVec 16))) (_ BitVec 16)
  u)

(define-fun spec_subtle_to_i8 ((u (_ BitVec 8))) (_ BitVec 8)
  u)

(define-fun spec_mlkem_extract_bit ((b (_ BitVec 8)) (j (_ BitVec 8))) (_ BitVec 8)
  (bvand (bvlshr b j) #x01))

(define-fun spec_mlkem_unpack4_pair_packed ((b (_ BitVec 8))) (_ BitVec 16)
  (bvor ((_ zero_extend 8) (bvand b #x0f))
        (bvshl ((_ zero_extend 8) (bvlshr b #x04)) #x0008)))

(define-fun spec_mlkem_unpack10_pair_lo ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)
  (let ((c0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x000003ff))
        (c1 (bvand (bvor (bvlshr ((_ zero_extend 24) b1) #x00000002) (bvshl ((_ zero_extend 24) b2) #x00000006)) #x000003ff)))
    (bvor c0 (bvshl c1 #x00000010))))

(define-fun spec_mlkem_unpack10_pair_hi ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)
  (let ((c2 (bvand (bvor (bvlshr ((_ zero_extend 24) b2) #x00000004) (bvshl ((_ zero_extend 24) b3) #x00000004)) #x000003ff))
        (c3 (bvand (bvor (bvlshr ((_ zero_extend 24) b3) #x00000006) (bvshl ((_ zero_extend 24) b4) #x00000002)) #x000003ff)))
    (bvor c2 (bvshl c3 #x00000010))))

(define-fun spec_mlkem_unpack11_pair0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)
  (let ((c0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x000007ff))
        (c1 (bvand (bvor (bvlshr ((_ zero_extend 24) b1) #x00000003) (bvshl ((_ zero_extend 24) b2) #x00000005)) #x000007ff)))
    (bvor c0 (bvshl c1 #x00000010))))

(define-fun spec_mlkem_unpack11_pair1 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8)) (b5 (_ BitVec 8))) (_ BitVec 32)
  (let ((c2 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b2) #x00000006) (bvshl ((_ zero_extend 24) b3) #x00000002)) (bvshl ((_ zero_extend 24) b4) #x0000000a)) #x000007ff))
        (c3 (bvand (bvor (bvlshr ((_ zero_extend 24) b4) #x00000001) (bvshl ((_ zero_extend 24) b5) #x00000007)) #x000007ff)))
    (bvor c2 (bvshl c3 #x00000010))))

(define-fun spec_mlkem_unpack11_pair2 ((b5 (_ BitVec 8)) (b6 (_ BitVec 8)) (b7 (_ BitVec 8)) (b8 (_ BitVec 8))) (_ BitVec 32)
  (let ((c4 (bvand (bvor (bvlshr ((_ zero_extend 24) b5) #x00000004) (bvshl ((_ zero_extend 24) b6) #x00000004)) #x000007ff))
        (c5 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b6) #x00000007) (bvshl ((_ zero_extend 24) b7) #x00000001)) (bvshl ((_ zero_extend 24) b8) #x00000009)) #x000007ff)))
    (bvor c4 (bvshl c5 #x00000010))))

(define-fun spec_mlkem_unpack11_pair3 ((b8 (_ BitVec 8)) (b9 (_ BitVec 8)) (b10 (_ BitVec 8))) (_ BitVec 32)
  (let ((c6 (bvand (bvor (bvlshr ((_ zero_extend 24) b8) #x00000002) (bvshl ((_ zero_extend 24) b9) #x00000006)) #x000007ff))
        (c7 (bvand (bvor (bvlshr ((_ zero_extend 24) b9) #x00000005) (bvshl ((_ zero_extend 24) b10) #x00000003)) #x000007ff)))
    (bvor c6 (bvshl c7 #x00000010))))

(define-fun spec_mlkem_unpack5_pair0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8))) (_ BitVec 16)
  (let ((c0 ((_ zero_extend 8) (bvand b0 #x1f)))
        (c1 (bvand (bvor (bvlshr ((_ zero_extend 8) b0) #x0005) (bvshl ((_ zero_extend 8) b1) #x0003)) #x001f)))
    (bvor c0 (bvshl c1 #x0008))))

(define-fun spec_mlkem_unpack5_pair1 ((b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 16)
  (let ((c2 ((_ zero_extend 8) (bvand (bvlshr b1 #x02) #x1f)))
        (c3 (bvand (bvor (bvlshr ((_ zero_extend 8) b1) #x0007) (bvshl ((_ zero_extend 8) b2) #x0001)) #x001f)))
    (bvor c2 (bvshl c3 #x0008))))

(define-fun spec_mlkem_unpack5_pair2 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8))) (_ BitVec 16)
  (let ((c4 (bvand (bvor (bvlshr ((_ zero_extend 8) b2) #x0004) (bvshl ((_ zero_extend 8) b3) #x0004)) #x001f))
        (c5 ((_ zero_extend 8) (bvand (bvlshr b3 #x01) #x1f))))
    (bvor c4 (bvshl c5 #x0008))))

(define-fun spec_mlkem_unpack5_pair3 ((b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 16)
  (let ((c6 (bvand (bvor (bvlshr ((_ zero_extend 8) b3) #x0006) (bvshl ((_ zero_extend 8) b4) #x0002)) #x001f))
        (c7 ((_ zero_extend 8) (bvlshr b4 #x03))))
    (bvor c6 (bvshl c7 #x0008))))

(define-fun spec_mldsa_low_bit_u64 ((x (_ BitVec 64))) (_ BitVec 64)
  (bvand x #x0000000000000001))

(define-fun spec_mldsa_unpack_nibbles_packed ((b (_ BitVec 8))) (_ BitVec 16)
  (bvor ((_ zero_extend 8) (bvand b #x0f))
        (bvshl ((_ zero_extend 8) (bvlshr b #x04)) #x0008)))

(define-fun spec_mldsa_unpack_t1_pair_lo ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)
  (let ((c0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x000003ff))
        (c1 (bvand (bvor (bvlshr ((_ zero_extend 24) b1) #x00000002) (bvshl ((_ zero_extend 24) b2) #x00000006)) #x000003ff)))
    (bvor c0 (bvshl c1 #x00000010))))

(define-fun spec_mldsa_unpack_t1_pair_hi ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)
  (let ((c2 (bvand (bvor (bvlshr ((_ zero_extend 24) b2) #x00000004) (bvshl ((_ zero_extend 24) b3) #x00000004)) #x000003ff))
        (c3 (bvand (bvor (bvlshr ((_ zero_extend 24) b3) #x00000006) (bvshl ((_ zero_extend 24) b4) #x00000002)) #x000003ff)))
    (bvor c2 (bvshl c3 #x00000010))))

(define-fun spec_mldsa_unpack13_pair0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8)) (b3 (_ BitVec 8))) (_ BitVec 32)
  (let ((t0 (bvand (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) #x00001fff))
        (t1 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b1) #x00000005) (bvshl ((_ zero_extend 24) b2) #x00000003)) (bvshl ((_ zero_extend 24) b3) #x0000000b)) #x00001fff)))
    (bvor t0 (bvshl t1 #x00000010))))

(define-fun spec_mldsa_unpack13_pair1 ((b3 (_ BitVec 8)) (b4 (_ BitVec 8)) (b5 (_ BitVec 8)) (b6 (_ BitVec 8))) (_ BitVec 32)
  (let ((t2 (bvand (bvor (bvlshr ((_ zero_extend 24) b3) #x00000002) (bvshl ((_ zero_extend 24) b4) #x00000006)) #x00001fff))
        (t3 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b4) #x00000007) (bvshl ((_ zero_extend 24) b5) #x00000001)) (bvshl ((_ zero_extend 24) b6) #x00000009)) #x00001fff)))
    (bvor t2 (bvshl t3 #x00000010))))

(define-fun spec_mldsa_unpack13_pair2 ((b6 (_ BitVec 8)) (b7 (_ BitVec 8)) (b8 (_ BitVec 8)) (b9 (_ BitVec 8))) (_ BitVec 32)
  (let ((t4 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b6) #x00000004) (bvshl ((_ zero_extend 24) b7) #x00000004)) (bvshl ((_ zero_extend 24) b8) #x0000000c)) #x00001fff))
        (t5 (bvand (bvor (bvlshr ((_ zero_extend 24) b8) #x00000001) (bvshl ((_ zero_extend 24) b9) #x00000007)) #x00001fff)))
    (bvor t4 (bvshl t5 #x00000010))))

(define-fun spec_mldsa_unpack13_pair3 ((b9 (_ BitVec 8)) (b10 (_ BitVec 8)) (b11 (_ BitVec 8)) (b12 (_ BitVec 8))) (_ BitVec 32)
  (let ((t6 (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b9) #x00000006) (bvshl ((_ zero_extend 24) b10) #x00000002)) (bvshl ((_ zero_extend 24) b11) #x0000000a)) #x00001fff))
        (t7 (bvand (bvor (bvlshr ((_ zero_extend 24) b11) #x00000003) (bvshl ((_ zero_extend 24) b12) #x00000005)) #x00001fff)))
    (bvor t6 (bvshl t7 #x00000010))))

(define-fun spec_mldsa_unpack_eta2_pair0 ((b0 (_ BitVec 8))) (_ BitVec 16)
  (let ((t0 ((_ zero_extend 8) (bvand b0 #x07)))
        (t1 ((_ zero_extend 8) (bvand (bvlshr b0 #x03) #x07))))
    (bvor t0 (bvshl t1 #x0008))))

(define-fun spec_mldsa_unpack_eta2_pair1 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8))) (_ BitVec 16)
  (let ((t2 (bvand (bvor (bvlshr ((_ zero_extend 8) b0) #x0006) (bvshl ((_ zero_extend 8) b1) #x0002)) #x0007))
        (t3 ((_ zero_extend 8) (bvand (bvlshr b1 #x01) #x07))))
    (bvor t2 (bvshl t3 #x0008))))

(define-fun spec_mldsa_unpack_eta2_pair2 ((b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 16)
  (let ((t4 ((_ zero_extend 8) (bvand (bvlshr b1 #x04) #x07)))
        (t5 (bvand (bvor (bvlshr ((_ zero_extend 8) b1) #x0007) (bvshl ((_ zero_extend 8) b2) #x0001)) #x0007)))
    (bvor t4 (bvshl t5 #x0008))))

(define-fun spec_mldsa_unpack_eta2_pair3 ((b2 (_ BitVec 8))) (_ BitVec 16)
  (let ((t6 ((_ zero_extend 8) (bvand (bvlshr b2 #x02) #x07)))
        (t7 ((_ zero_extend 8) (bvand (bvlshr b2 #x05) #x07))))
    (bvor t6 (bvshl t7 #x0008))))

(define-fun spec_mldsa_unpack_z18_lane0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)
  (bvand (bvor (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) (bvshl ((_ zero_extend 24) b2) #x00000010)) #x0003ffff))

(define-fun spec_mldsa_unpack_z18_lane1 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)
  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b2) #x00000002) (bvshl ((_ zero_extend 24) b3) #x00000006)) (bvshl ((_ zero_extend 24) b4) #x0000000e)) #x0003ffff))

(define-fun spec_mldsa_unpack_z18_lane2 ((b4 (_ BitVec 8)) (b5 (_ BitVec 8)) (b6 (_ BitVec 8))) (_ BitVec 32)
  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b4) #x00000004) (bvshl ((_ zero_extend 24) b5) #x00000004)) (bvshl ((_ zero_extend 24) b6) #x0000000c)) #x0003ffff))

(define-fun spec_mldsa_unpack_z18_lane3 ((b6 (_ BitVec 8)) (b7 (_ BitVec 8)) (b8 (_ BitVec 8))) (_ BitVec 32)
  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b6) #x00000006) (bvshl ((_ zero_extend 24) b7) #x00000002)) (bvshl ((_ zero_extend 24) b8) #x0000000a)) #x0003ffff))

(define-fun spec_mldsa_unpack_z20_lane0 ((b0 (_ BitVec 8)) (b1 (_ BitVec 8)) (b2 (_ BitVec 8))) (_ BitVec 32)
  (bvand (bvor (bvor ((_ zero_extend 24) b0) (bvshl ((_ zero_extend 24) b1) #x00000008)) (bvshl ((_ zero_extend 24) b2) #x00000010)) #x000fffff))

(define-fun spec_mldsa_unpack_z20_lane1 ((b2 (_ BitVec 8)) (b3 (_ BitVec 8)) (b4 (_ BitVec 8))) (_ BitVec 32)
  (bvand (bvor (bvor (bvlshr ((_ zero_extend 24) b2) #x00000004) (bvshl ((_ zero_extend 24) b3) #x00000004)) (bvshl ((_ zero_extend 24) b4) #x0000000c)) #x000fffff))
