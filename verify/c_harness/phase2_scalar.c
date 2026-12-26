#include <stdint.h>

/* Reference C23 scalar kernels for Phase 2 conservative single-step pqctv C_LLVM
 * equivalence and UBSan differential testing (compiled with -std=c23 -O0 -Xclang -disable-O0-optnone). */

int16_t p2_c_f3_freeze(int16_t a) {
    int32_t a32 = (int32_t)a;
    int32_t qhat = (a32 * 43691 + 65536) >> 17;
    return (int16_t)(a32 - qhat * 3);
}

int16_t p2_c_fq_freeze_4591(int32_t a) {
    int64_t a64 = (int64_t)a;
    int64_t qhat = (a64 * 239492840LL + (1LL << 39)) >> 40;
    return (int16_t)(a64 - qhat * 4591LL);
}

int16_t p2_c_fq_freeze_7177(int32_t a) {
    int64_t a64 = (int64_t)a;
    int64_t qhat = (a64 * 153199335LL + (1LL << 39)) >> 40;
    return (int16_t)(a64 - qhat * 7177LL);
}

int16_t p2_c_fq_freeze_7879(int32_t a) {
    int64_t a64 = (int64_t)a;
    int64_t qhat = (a64 * 139549642LL + (1LL << 39)) >> 40;
    return (int16_t)(a64 - qhat * 7879LL);
}

uint32_t p2_c_divstep_inner(int32_t delta, int16_t g0) {
    uint32_t dPos = ((uint32_t)(0 - delta)) >> 31;
    int32_t g32 = (int32_t)g0;
    uint32_t gNZ = (((uint32_t)g32) | ((uint32_t)(0 - g32))) >> 31;
    uint32_t swap = dPos & gNZ;
    int32_t sign = 1 - 2 * (int32_t)swap;
    int32_t dNew = 1 + delta * sign;
    uint32_t dLo = (uint32_t)(uint16_t)dNew;
    return (swap << 31) | dLo;
}

uint8_t p2_c_hqc_gf_mul(uint8_t a, uint8_t b) {
    uint16_t a16 = (uint16_t)a;
    uint16_t b16 = (uint16_t)b;
    uint16_t poly = 0x011dU;
    uint16_t p = (uint16_t)(a16 & (uint16_t)(0U - (b16 & 1U)));
    p ^= (uint16_t)((a16 << 1) & (uint16_t)(0U - ((b16 >> 1) & 1U)));
    p ^= (uint16_t)((a16 << 2) & (uint16_t)(0U - ((b16 >> 2) & 1U)));
    p ^= (uint16_t)((a16 << 3) & (uint16_t)(0U - ((b16 >> 3) & 1U)));
    p ^= (uint16_t)((a16 << 4) & (uint16_t)(0U - ((b16 >> 4) & 1U)));
    p ^= (uint16_t)((a16 << 5) & (uint16_t)(0U - ((b16 >> 5) & 1U)));
    p ^= (uint16_t)((a16 << 6) & (uint16_t)(0U - ((b16 >> 6) & 1U)));
    p ^= (uint16_t)((a16 << 7) & (uint16_t)(0U - ((b16 >> 7) & 1U)));
    p ^= (uint16_t)((poly << 6) & (uint16_t)(0U - (p >> 14)));
    p ^= (uint16_t)((poly << 5) & (uint16_t)(0U - (p >> 13)));
    p ^= (uint16_t)((poly << 4) & (uint16_t)(0U - (p >> 12)));
    p ^= (uint16_t)((poly << 3) & (uint16_t)(0U - (p >> 11)));
    p ^= (uint16_t)((poly << 2) & (uint16_t)(0U - (p >> 10)));
    p ^= (uint16_t)((poly << 1) & (uint16_t)(0U - (p >> 9)));
    p ^= (uint16_t)(poly & (uint16_t)(0U - (p >> 8)));
    return (uint8_t)p;
}

uint16_t p2_c_hqc_barrett_17669(uint32_t x) {
    uint64_t x64 = (uint64_t)x;
    uint64_t qh = (x64 * 62228288ULL) >> 40;
    uint32_t r32 = (uint32_t)(x64 - qh * 17669ULL);
    uint32_t diff = r32 - 17669U;
    uint32_t mask = 0U - (diff >> 31);
    return (uint16_t)(diff + (17669U & mask));
}

uint16_t p2_c_hqc_barrett_35851(uint32_t x) {
    uint64_t x64 = (uint64_t)x;
    uint64_t qh = (x64 * 30668924ULL) >> 40;
    uint32_t r32 = (uint32_t)(x64 - qh * 35851ULL);
    uint32_t diff = r32 - 35851U;
    uint32_t mask = 0U - (diff >> 31);
    return (uint16_t)(diff + (35851U & mask));
}

uint16_t p2_c_hqc_barrett_57637(uint32_t x) {
    uint64_t x64 = (uint64_t)x;
    uint64_t qh = (x64 * 19076489ULL) >> 40;
    uint32_t r32 = (uint32_t)(x64 - qh * 57637ULL);
    uint32_t diff = r32 - 57637U;
    uint32_t mask = 0U - (diff >> 31);
    return (uint16_t)(diff + (57637U & mask));
}

uint32_t p2_c_hqc_rm_hadamard_step(int16_t a, int16_t b) {
    int16_t s = (int16_t)(a + b);
    int16_t d = (int16_t)(a - b);
    return (((uint32_t)(uint16_t)s) << 16) | (uint32_t)(uint16_t)d;
}

uint32_t p2_c_hqc_ct_dup_check_step(uint32_t cand, uint32_t existing, uint32_t found) {
    uint32_t diff = cand ^ existing;
    uint32_t nz = (diff | (0U - diff)) >> 31;
    uint32_t eq = 1U ^ nz;
    return found | eq;
}

uint16_t p2_c_frodo_mac_4x8_lane(
    uint16_t acc,
    uint16_t a0, uint16_t b0,
    uint16_t a1, uint16_t b1,
    uint16_t a2, uint16_t b2,
    uint16_t a3, uint16_t b3
) {
    uint32_t s = (uint32_t)acc;
    s += (uint32_t)a0 * (uint32_t)b0;
    s += (uint32_t)a1 * (uint32_t)b1;
    s += (uint32_t)a2 * (uint32_t)b2;
    s += (uint32_t)a3 * (uint32_t)b3;
    return (uint16_t)s;
}

uint64_t p2_c_x448_carry_step(uint64_t lo, uint64_t hi, uint64_t carryIn) {
    uint64_t sumLo = lo + carryIn;
    uint64_t c64 = ((lo & carryIn) | ((lo | carryIn) & ~sumLo)) >> 63;
    uint64_t sumHi = hi + c64;
    return (sumLo >> 56) | (sumHi << 8);
}

void p2_c_gf2_xor_block8(uint64_t dst[8], const uint64_t src[8]) {
    dst[0] ^= src[0];
    dst[1] ^= src[1];
    dst[2] ^= src[2];
    dst[3] ^= src[3];
    dst[4] ^= src[4];
    dst[5] ^= src[5];
    dst[6] ^= src[6];
    dst[7] ^= src[7];
}
