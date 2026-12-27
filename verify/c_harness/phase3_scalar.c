#include <stdint.h>

/* Reference C23 scalar kernels for Phase 3 primitive expansion pqctv C_LLVM
 * equivalence and UBSan differential testing (compiled with -std=c23 -O0 -Xclang -disable-O0-optnone). */

uint64_t p3_c_x448_cswap_limb(uint64_t a, uint64_t b, uint64_t swap) {
    uint64_t mask = 0ULL - (swap & 1ULL);
    return a ^ ((a ^ b) & mask);
}

uint8_t p3_c_x448_clamp_low(uint8_t b0) {
    return (uint8_t)(b0 & 0xFCU);
}

uint8_t p3_c_x448_clamp_high(uint8_t b55) {
    return (uint8_t)(b55 | 0x80U);
}

uint64_t p3_c_ed448_fe_cmov_limb(uint64_t dst, uint64_t src, uint64_t cond) {
    uint64_t mask = 0ULL - (cond & 1ULL);
    return (src & mask) | (dst & ~mask);
}

uint64_t p3_c_ed448_window_select_mask(uint8_t nibble, uint8_t idx) {
    uint64_t diff = (uint64_t)nibble ^ (uint64_t)idx;
    uint64_t nz = (diff | (0ULL - diff)) >> 63;
    uint64_t eq = 1ULL ^ nz;
    return 0ULL - eq;
}

uint8_t p3_c_aegis_xtime(uint8_t b) {
    uint32_t b32 = (uint32_t)b;
    uint32_t mask = 0U - (b32 >> 7);
    return (uint8_t)(((b32 << 1) ^ (0x1BU & mask)) & 0xFFU);
}

uint64_t p3_c_polyval_mul_step_lo(uint64_t zlo, uint64_t zhi, uint64_t alo, uint64_t ahi, uint64_t bit) {
    uint64_t bitMask = 0ULL - (bit & 1ULL);
    uint64_t tlo = zlo ^ (alo & bitMask);
    uint64_t thi = zhi ^ (ahi & bitMask);
    return (tlo >> 1) | (thi << 63);
}

uint64_t p3_c_polyval_mul_step_hi(uint64_t zlo, uint64_t zhi, uint64_t alo, uint64_t ahi, uint64_t bit) {
    uint64_t bitMask = 0ULL - (bit & 1ULL);
    uint64_t tlo = zlo ^ (alo & bitMask);
    uint64_t thi = zhi ^ (ahi & bitMask);
    uint64_t redMask = 0ULL - (tlo & 1ULL);
    return (thi >> 1) ^ (0xE100000000000000ULL & redMask);
}

uint16_t p3_c_mceliece_gf_mul12(uint16_t a, uint16_t b) {
    uint32_t a32 = (uint32_t)a;
    uint32_t b32 = (uint32_t)b;
    uint32_t poly = 0x1009U;
    uint32_t p = a32 & (0U - (b32 & 1U));
    p ^= (a32 << 1) & (0U - ((b32 >> 1) & 1U));
    p ^= (a32 << 2) & (0U - ((b32 >> 2) & 1U));
    p ^= (a32 << 3) & (0U - ((b32 >> 3) & 1U));
    p ^= (a32 << 4) & (0U - ((b32 >> 4) & 1U));
    p ^= (a32 << 5) & (0U - ((b32 >> 5) & 1U));
    p ^= (a32 << 6) & (0U - ((b32 >> 6) & 1U));
    p ^= (a32 << 7) & (0U - ((b32 >> 7) & 1U));
    p ^= (a32 << 8) & (0U - ((b32 >> 8) & 1U));
    p ^= (a32 << 9) & (0U - ((b32 >> 9) & 1U));
    p ^= (a32 << 10) & (0U - ((b32 >> 10) & 1U));
    p ^= (a32 << 11) & (0U - ((b32 >> 11) & 1U));
    p ^= (poly << 10) & (0U - (p >> 22));
    p ^= (poly << 9) & (0U - (p >> 21));
    p ^= (poly << 8) & (0U - (p >> 20));
    p ^= (poly << 7) & (0U - (p >> 19));
    p ^= (poly << 6) & (0U - (p >> 18));
    p ^= (poly << 5) & (0U - (p >> 17));
    p ^= (poly << 4) & (0U - (p >> 16));
    p ^= (poly << 3) & (0U - (p >> 15));
    p ^= (poly << 2) & (0U - (p >> 14));
    p ^= (poly << 1) & (0U - (p >> 13));
    p ^= poly & (0U - (p >> 12));
    return (uint16_t)p;
}

uint16_t p3_c_mceliece_gf_mul13(uint16_t a, uint16_t b) {
    uint32_t a32 = (uint32_t)a;
    uint32_t b32 = (uint32_t)b;
    uint32_t poly = 0x201BU;
    uint32_t p = a32 & (0U - (b32 & 1U));
    p ^= (a32 << 1) & (0U - ((b32 >> 1) & 1U));
    p ^= (a32 << 2) & (0U - ((b32 >> 2) & 1U));
    p ^= (a32 << 3) & (0U - ((b32 >> 3) & 1U));
    p ^= (a32 << 4) & (0U - ((b32 >> 4) & 1U));
    p ^= (a32 << 5) & (0U - ((b32 >> 5) & 1U));
    p ^= (a32 << 6) & (0U - ((b32 >> 6) & 1U));
    p ^= (a32 << 7) & (0U - ((b32 >> 7) & 1U));
    p ^= (a32 << 8) & (0U - ((b32 >> 8) & 1U));
    p ^= (a32 << 9) & (0U - ((b32 >> 9) & 1U));
    p ^= (a32 << 10) & (0U - ((b32 >> 10) & 1U));
    p ^= (a32 << 11) & (0U - ((b32 >> 11) & 1U));
    p ^= (a32 << 12) & (0U - ((b32 >> 12) & 1U));
    p ^= (poly << 11) & (0U - (p >> 24));
    p ^= (poly << 10) & (0U - (p >> 23));
    p ^= (poly << 9) & (0U - (p >> 22));
    p ^= (poly << 8) & (0U - (p >> 21));
    p ^= (poly << 7) & (0U - (p >> 20));
    p ^= (poly << 6) & (0U - (p >> 19));
    p ^= (poly << 5) & (0U - (p >> 18));
    p ^= (poly << 4) & (0U - (p >> 17));
    p ^= (poly << 3) & (0U - (p >> 16));
    p ^= (poly << 2) & (0U - (p >> 15));
    p ^= (poly << 1) & (0U - (p >> 14));
    p ^= poly & (0U - (p >> 13));
    return (uint16_t)p;
}

uint64_t p3_c_mceliece_benes_swap_step(uint64_t a, uint64_t b, uint64_t cond) {
    uint64_t mask = 0ULL - (cond & 1ULL);
    return a ^ ((a ^ b) & mask);
}

uint32_t p3_c_mceliece_bm_select_mask(uint32_t discrepancy, uint32_t twoL, uint32_t n) {
    uint32_t dNZ = (discrepancy | (0U - discrepancy)) >> 31;
    uint32_t le = 1U ^ ((n - twoL) >> 31);
    return 0U - (dNZ & le);
}
