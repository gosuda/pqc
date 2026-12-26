#include <stdint.h>

/*
 * Pinned non-inline C23 scalar and array reference harness matching PQCP mlkem-native / mldsa-native / FIPS 202-204.
 * Compiled with: clang -std=c23 -O0 -Xclang -disable-O0-optnone -S -emit-llvm -D__contract__(x)=
 */

#ifndef __contract__
#define __contract__(x)
#endif

#define MLKEM_Q 3329
#define MLKEM_QINV (-3327)
#define MLDSA_Q 8380417LL

#define ROTL64_C(x, n) (((uint64_t)(x) << (n)) | ((uint64_t)(x) >> (64U - (n))))

int16_t mlkem_c_montgomery_reduce(int32_t a) {
    int16_t t = (int16_t)((int32_t)(int16_t)a * MLKEM_QINV);
    int32_t r = (a - (int32_t)t * MLKEM_Q) >> 16;
    return (int16_t)r;
}

int16_t mlkem_c_barrett_reduce(int16_t a) {
    const int32_t v = 20159;
    int32_t t = (v * (int32_t)a + (1 << 25)) >> 26;
    return (int16_t)((int32_t)a - t * MLKEM_Q);
}

uint16_t mlkem_c_canonicalize(int16_t a) {
    int32_t a32 = (int32_t)a;
    int32_t t = (20159 * a32 + (1 << 25)) >> 26;
    int32_t r = a32 - t * MLKEM_Q;
    r += (r >> 31) & MLKEM_Q;
    return (uint16_t)r;
}

uint32_t mlkem_c_pack12_pair(uint16_t t0, uint16_t t1) {
    uint32_t m0 = ((uint32_t)t0) & 4095U;
    uint32_t m1 = ((uint32_t)t1) & 4095U;
    return m0 | (m1 << 12);
}

uint8_t mlkem_c_compress1(uint16_t x) {
    uint32_t d = (((uint32_t)x) << 1) + 1665U;
    uint32_t q = (d * 40317U) >> 27;
    return (uint8_t)(q & 1U);
}

uint16_t mlkem_c_decompress1(uint8_t y) {
    return (uint16_t)((uint16_t)(y & 1U) * 1665U);
}

uint8_t mlkem_c_compress4(uint16_t x) {
    uint32_t d = (((uint32_t)x) << 4) + 1665U;
    uint32_t q = (d * 40317U) >> 27;
    return (uint8_t)(q & 15U);
}

uint16_t mlkem_c_decompress4(uint8_t y) {
    uint32_t r = ((uint32_t)y * 3329U + 8U) >> 4;
    return (uint16_t)r;
}

uint8_t mlkem_c_compress5(uint16_t x) {
    uint64_t d = (((uint64_t)x) << 5) + 1665ULL;
    uint64_t q = (d * 80635ULL) >> 28;
    return (uint8_t)(q & 31ULL);
}

uint16_t mlkem_c_decompress5(uint8_t y) {
    uint32_t r = ((uint32_t)y * 3329U + 16U) >> 5;
    return (uint16_t)r;
}

uint16_t mlkem_c_compress10(uint16_t x) {
    uint64_t d = (((uint64_t)x) << 10) + 1665ULL;
    uint64_t q = (d * 1290167ULL) >> 32;
    return (uint16_t)(q & 1023ULL);
}

uint16_t mlkem_c_decompress10(uint16_t y) {
    uint32_t r = ((uint32_t)y * 3329U + 512U) >> 10;
    return (uint16_t)r;
}

uint16_t mlkem_c_compress11(uint16_t x) {
    uint64_t d = (((uint64_t)x) << 11) + 1665ULL;
    uint64_t q = (d * 5160669ULL) >> 34;
    return (uint16_t)(q & 2047ULL);
}

uint16_t mlkem_c_decompress11(uint16_t y) {
    uint32_t r = ((uint32_t)y * 3329U + 1024U) >> 11;
    return (uint16_t)r;
}

int32_t mldsa_c_montgomery_reduce(int64_t a) {
    uint32_t t_u = (uint32_t)a * 58728449U;
    int32_t t = (int32_t)t_u;
    int64_t diff = a - (int64_t)t * MLDSA_Q;
    return (int32_t)(diff >> 32);
}

int32_t mldsa_c_reduce32(int32_t a) {
    int32_t t = (a + (1 << 22)) >> 23;
    int64_t diff = (int64_t)a - (int64_t)t * MLDSA_Q;
    return (int32_t)diff;
}

uint32_t mldsa_c_freeze(int32_t a) {
    int32_t t = (a + (1 << 22)) >> 23;
    int64_t r = (int64_t)a - (int64_t)t * MLDSA_Q;
    r += (r >> 63) & MLDSA_Q;
    return (uint32_t)r;
}

uint64_t mldsa_c_power2round_packed(uint32_t a) {
    uint32_t a1 = (a + 4095U) >> 13;
    int64_t a0 = (int64_t)a - ((int64_t)a1 << 13);
    return ((uint64_t)a1 << 32) | (uint64_t)(uint32_t)a0;
}

uint64_t mldsa_c_decompose95232_packed(uint32_t r) {
    int64_t r64 = (int64_t)r;
    int64_t t0 = (r64 + 127LL) >> 7;
    int64_t a1raw = (t0 * 11275LL + (1LL << 23)) >> 24;
    int64_t wmask = (43LL - a1raw) >> 63;
    int64_t a1 = a1raw ^ (wmask & a1raw);
    int64_t a0raw = r64 - a1 * 190464LL;
    int64_t qmask = (4190208LL - a0raw) >> 63;
    int64_t a0 = a0raw - (qmask & MLDSA_Q);
    return ((uint64_t)a1 << 32) | (uint64_t)(uint32_t)a0;
}

uint64_t mldsa_c_decompose261888_packed(uint32_t r) {
    int64_t r64 = (int64_t)r;
    int64_t t0 = (r64 + 127LL) >> 7;
    int64_t a1 = ((t0 * 1025LL + (1LL << 21)) >> 22) & 15LL;
    int64_t a0raw = r64 - a1 * 523776LL;
    int64_t qmask = (4190208LL - a0raw) >> 63;
    int64_t a0 = a0raw - (qmask & MLDSA_Q);
    return ((uint64_t)a1 << 32) | (uint64_t)(uint32_t)a0;
}

uint32_t mldsa_c_usehint95232(uint8_t hint, uint32_t r) {
    int64_t r64 = (int64_t)r;
    int64_t t0 = (r64 + 127LL) >> 7;
    int64_t a1raw = (t0 * 11275LL + (1LL << 23)) >> 24;
    int64_t wmask = (43LL - a1raw) >> 63;
    int64_t a1 = a1raw ^ (wmask & a1raw);
    int64_t a0raw = r64 - a1 * 190464LL;
    int64_t qmask = (4190208LL - a0raw) >> 63;
    int64_t a0 = a0raw - (qmask & MLDSA_Q);
    int64_t posMask = (0LL - a0) >> 63;
    int64_t notPos = posMask ^ (-1LL);
    int64_t inc0 = a1 + 1LL;
    int64_t incM = (43LL - inc0) >> 63;
    int64_t inc = inc0 ^ (incM & inc0);
    int64_t dec0 = a1 - 1LL;
    int64_t dec = dec0 + ((dec0 >> 63) & 44LL);
    int64_t adj = (inc & posMask) | (dec & notPos);
    int64_t hMask = 0LL - (int64_t)(hint & 1U);
    int64_t notH = hMask ^ (-1LL);
    return (uint32_t)((adj & hMask) | (a1 & notH));
}

uint32_t mldsa_c_usehint261888(uint8_t hint, uint32_t r) {
    int64_t r64 = (int64_t)r;
    int64_t t0 = (r64 + 127LL) >> 7;
    int64_t a1 = ((t0 * 1025LL + (1LL << 21)) >> 22) & 15LL;
    int64_t a0raw = r64 - a1 * 523776LL;
    int64_t qmask = (4190208LL - a0raw) >> 63;
    int64_t a0 = a0raw - (qmask & MLDSA_Q);
    int64_t posMask = (0LL - a0) >> 63;
    int64_t notPos = posMask ^ (-1LL);
    int64_t inc = (a1 + 1LL) & 15LL;
    int64_t dec = (a1 - 1LL) & 15LL;
    int64_t adj = (inc & posMask) | (dec & notPos);
    int64_t hMask = 0LL - (int64_t)(hint & 1U);
    int64_t notH = hMask ^ (-1LL);
    return (uint32_t)((adj & hMask) | (a1 & notH));
}

void gf2_c_xor_block8(uint64_t dst[restrict 8], const uint64_t src[restrict 8]) {
    dst[0] ^= src[0];
    dst[1] ^= src[1];
    dst[2] ^= src[2];
    dst[3] ^= src[3];
    dst[4] ^= src[4];
    dst[5] ^= src[5];
    dst[6] ^= src[6];
    dst[7] ^= src[7];
}

void keccak_c_f1600_round(uint64_t a[25], uint64_t rc) {
    uint64_t c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    uint64_t c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    uint64_t c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    uint64_t c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    uint64_t c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

    uint64_t d0 = c4 ^ ROTL64_C(c1, 1U);
    uint64_t d1 = c0 ^ ROTL64_C(c2, 1U);
    uint64_t d2 = c1 ^ ROTL64_C(c3, 1U);
    uint64_t d3 = c2 ^ ROTL64_C(c4, 1U);
    uint64_t d4 = c3 ^ ROTL64_C(c0, 1U);

    uint64_t b0  = a[0] ^ d0;
    uint64_t b10 = ROTL64_C(a[1] ^ d1, 1U);
    uint64_t b20 = ROTL64_C(a[2] ^ d2, 62U);
    uint64_t b5  = ROTL64_C(a[3] ^ d3, 28U);
    uint64_t b15 = ROTL64_C(a[4] ^ d4, 27U);
    uint64_t b16 = ROTL64_C(a[5] ^ d0, 36U);
    uint64_t b1  = ROTL64_C(a[6] ^ d1, 44U);
    uint64_t b11 = ROTL64_C(a[7] ^ d2, 6U);
    uint64_t b21 = ROTL64_C(a[8] ^ d3, 55U);
    uint64_t b6  = ROTL64_C(a[9] ^ d4, 20U);
    uint64_t b7  = ROTL64_C(a[10] ^ d0, 3U);
    uint64_t b17 = ROTL64_C(a[11] ^ d1, 10U);
    uint64_t b2  = ROTL64_C(a[12] ^ d2, 43U);
    uint64_t b12 = ROTL64_C(a[13] ^ d3, 25U);
    uint64_t b22 = ROTL64_C(a[14] ^ d4, 39U);
    uint64_t b23 = ROTL64_C(a[15] ^ d0, 41U);
    uint64_t b8  = ROTL64_C(a[16] ^ d1, 45U);
    uint64_t b18 = ROTL64_C(a[17] ^ d2, 15U);
    uint64_t b3  = ROTL64_C(a[18] ^ d3, 21U);
    uint64_t b13 = ROTL64_C(a[19] ^ d4, 8U);
    uint64_t b14 = ROTL64_C(a[20] ^ d0, 18U);
    uint64_t b24 = ROTL64_C(a[21] ^ d1, 2U);
    uint64_t b9  = ROTL64_C(a[22] ^ d2, 61U);
    uint64_t b19 = ROTL64_C(a[23] ^ d3, 56U);
    uint64_t b4  = ROTL64_C(a[24] ^ d4, 14U);

    a[0]  = (b0 ^ ((~b1) & b2)) ^ rc;
    a[1]  = b1 ^ ((~b2) & b3);
    a[2]  = b2 ^ ((~b3) & b4);
    a[3]  = b3 ^ ((~b4) & b0);
    a[4]  = b4 ^ ((~b0) & b1);

    a[5]  = b5 ^ ((~b6) & b7);
    a[6]  = b6 ^ ((~b7) & b8);
    a[7]  = b7 ^ ((~b8) & b9);
    a[8]  = b8 ^ ((~b9) & b5);
    a[9]  = b9 ^ ((~b5) & b6);

    a[10] = b10 ^ ((~b11) & b12);
    a[11] = b11 ^ ((~b12) & b13);
    a[12] = b12 ^ ((~b13) & b14);
    a[13] = b13 ^ ((~b14) & b10);
    a[14] = b14 ^ ((~b10) & b11);

    a[15] = b15 ^ ((~b16) & b17);
    a[16] = b16 ^ ((~b17) & b18);
    a[17] = b17 ^ ((~b18) & b19);
    a[18] = b18 ^ ((~b19) & b15);
    a[19] = b19 ^ ((~b15) & b16);

    a[20] = b20 ^ ((~b21) & b22);
    a[21] = b21 ^ ((~b22) & b23);
    a[22] = b22 ^ ((~b23) & b24);
    a[23] = b23 ^ ((~b24) & b20);
    a[24] = b24 ^ ((~b20) & b21);
}
