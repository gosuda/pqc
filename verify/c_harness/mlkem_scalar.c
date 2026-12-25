#include <stdint.h>

/*
 * Pinned non-inline C23 scalar reference harness matching PQCP mlkem-native / FIPS 203 / FIPS 202.
 * Compiled with: clang -std=c23 -O0 -Xclang -disable-O0-optnone -S -emit-llvm -D__contract__(x)=
 */

#ifndef __contract__
#define __contract__(x)
#endif

#define MLKEM_Q 3329
#define MLKEM_QINV (-3327)

static uint64_t rotl64_c(uint64_t x, unsigned int n) {
    return (x << n) | (x >> (64U - n));
}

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

uint8_t mlkem_c_compress4(uint16_t x) {
    uint32_t d = (((uint32_t)x) << 4) + 1665U;
    uint32_t q = (d * 40317U) >> 27;
    return (uint8_t)(q & 15U);
}

void gf2_c_xor_block8(uint64_t dst[restrict 8], const uint64_t src[restrict 8]) {
    for (int i = 0; i < 8; i++) {
        dst[i] ^= src[i];
    }
}

void keccak_c_f1600_round(uint64_t a[25], uint64_t rc) {
    uint64_t c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    uint64_t c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    uint64_t c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    uint64_t c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    uint64_t c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

    uint64_t d0 = c4 ^ rotl64_c(c1, 1U);
    uint64_t d1 = c0 ^ rotl64_c(c2, 1U);
    uint64_t d2 = c1 ^ rotl64_c(c3, 1U);
    uint64_t d3 = c2 ^ rotl64_c(c4, 1U);
    uint64_t d4 = c3 ^ rotl64_c(c0, 1U);

    const uint64_t b[25] = {
        [0]  = a[0] ^ d0,
        [10] = rotl64_c(a[1] ^ d1, 1U),
        [20] = rotl64_c(a[2] ^ d2, 62U),
        [5]  = rotl64_c(a[3] ^ d3, 28U),
        [15] = rotl64_c(a[4] ^ d4, 27U),
        [16] = rotl64_c(a[5] ^ d0, 36U),
        [1]  = rotl64_c(a[6] ^ d1, 44U),
        [11] = rotl64_c(a[7] ^ d2, 6U),
        [21] = rotl64_c(a[8] ^ d3, 55U),
        [6]  = rotl64_c(a[9] ^ d4, 20U),
        [7]  = rotl64_c(a[10] ^ d0, 3U),
        [17] = rotl64_c(a[11] ^ d1, 10U),
        [2]  = rotl64_c(a[12] ^ d2, 43U),
        [12] = rotl64_c(a[13] ^ d3, 25U),
        [22] = rotl64_c(a[14] ^ d4, 39U),
        [23] = rotl64_c(a[15] ^ d0, 41U),
        [8]  = rotl64_c(a[16] ^ d1, 45U),
        [18] = rotl64_c(a[17] ^ d2, 15U),
        [3]  = rotl64_c(a[18] ^ d3, 21U),
        [13] = rotl64_c(a[19] ^ d4, 8U),
        [14] = rotl64_c(a[20] ^ d0, 18U),
        [24] = rotl64_c(a[21] ^ d1, 2U),
        [9]  = rotl64_c(a[22] ^ d2, 61U),
        [19] = rotl64_c(a[23] ^ d3, 56U),
        [4]  = rotl64_c(a[24] ^ d4, 14U),
    };

    for (int row = 0; row < 5; row++) {
        int base = row * 5;
        a[base + 0] = b[base + 0] ^ ((~b[base + 1]) & b[base + 2]);
        a[base + 1] = b[base + 1] ^ ((~b[base + 2]) & b[base + 3]);
        a[base + 2] = b[base + 2] ^ ((~b[base + 3]) & b[base + 4]);
        a[base + 3] = b[base + 3] ^ ((~b[base + 4]) & b[base + 0]);
        a[base + 4] = b[base + 4] ^ ((~b[base + 0]) & b[base + 1]);
    }
    a[0] ^= rc;
}
