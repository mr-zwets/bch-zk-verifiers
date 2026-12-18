#include "abi.h"

/* Real standard FIPS 180-4 SHA-256 (single 64-byte block, message length 0..55 bytes).
 * Private witness layout:
 *   wit[0]     = byte length L (0 <= L <= 55)
 *   wit[1..14] = message words (big-endian bytes packed into u32, little-endian or big-endian;
 *                we read L bytes packed big-endian per word so wit[1] = b0<<24|b1<<16|b2<<8|b3)
 * Public outputs:
 *   out[0..7]  = 256-bit FIPS 180-4 SHA-256 digest (8 big-endian u32 words H0..H7).
 */

static const uint32_t K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

int main(void) {
    uint32_t w[64];
    uint32_t msg_len = ecall_read_wit(0);
    if (msg_len > 55u) {
        return 1;
    }

    /* Zero-initialize first 16 words */
    for (uint32_t i = 0; i < 16; i++) {
        w[i] = 0;
    }

    /* Load private preimage words (only words containing message bytes) */
    uint32_t n_words = (msg_len + 3u) >> 2;
    for (uint32_t i = 0; i < n_words; i++) {
        w[i] = ecall_read_wit(1u + i);
    }

    /* Mask trailing bytes in the last message word & append 0x80 padding bit */
    uint32_t pad_word = msg_len >> 2;
    uint32_t pad_byte = msg_len & 3u;
    if (pad_byte == 0u) {
        w[pad_word] = 0x80000000u;
    } else {
        uint32_t keep_shift = (4u - pad_byte) << 3;
        uint32_t mask = 0xFFFFFFFFu << keep_shift;
        w[pad_word] = (w[pad_word] & mask) | (0x80u << (keep_shift - 8u));
    }

    /* 64-bit big-endian bit length in w[14..15] */
    w[14] = 0u;
    w[15] = msg_len << 3;

    /* Message schedule expansion w[16..63] */
    for (uint32_t i = 16; i < 64; i++) {
        uint32_t wm15 = w[i - 15];
        uint32_t wm2  = w[i - 2];
        uint32_t s0 = rotr(wm15, 7) ^ rotr(wm15, 18) ^ (wm15 >> 3);
        uint32_t s1 = rotr(wm2, 17) ^ rotr(wm2, 19) ^ (wm2 >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    /* FIPS 180-4 Initial Hash Values */
    uint32_t a = 0x6a09e667u;
    uint32_t b = 0xbb67ae85u;
    uint32_t c = 0x3c6ef372u;
    uint32_t d = 0xa54ff53au;
    uint32_t e = 0x510e527fu;
    uint32_t f = 0x9b05688cu;
    uint32_t g = 0x1f83d9abu;
    uint32_t h = 0x5be0cd19u;

    /* 64 SHA-256 compression rounds */
    for (uint32_t i = 0; i < 64; i++) {
        uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + K[i] + w[i];
        uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    ecall_write_out(0, 0x6a09e667u + a);
    ecall_write_out(1, 0xbb67ae85u + b);
    ecall_write_out(2, 0x3c6ef372u + c);
    ecall_write_out(3, 0xa54ff53au + d);
    ecall_write_out(4, 0x510e527fu + e);
    ecall_write_out(5, 0x9b05688cu + f);
    ecall_write_out(6, 0x1f83d9abu + g);
    ecall_write_out(7, 0x5be0cd19u + h);
    return 0;
}
