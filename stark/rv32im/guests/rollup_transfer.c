#include "abi.h"

/* Private-witness multi-account rollup balance transfer.
 *
 * Public inputs:
 *   pub[0..3]  = initial balances of 4 accounts (bal[0..3])
 *   pub[4]     = fee_bps (fee numerator, e.g., 50 = 0.50%, < fee_denom)
 *   pub[5]     = fee_denom (fee denominator, e.g., 10000, > 0)
 *
 * Private witness:
 *   wit[0]     = number of transfers T (1 <= T <= 8)
 *   For t = 0..T-1:
 *     wit[1 + 3*t + 0] = sender account index (0..3)
 *     wit[1 + 3*t + 1] = receiver account index (0..3, != sender)
 *     wit[1 + 3*t + 2] = transfer amount (> 0)
 *
 * Checks enforced per transfer:
 *   - valid account indices (< 4) and from != to
 *   - amount > 0
 *   - fee = (amount * fee_bps) / 10000, rem = (amount * fee_bps) % 10000  (exercises MUL/DIVU/REMU)
 *   - net = amount - fee
 *   - underflow check: bal[from] >= amount
 *   - overflow check:  bal[to] + net >= bal[to] and fee_pool + fee >= fee_pool
 *   - conservation invariant: sum(bal) + fee_pool == initial_sum
 *
 * Public outputs:
 *   out[0..3]  = final balances bal[0..3]
 *   out[4]     = accumulated fee_pool
 *   out[5..6]  = 64-bit state commitment digest (2× u32) mixing final balances & fee_pool
 */

static inline uint32_t mix32(uint32_t acc, uint32_t x) {
    acc ^= x + 0x9e3779b9u + (acc << 6) + (acc >> 2);
    acc = (acc * 0x85ebca6bu) ^ (acc >> 13);
    acc = (acc * 0xc2b2ae35u) ^ (acc >> 16);
    return acc;
}

int main(void) {
    uint32_t bal[4];
    uint32_t init_sum = 0;
    for (uint32_t i = 0; i < 4; i++) {
        bal[i] = ecall_read_pub(i);
        uint32_t next_sum = init_sum + bal[i];
        if (next_sum < init_sum) {
            return 1; /* initial overflow */
        }
        init_sum = next_sum;
    }

    uint32_t fee_bps   = ecall_read_pub(4);
    uint32_t fee_denom = ecall_read_pub(5);
    if (fee_denom == 0u || fee_bps >= fee_denom) {
        return 2;
    }
    uint32_t half_denom = fee_denom >> 1;

    uint32_t n_tx = ecall_read_wit(0);
    if (n_tx == 0u || n_tx > 8u) {
        return 3;
    }

    uint32_t fee_pool = 0u;
    for (uint32_t t = 0; t < n_tx; t++) {
        uint32_t from = ecall_read_wit(1u + 3u * t + 0u);
        uint32_t to   = ecall_read_wit(1u + 3u * t + 1u);
        uint32_t amt  = ecall_read_wit(1u + 3u * t + 2u);

        if (from >= 4u || to >= 4u || from == to || amt == 0u) {
            return 4;
        }
        /* Underflow check */
        if (bal[from] < amt) {
            return 5;
        }
        /* Fee calculation using RV32M (MUL, DIVU, REMU) */
        uint32_t prod = amt * fee_bps;
        if (fee_bps != 0u && (prod / fee_bps) != amt) {
            return 6; /* multiplication overflow */
        }
        uint32_t fee = prod / fee_denom;
        uint32_t rem = prod % fee_denom;
        /* Round up fee by 1 if remainder >= fee_denom/2 and fee < amt */
        if (rem >= half_denom && fee < amt) {
            fee += 1u;
        }
        uint32_t net = amt - fee;

        /* Overflow checks */
        uint32_t new_to = bal[to] + net;
        if (new_to < bal[to]) {
            return 7;
        }
        uint32_t new_pool = fee_pool + fee;
        if (new_pool < fee_pool) {
            return 8;
        }

        bal[from] -= amt;
        bal[to] = new_to;
        fee_pool = new_pool;
    }

    /* Conservation invariant check */
    uint32_t final_sum = fee_pool;
    for (uint32_t i = 0; i < 4; i++) {
        uint32_t next_sum = final_sum + bal[i];
        if (next_sum < final_sum) {
            return 9;
        }
        final_sum = next_sum;
    }
    if (final_sum != init_sum) {
        return 10;
    }

    /* Commit final state & 64-bit state digest */
    uint32_t h0 = 0x6a09e667u;
    uint32_t h1 = 0xbb67ae85u;
    for (uint32_t i = 0; i < 4; i++) {
        ecall_write_out(i, bal[i]);
        h0 = mix32(h0, bal[i]);
        h1 = mix32(h1, bal[i] ^ (i * 0x01010101u));
    }
    ecall_write_out(4, fee_pool);
    h0 = mix32(h0, fee_pool);
    h1 = mix32(h1, fee_pool ^ h0);

    ecall_write_out(5, h0);
    ecall_write_out(6, h1);
    return 0;
}
