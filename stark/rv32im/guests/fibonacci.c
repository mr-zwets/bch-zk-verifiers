#include "abi.h"

/* Computes fib(N) mod 2^32 from public input N (pub[0]), commits out[0] = fib(N). */
int main(void) {
    uint32_t n = ecall_read_pub(0);
    uint32_t a = 0;
    uint32_t b = 1;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t next = a + b;
        a = b;
        b = next;
    }
    ecall_write_out(0, a);
    return 0;
}
