#ifndef RV32IM_GUEST_ABI_H
#define RV32IM_GUEST_ABI_H

typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned short uint16_t;
typedef unsigned char uint8_t;
typedef unsigned int size_t;

/* ECALL Host ABI (a7 = syscall ID):
 *   a7 = 0 (HALT):      clean halt (exit_code = a0)
 *   a7 = 1 (READ_PUB):  read 32-bit public input word idx = a0 into a0
 *   a7 = 2 (READ_WIT):  read 32-bit private witness word idx = a0 into a0
 *   a7 = 3 (WRITE_OUT): commit 32-bit public output word idx = a0, val = a1
 */

static inline uint32_t ecall_read_pub(uint32_t idx) {
    register uint32_t a0 __asm__("a0") = idx;
    register uint32_t a7 __asm__("a7") = 1;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a7) : "memory");
    return a0;
}

static inline uint32_t ecall_read_wit(uint32_t idx) {
    register uint32_t a0 __asm__("a0") = idx;
    register uint32_t a7 __asm__("a7") = 2;
    __asm__ volatile("ecall" : "+r"(a0) : "r"(a7) : "memory");
    return a0;
}

static inline void ecall_write_out(uint32_t idx, uint32_t val) {
    register uint32_t a0 __asm__("a0") = idx;
    register uint32_t a1 __asm__("a1") = val;
    register uint32_t a7 __asm__("a7") = 3;
    __asm__ volatile("ecall" : : "r"(a0), "r"(a1), "r"(a7) : "memory");
}

static inline void ecall_halt(uint32_t code) {
    register uint32_t a0 __asm__("a0") = code;
    register uint32_t a7 __asm__("a7") = 0;
    __asm__ volatile("ecall" : : "r"(a0), "r"(a7) : "memory");
    for (;;) {}
}

#endif
