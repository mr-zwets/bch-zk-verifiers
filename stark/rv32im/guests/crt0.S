/* Minimal RV32IM startup: initialize stack pointer, call main(), then HALT ecall. */
    .section .text.start, "ax", @progbits
    .globl _start
    .type _start, @function
_start:
    /* Load stack pointer from linker symbol _stack_top */
    lui sp, %hi(_stack_top)
    addi sp, sp, %lo(_stack_top)
    /* Call main() */
    jal ra, main
    /* Clean HALT ecall: a7 = 0 (HALT), a0 = return value of main() */
    li a7, 0
    ecall
1:
    j 1b
    .size _start, . - _start
