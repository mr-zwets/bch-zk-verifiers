//! RV32IM ECALL Host ABI, pure-Rust `_start` entry point, and `#![no_std]` panic handler.
//!
//! ECALL Host ABI (`a7` = syscall ID):
//! - `0` (`HALT`):      clean halt (`a0 = exit_code`)
//! - `1` (`READ_PUB`):  read 32-bit public input word `idx = a0` into `a0`
//! - `2` (`READ_WIT`):  read 32-bit private witness word `idx = a0` into `a0`
//! - `3` (`WRITE_OUT`): commit 32-bit public output word `idx = a0, val = a1`
//!
//! Helper `read_ctx(idx)` reads on-chain context words via `READ_PUB(8 + idx)`.

pub const SYSCALL_HALT: u32 = 0;
pub const SYSCALL_READ_PUB: u32 = 1;
pub const SYSCALL_READ_WIT: u32 = 2;
pub const SYSCALL_WRITE_OUT: u32 = 3;

/// Abstract host I/O interface so guest logic is testable on host targets (`x86_64`)
/// and compiles down to zero-overhead inline `ecall` instructions on `riscv32`.
pub trait HostIo {
    fn read_pub(&mut self, idx: u32) -> u32;
    fn read_wit(&mut self, idx: u32) -> u32;
    fn write_out(&mut self, idx: u32, val: u32);

    #[inline(always)]
    fn read_ctx(&mut self, idx: u32) -> u32 {
        self.read_pub(8u32.wrapping_add(idx))
    }
}

#[cfg(target_arch = "riscv32")]
mod rv32 {
    use super::{HostIo, SYSCALL_HALT, SYSCALL_READ_PUB, SYSCALL_READ_WIT, SYSCALL_WRITE_OUT};
    use core::arch::{asm, global_asm};
    use core::panic::PanicInfo;

    // Pure-Rust `_start` placed at `.text.start` (`0x0001_0000`).
    // Initializes `sp = _stack_top` (`0x0004_0000`), calls `guest_main() -> u32`,
    // and executes clean `HALT` ECALL (`a7 = 0`, `a0 = exit_code`).
    global_asm!(
        ".section .text.start, \"ax\", @progbits",
        ".globl _start",
        ".type _start, @function",
        "_start:",
        "lui sp, %hi(_stack_top)",
        "addi sp, sp, %lo(_stack_top)",
        "jal ra, guest_main",
        "addi a7, zero, 0",
        "ecall",
        "1:",
        "j 1b",
        ".size _start, . - _start",
    );

    #[inline(always)]
    pub fn read_pub(idx: u32) -> u32 {
        let out: u32;
        unsafe {
            asm!(
                "ecall",
                inout("a0") idx => out,
                in("a7") SYSCALL_READ_PUB,
                options(nostack),
            );
        }
        out
    }

    #[inline(always)]
    pub fn read_wit(idx: u32) -> u32 {
        let out: u32;
        unsafe {
            asm!(
                "ecall",
                inout("a0") idx => out,
                in("a7") SYSCALL_READ_WIT,
                options(nostack),
            );
        }
        out
    }

    #[inline(always)]
    pub fn write_out(idx: u32, val: u32) {
        unsafe {
            asm!(
                "ecall",
                in("a0") idx,
                in("a1") val,
                in("a7") SYSCALL_WRITE_OUT,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn read_ctx(idx: u32) -> u32 {
        read_pub(8u32.wrapping_add(idx))
    }

    #[inline(never)]
    pub fn halt(exit_code: u32) -> ! {
        unsafe {
            asm!(
                "ecall",
                in("a0") exit_code,
                in("a7") SYSCALL_HALT,
                options(nomem, nostack),
            );
        }
        loop {
            unsafe {
                asm!("", options(nomem, nostack));
            }
        }
    }

    #[panic_handler]
    fn panic(_info: &PanicInfo) -> ! {
        halt(0xff)
    }

    #[derive(Default)]
    pub struct EcallIo;

    impl HostIo for EcallIo {
        #[inline(always)]
        fn read_pub(&mut self, idx: u32) -> u32 {
            read_pub(idx)
        }

        #[inline(always)]
        fn read_wit(&mut self, idx: u32) -> u32 {
            read_wit(idx)
        }

        #[inline(always)]
        fn write_out(&mut self, idx: u32, val: u32) {
            write_out(idx, val)
        }
    }
}

#[cfg(target_arch = "riscv32")]
pub use rv32::{halt, read_ctx, read_pub, read_wit, write_out, EcallIo};
