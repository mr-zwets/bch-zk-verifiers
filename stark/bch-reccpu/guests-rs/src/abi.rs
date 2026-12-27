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
pub const SYSCALL_POSEIDON2_COMPRESS: u32 = 4;

/// Abstract host I/O interface so guest logic is testable on host targets (`x86_64`)
/// and compiles down to zero-overhead inline `ecall` instructions on `riscv32`.
pub trait HostIo {
    fn read_pub(&mut self, idx: u32) -> u32;
    fn read_wit(&mut self, idx: u32) -> u32;
    fn write_out(&mut self, idx: u32, val: u32);
    fn poseidon2_compress(&mut self, inp: &[u32; 16], out: &mut [u32; 8]);

    #[inline(always)]
    fn poseidon2_compress_in_place(&mut self, buf: &mut [u32; 16]) {
        let mut out = [0u32; 8];
        self.poseidon2_compress(buf, &mut out);
        let mut i = 0usize;
        while i < 8 {
            buf[i] = out[i];
            i += 1;
        }
    }

    #[inline(always)]
    fn poseidon2_compress_hi_in_place(&mut self, buf: &mut [u32; 16]) {
        let mut out = [0u32; 8];
        self.poseidon2_compress(buf, &mut out);
        let mut i = 0usize;
        while i < 8 {
            buf[8 + i] = out[i];
            i += 1;
        }
    }

    /// Partial-overlap compression: reads `buf[4..20]` (`16` words) and writes `out[0..8]`
    /// to `buf[0..8]`, leaving `out[4..8]` in `buf[4..8]` and preserving `buf[8..20]` untouched!
    #[inline(always)]
    fn poseidon2_compress_shift4(&mut self, buf: &mut [u32; 20]) {
        let mut inp = [0u32; 16];
        let mut i = 0usize;
        while i < 16 {
            inp[i] = buf[4 + i];
            i += 1;
        }
        let mut out = [0u32; 8];
        self.poseidon2_compress(&inp, &mut out);
        let mut j = 0usize;
        while j < 8 {
            buf[j] = out[j];
            j += 1;
        }
    }

    #[inline(always)]
    fn poseidon2_compress_lo(&mut self, inp: &[u32; 16], dst16: &mut [u32; 16]) {
        let mut out = [0u32; 8];
        self.poseidon2_compress(inp, &mut out);
        let mut i = 0usize;
        while i < 8 {
            dst16[i] = out[i];
            i += 1;
        }
    }

    #[inline(always)]
    fn poseidon2_compress_hi(&mut self, inp: &[u32; 16], dst16: &mut [u32; 16]) {
        let mut out = [0u32; 8];
        self.poseidon2_compress(inp, &mut out);
        let mut i = 0usize;
        while i < 8 {
            dst16[8 + i] = out[i];
            i += 1;
        }
    }

    #[inline(always)]
    fn read_wit4_at4(&mut self, base: u32, buf: &mut [u32; 20]) {
        buf[4] = self.read_wit(base);
        buf[5] = self.read_wit(base + 1);
        buf[6] = self.read_wit(base + 2);
        buf[7] = self.read_wit(base + 3);
    }

    #[inline(always)]
    fn poseidon2_wots_chain_shift4(&mut self, buf: &mut [u32; 20], mut step: u32, max_step: u32) {
        while step < max_step {
            buf[14] = step;
            self.poseidon2_compress_shift4(buf);
            step += 1;
        }
    }

    #[inline(always)]
    fn read_ctx(&mut self, idx: u32) -> u32 {
        self.read_pub(8u32.wrapping_add(idx))
    }
}

#[cfg(target_arch = "riscv32")]
mod rv32 {
    use super::{
        HostIo, SYSCALL_HALT, SYSCALL_POSEIDON2_COMPRESS, SYSCALL_READ_PUB, SYSCALL_READ_WIT,
        SYSCALL_WRITE_OUT,
    };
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
    pub fn poseidon2_compress(inp: &[u32; 16], out: &mut [u32; 8]) {
        unsafe {
            asm!(
                "ecall",
                in("a0") inp.as_ptr(),
                in("a1") out.as_mut_ptr(),
                in("a7") SYSCALL_POSEIDON2_COMPRESS,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn poseidon2_compress_in_place(buf: &mut [u32; 16]) {
        let ptr = buf.as_mut_ptr();
        unsafe {
            asm!(
                "ecall",
                in("a0") ptr,
                in("a1") ptr,
                in("a7") SYSCALL_POSEIDON2_COMPRESS,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn poseidon2_compress_hi_in_place(buf: &mut [u32; 16]) {
        let in_ptr = buf.as_mut_ptr();
        let out_ptr = unsafe { in_ptr.add(8) };
        unsafe {
            asm!(
                "ecall",
                in("a0") in_ptr,
                in("a1") out_ptr,
                in("a7") SYSCALL_POSEIDON2_COMPRESS,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn poseidon2_compress_shift4(buf: &mut [u32; 20]) {
        let out_ptr = buf.as_mut_ptr();
        let in_ptr = unsafe { out_ptr.add(4) };
        unsafe {
            asm!(
                "ecall",
                in("a0") in_ptr,
                in("a1") out_ptr,
                in("a7") SYSCALL_POSEIDON2_COMPRESS,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn poseidon2_compress_lo(inp: &[u32; 16], dst16: &mut [u32; 16]) {
        unsafe {
            asm!(
                "ecall",
                in("a0") inp.as_ptr(),
                in("a1") dst16.as_mut_ptr(),
                in("a7") SYSCALL_POSEIDON2_COMPRESS,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn poseidon2_compress_hi(inp: &[u32; 16], dst16: &mut [u32; 16]) {
        let out_ptr = unsafe { dst16.as_mut_ptr().add(8) };
        unsafe {
            asm!(
                "ecall",
                in("a0") inp.as_ptr(),
                in("a1") out_ptr,
                in("a7") SYSCALL_POSEIDON2_COMPRESS,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn read_wit4_at4(base: u32, buf: &mut [u32; 20]) {
        let dst = unsafe { buf.as_mut_ptr().add(4) };
        unsafe {
            asm!(
                "mv a0, {base}",
                "ecall",
                "sw a0, 0({dst})",
                "addi a0, {base}, 1",
                "ecall",
                "sw a0, 4({dst})",
                "addi a0, {base}, 2",
                "ecall",
                "sw a0, 8({dst})",
                "addi a0, {base}, 3",
                "ecall",
                "sw a0, 12({dst})",
                base = in(reg) base,
                dst = in(reg) dst,
                in("a7") SYSCALL_READ_WIT,
                out("a0") _,
                options(nostack),
            );
        }
    }

    #[inline(always)]
    pub fn poseidon2_wots_chain_shift4(buf: &mut [u32; 20], step: u32, max_step: u32) {
        if step < max_step {
            let out_ptr = buf.as_mut_ptr();
            let in_ptr = unsafe { out_ptr.add(4) };
            unsafe {
                asm!(
                    "1:",
                    "sw {step}, 56(a1)",
                    "ecall",
                    "addi {step}, {step}, 1",
                    "bltu {step}, {max_step}, 1b",
                    in("a0") in_ptr,
                    in("a1") out_ptr,
                    in("a7") SYSCALL_POSEIDON2_COMPRESS,
                    step = inout(reg) step => _,
                    max_step = in(reg) max_step,
                    options(nostack),
                );
            }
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

        #[inline(always)]
        fn poseidon2_compress(&mut self, inp: &[u32; 16], out: &mut [u32; 8]) {
            poseidon2_compress(inp, out)
        }

        #[inline(always)]
        fn poseidon2_compress_in_place(&mut self, buf: &mut [u32; 16]) {
            poseidon2_compress_in_place(buf)
        }

        #[inline(always)]
        fn poseidon2_compress_hi_in_place(&mut self, buf: &mut [u32; 16]) {
            poseidon2_compress_hi_in_place(buf)
        }

        #[inline(always)]
        fn poseidon2_compress_shift4(&mut self, buf: &mut [u32; 20]) {
            poseidon2_compress_shift4(buf)
        }

        #[inline(always)]
        fn poseidon2_compress_lo(&mut self, inp: &[u32; 16], dst16: &mut [u32; 16]) {
            poseidon2_compress_lo(inp, dst16)
        }

        #[inline(always)]
        fn poseidon2_compress_hi(&mut self, inp: &[u32; 16], dst16: &mut [u32; 16]) {
            poseidon2_compress_hi(inp, dst16)
        }

        #[inline(always)]
        fn read_wit4_at4(&mut self, base: u32, buf: &mut [u32; 20]) {
            read_wit4_at4(base, buf)
        }

        #[inline(always)]
        fn poseidon2_wots_chain_shift4(&mut self, buf: &mut [u32; 20], step: u32, max_step: u32) {
            poseidon2_wots_chain_shift4(buf, step, max_step)
        }
    }
}

#[cfg(target_arch = "riscv32")]
pub use rv32::{
    halt, poseidon2_compress, poseidon2_compress_hi, poseidon2_compress_in_place,
    poseidon2_compress_lo, poseidon2_compress_shift4, poseidon2_wots_chain_shift4, read_ctx,
    read_pub, read_wit, read_wit4_at4, write_out, EcallIo,
};
