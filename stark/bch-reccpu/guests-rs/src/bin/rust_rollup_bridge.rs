#![cfg_attr(target_arch = "riscv32", no_std)]
#![cfg_attr(target_arch = "riscv32", no_main)]

#[cfg(target_arch = "riscv32")]
#[no_mangle]
pub extern "C" fn guest_main() -> u32 {
    let mut io = bch_reccpu_guests_rs::abi::EcallIo;
    bch_reccpu_guests_rs::rollup_bridge::run_rollup_bridge_batch(&mut io)
}

#[cfg(not(target_arch = "riscv32"))]
fn main() {}
