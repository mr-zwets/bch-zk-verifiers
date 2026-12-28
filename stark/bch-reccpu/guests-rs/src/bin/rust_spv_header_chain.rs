#![cfg_attr(target_arch = "riscv32", no_std)]
#![cfg_attr(target_arch = "riscv32", no_main)]

#[cfg(target_arch = "riscv32")]
#[no_mangle]
pub extern "C" fn guest_main() -> u32 {
    let mut io = bch_reccpu_guests_rs::abi::EcallIo;
    bch_reccpu_guests_rs::ivc_demos::run_spv_header_chain(&mut io)
}

#[cfg(not(target_arch = "riscv32"))]
fn main() {}
