#![cfg_attr(target_arch = "riscv32", no_std)]
#![cfg_attr(target_arch = "riscv32", no_main)]

#[cfg(target_arch = "riscv32")]
#[cfg(feature = "compact")]
const USE_SHA256: bool = false;

#[cfg(target_arch = "riscv32")]
#[cfg(not(feature = "compact"))]
const USE_SHA256: bool = true;

#[cfg(target_arch = "riscv32")]
#[no_mangle]
pub extern "C" fn guest_main() -> u32 {
    let mut io = bch_reccpu_guests_rs::abi::EcallIo;
    bch_reccpu_guests_rs::rollup::run_rollup_batch::<_, USE_SHA256>(&mut io)
}

#[cfg(not(target_arch = "riscv32"))]
fn main() {}
