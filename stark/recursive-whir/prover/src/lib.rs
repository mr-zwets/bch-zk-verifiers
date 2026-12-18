pub mod dm_gl20;
pub mod fft;
pub mod field;
pub mod inner_minivm;
pub mod merkle;
pub mod minivm;
pub mod outer_air;
pub mod outer_whir;
pub mod sha256;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_field_fft_merkle_self_tests() {
        field::self_test();
        fft::self_test();
        merkle::self_test();
    }
}
