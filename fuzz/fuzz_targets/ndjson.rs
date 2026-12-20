#![no_main]

mod check;

use libfuzzer_sys::fuzz_target;
use nano_lean::import::blean;

fuzz_target!(|data: &[u8]| {
    if !blean::sniff(data) {
        check::check(data);
    }
});
