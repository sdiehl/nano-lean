//! Prints the digests `value_checker::pins` takes of each export, to pin a new Lean release.

use nano_lean::term::arena::Arena;
use nano_lean::{import, value_checker};
use std::path::Path;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    for path in std::env::args().skip(1) {
        let arena = Arena::new();
        let store = import::import(&arena, Path::new(&path))?;
        for (name, digest) in value_checker::pins(&store) {
            println!(
                "{name} {} {path}",
                digest.as_deref().unwrap_or("incomplete")
            );
        }
    }
    Ok(())
}
