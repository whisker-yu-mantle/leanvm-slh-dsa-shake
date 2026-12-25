//! `batch [COUNT]`: signs COUNT messages with RustCrypto's `slh-dsa`, then proves and verifies the batch twice.

use dispatch::TieredProver;
use leanvm_slh_dsa_shake::{Claim, MAX_COUNT, SIGNATURE, program, prove, verify, witness};
use slh_dsa::signature::{Keypair, Signer};
use slh_dsa::{Shake128s, SigningKey};
use std::time::Instant;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

/// A key of its own for every signature. The seeds are fixed: never use these keys.
fn sign(k: u16) -> (Claim, [u8; SIGNATURE]) {
    let [secret, prf, seed] = [1, 2, 3].map(|part| {
        let mut bytes = [part; 16];
        bytes[..2].copy_from_slice(&k.to_le_bytes());
        bytes
    });
    let key = SigningKey::<Shake128s>::slh_keygen_internal(&secret, &prf, &seed);
    let mut claim = [0; 64];
    claim[..32].copy_from_slice(&key.verifying_key().to_bytes());
    claim[32..34].copy_from_slice(&k.to_le_bytes());
    let signature = key.sign(&claim[32..]).to_bytes();
    (claim, signature[..].try_into().unwrap())
}

fn main() {
    let count = std::env::args()
        .nth(1)
        .map_or(8, |count| count.parse().expect("a number of signatures"));
    assert!((1..=MAX_COUNT).contains(&count), "from 1 to {MAX_COUNT} signatures");
    let (claims, signatures): (Vec<_>, Vec<_>) = (0..count as u16).map(sign).unzip();
    let signatures: Vec<_> = signatures.iter().collect();

    let clock = Instant::now();
    TieredProver::init();
    let program = program();
    println!("setup {:.2} s", clock.elapsed().as_secs_f64());
    for _ in 0..2 {
        let clock = Instant::now();
        let (proof, _) = prove(program, &claims, &witness(&claims, &signatures), 1).expect("the batch proves");
        let proved = clock.elapsed().as_secs_f64();
        let clock = Instant::now();
        assert!(verify(program, &claims, &proof));
        println!(
            "{count} signatures: proved in {proved:.3} s, {} bytes, verified in {:.1} ms",
            proof.len(),
            clock.elapsed().as_secs_f64() * 1e3,
        );
    }
}
