//! SLH-DSA-SHAKE-128s aggregated by leanVM: `shake.py`, its witness and its statement.

use dispatch::TieredProver;
use isa::{Program, Stats, g_pow};
use std::sync::OnceLock;
use verifier::{E, K};

pub const CLAIM: usize = 64;
pub const SIGNATURE: usize = 7856;
/// `MAX_COUNT` of the program.
pub const MAX_COUNT: usize = 1024;
const DOMAIN: &[u8; 16] = b"SLH-DSA-SHAKE128";

/// A public key and a message.
pub type Claim = [u8; CLAIM];

pub fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| compile(include_str!("../shake.py")))
}

pub fn compile(source: &str) -> Program {
    let parsed = zkdsl_compiler::parse(source).expect("the program parses");
    Program::from(zkdsl_compiler::compile(&parsed))
}

/// 16 bytes or less as a cell.
fn cell(bytes: &[u8]) -> E {
    let mut padded = [0; 16];
    padded[..bytes.len()].copy_from_slice(bytes);
    let [low, high] = [0, 8].map(|at| u64::from_le_bytes(padded[at..at + 8].try_into().unwrap()));
    E::new(low, high, 0)
}

fn cells(bytes: &[u8]) -> Vec<E> {
    bytes.chunks(16).map(cell).collect()
}

fn power(exponent: usize) -> E {
    E::from(K(g_pow(exponent.try_into().unwrap())))
}

/// The key, then the message in the framing of FIPS 205 with an empty context, in whole cells.
fn framed(claim: &Claim) -> [u8; 80] {
    let mut bytes = [0; 80];
    bytes[..32].copy_from_slice(&claim[..32]);
    bytes[34..66].copy_from_slice(&claim[32..]);
    bytes
}

/// The digest of the claims that the program publishes.
pub fn statement(claims: &[Claim]) -> [u8; 32] {
    let mut digest = [0; 32];
    digest[..16].copy_from_slice(DOMAIN);
    digest[16..24].copy_from_slice(&g_pow(claims.len().try_into().unwrap()).to_le_bytes());
    for claim in claims {
        digest = keccak256::hash(&[&digest[..], &framed(claim)].concat());
    }
    digest
}

/// The streams that the program asks for by name.
pub type Witness = Vec<(String, Vec<Vec<E>>)>;

/// Any claims and signatures: the program decides whether they fit.
pub fn witness(claims: &[Claim], signatures: &[&[u8; SIGNATURE]]) -> Witness {
    assert_eq!(claims.len(), signatures.len(), "claims and signatures count mismatch");
    let mut streams = ["count", "claims", "r", "leaves", "fors", "wots", "path"].map(|name| (name.to_owned(), vec![]));
    let [count, claimed, r, leaves, fors, wots, path] = &mut streams;
    count.1.push(vec![power(claims.len())]);
    for (claim, signature) in claims.iter().zip(signatures) {
        claimed.1.push(cells(&framed(claim)));
        let (randomizer, rest) = signature.split_at(16);
        r.1.push(cells(randomizer));
        let mut digest = [0; 30];
        keccak256::shake256(&[randomizer, &framed(claim)[..66]], &mut digest);
        leaves.1.push(leaf_windows(&digest));
        let (trees, layers) = rest.split_at(14 * 13 * 16);
        fors.1.extend(trees.chunks(13 * 16).map(cells));
        for layer in layers.chunks((35 + 9) * 16) {
            wots.1.push(cells(&layer[..35 * 16]));
            path.1.push(cells(&layer[35 * 16..]));
        }
    }
    streams.into()
}

/// The leaf in each layer's tree, the bottom one first: its low five bits and its high four, in the exponent.
fn leaf_windows(digest: &[u8; 30]) -> Vec<E> {
    let number = |bytes: &[u8]| bytes.iter().fold(0, |n: u64, &byte| n << 8 | u64::from(byte));
    let (tree, leaf) = (number(&digest[21..28]), number(&digest[28..]));
    let leaves = std::iter::once(leaf).chain((0..6).map(|layer| tree >> (9 * layer)));
    leaves
        .flat_map(|leaf| [power(leaf as usize % 32), power(leaf as usize / 32 % 16)])
        .collect()
}

/// The proof's bytes, or why there is none.
pub fn prove(
    program: &Program,
    claims: &[Claim],
    witness: &Witness,
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), String> {
    let digest = statement(claims);
    let public = [&digest[..16], &digest[16..]].map(cell);
    TieredProver::prove(program, witness, public, log_inv_rate)
}

pub fn verify(program: &Program, claims: &[Claim], proof: &[u8]) -> bool {
    (1..=MAX_COUNT).contains(&claims.len())
        && verifier::verify_execution(program.bytecode(), &statement(claims), proof).is_ok()
}
