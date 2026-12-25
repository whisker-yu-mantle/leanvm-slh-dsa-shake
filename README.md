# SLH-DSA-SHAKE-128s in leanVM

This repository proves that a batch of [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final) SLH-DSA-SHAKE-128s signatures is valid, with one [leanVM](https://github.com/leanEthereum/leanVM) proof. The verifier needs the public keys, the messages and the proof. It does not need the signatures.

**This is research code. No human has audited it, and it is not formally verified. Do not use it in production.** leanVM states that it is not in production either.

## What it proves

The public input is a hash of a list of claims. A claim is a public key (32 bytes) and a message (32 bytes). The proof shows that the prover knows a valid signature for every claim in the list.

- The scheme is pure SLH-DSA (Algorithm 24) with an empty context. Messages have exactly 32 bytes.
- A batch has 1 to 1,024 signatures. This limit belongs to this program, not to leanVM. It keeps the worst case within the size of one leanVM proof.
- The program does not aggregate proofs recursively.
- The proof is not zero knowledge. Do not rely on it to hide the signatures.

## Run it

You need [rustup](https://rustup.rs). It installs the Rust version in `rust-toolchain.toml`. We tested only macOS on Apple silicon.

```sh
cargo run --release --example batch 100   # sign, prove and verify 100 signatures
cargo test --release
```

As a library:

```rust
use leanvm_slh_dsa_shake::{program, prove, verify, witness};

// claims: &[[u8; 64]], signatures: &[&[u8; 7856]], in the same order
let (proof, _) = prove(program(), claims, &witness(claims, signatures), 1)?;
assert!(verify(program(), claims, &proof));
```

The last argument of `prove` sets the code rate: 1 means 1/2. We reviewed and measured only this setting. `examples/batch.rs` also calls `TieredProver::init()` and uses leanVM's allocator, as our measurements did.

## Performance

Measured on an Apple M4 Pro (14 cores, 48 GB) with 13 threads. Each time is the median of the first proof in five new processes. It excludes setup, which takes about 0.1 s.

| Signatures | Proving | Proof | Verifying | Peak memory |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.034 s | 221 KiB* | 3.6 ms | 0.29 GiB |
| 8 | 0.109 s | 271 KiB | 3.9 ms | 0.51 GiB |
| 100 | 0.825 s | 332 KiB | 4.6 ms | 3.3 GiB |
| 400 | 3.15 s | 368 KiB | 4.8 ms | 16.8 GiB |

\* The size for one signature depends on the signature. A verification takes about 2,000 to 2,300 `KECCAK` rows, and leanVM pads a table to a power of two. The signature in this measurement needed 2,025 rows, just below 2,048. Most need more, and their proof has about 245 KiB: 13 of 14 other signatures that we tried.

A batch of 1,024 signatures proved and verified, but the machine swapped, so we give no time for it.

## Version of leanVM

The program is written in leanVM's Python-like language (zkDSL), and `Cargo.toml` pins leanVM at [`9c35d83`](https://github.com/leanEthereum/leanVM/tree/9c35d8392099d4938c52b251a8bbc575d64e11db). leanVM removed the compiler of that language in [`a6dbe02`](https://github.com/leanEthereum/leanVM/commit/a6dbe02005b94faaf5a57adb9438e2455ae7bbfa) (2026-12-25), when it moved its own program to Lean. This code therefore does not build with later versions, and it gets no fixes that leanVM made after the pinned commit. We change no file of leanVM.

## Files

- `shake.py`: the program that leanVM runs.
- `src/lib.rs`: compiles the program, builds its witness and its public input, proves and verifies.
- `tests/soundness.rs`: the tests below.
- `tests/statement.py`: computes the public input again without any code of leanVM, for the known answers in `tests/statement.txt`.

## Tests and review

The tests compare the program with RustCrypto's `slh-dsa` and with a second implementation in the test file. They cover:

- valid signatures, including both ends of every index and digit range
- signatures with one wrong part, and valid parts at a wrong position in the tree
- wrong values for every hint that the prover can choose
- each check of the program: without any one of its soundness checks, a test proves a false claim
- the limits of 1 and 1,024 signatures

These tests cannot show that the program has no soundness bug.

AI models wrote the program and the tests (Claude Opus, with later fixes by Gemini Neon). A different model (Gemini Carbon) reviewed them for soundness in two rounds and left no open finding. `the_program_is_the_reviewed_one` pins the bytecode that was reviewed and measured.

## License

[MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE), at your option, as leanVM.
