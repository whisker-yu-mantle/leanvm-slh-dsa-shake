//! What a prover that chooses advice hints can and cannot prove.
//!
//! `ADVICE` replaces the program's computed hints (`hint_windows_exponent`, `hint_decompose_digits_exponent`,
//! `hint_decompose_bits`) with witness streams while asserting the compiled bytecode is identical (`stacked_bytecode`
//! equality). Proofs made with `ADVICE` verify against the real program, testing arbitrary values for those hints under
//! leanVM's honest executor (which still enforces write-once memory, fixed allocator layout, and no unconstrained
//! reads).

use isa::{DerefMode, Op, Program, RHint, Stats};
use keccak256::shake256;
use leanvm_slh_dsa_shake::{
    CLAIM, Claim, MAX_COUNT, SIGNATURE, Witness, compile, program, prove, statement, verify, witness,
};
use slh_dsa::signature::{Keypair, Signer as _, Verifier};
use slh_dsa::{Shake128s, Signature, SigningKey, VerifyingKey};
use verifier::{E, K};

const SOURCE: &str = include_str!("../shake.py");
const ADVICE: [(&str, &str); 5] = [
    (
        "    hint_windows_exponent(fors, d[0], 0, 4, 32)\n",
        "    hint_witness(fors, \"x_fors\")\n",
    ),
    ("    hint_windows_exponent(fors, d[1], 0, 4, 10, 32)\n", ""),
    (
        "hint_windows_exponent(digits, message, 0, 4, 32)",
        "hint_witness(digits, \"x_digits\")",
    ),
    (
        "hint_decompose_digits_exponent(sums, rest, 12, 3, 4, 0)",
        "hint_witness(sums, \"x_sums\")",
    ),
    ("hint_decompose_bits(bits, d[1], 128)", "hint_witness(bits, \"x_bits\")"),
];

fn with_advice(source: &str) -> String {
    ADVICE.iter().fold(source.to_owned(), |source, (from, to)| {
        assert_eq!(source.matches(from).count(), 1, "{from}");
        source.replace(from, to)
    })
}

fn compile_with_advice(source: &str) -> (Program, Program) {
    let real = compile(source);
    let lying = compile(&with_advice(source));
    assert_eq!(lying.stacked_bytecode(), real.stacked_bytecode());
    assert_eq!(lying.bytecode().fiat_shamir_iv(), real.bytecode().fiat_shamir_iv());
    (real, lying)
}

/// Signatures that RustCrypto makes, each with its own key and message.
fn batch(n: usize) -> (Vec<Claim>, Vec<[u8; SIGNATURE]>) {
    (0..n as u8)
        .map(|k| {
            let [secret, prf, seed] = [0x31, 0x52, 0x73].map(|part| [part ^ k; 16]);
            let key = SigningKey::<Shake128s>::slh_keygen_internal(&secret, &prf, &seed);
            let message = [0x5A ^ k; 32];
            let claim = [&key.verifying_key().to_bytes()[..], &message].concat();
            let signature: [u8; SIGNATURE] = key.sign(&message).to_bytes()[..].try_into().unwrap();
            (Claim::try_from(claim).unwrap(), signature)
        })
        .unzip()
}

fn power(exponent: u64) -> E {
    E::from(K(isa::g_pow(exponent as u32)))
}

// ------------------------------------------------------------------ a second implementation, which also gives the hints

type Value = [u8; 16];

/// The words of an address: the layer, the tree, the type and the last three.
fn hash(seed: &[u8], (layer, tree, typ, words): (u32, u64, u32, [u32; 3]), message: &[u8]) -> Value {
    let mut address = [0; 32];
    address[..4].copy_from_slice(&layer.to_be_bytes());
    address[8..16].copy_from_slice(&tree.to_be_bytes());
    address[16..20].copy_from_slice(&typ.to_be_bytes());
    for (at, word) in words.iter().enumerate() {
        address[20 + 4 * at..][..4].copy_from_slice(&word.to_be_bytes());
    }
    let mut out = [0; 16];
    shake256(&[seed, &address, message], &mut out);
    out
}

/// The base-16 digits of a message and of its checksum, as FIPS 205 orders them.
fn digits(message: &Value) -> [u32; 35] {
    let mut digits = [0; 35];
    for (at, byte) in message.iter().enumerate() {
        digits[2 * at] = u32::from(byte >> 4);
        digits[2 * at + 1] = u32::from(byte & 15);
    }
    let sum = 480 - digits.iter().sum::<u32>();
    digits[32..].copy_from_slice(&[sum >> 8, sum >> 4 & 15, sum & 15]);
    digits
}

fn climb(
    seed: &[u8],
    (layer, tree, typ, pair): (u32, u64, u32, u32),
    mut index: u32,
    mut node: Value,
    path: &[u8],
) -> Value {
    for (height, sibling) in path.chunks(16).enumerate() {
        let children = if index.is_multiple_of(2) {
            [&node, sibling].concat()
        } else {
            [sibling, &node].concat()
        };
        index /= 2;
        node = hash(seed, (layer, tree, typ, [pair, height as u32 + 1, index]), &children);
    }
    node
}

/// The root that one layer's signature of `message` gives.
fn layer_root(seed: &[u8], layer: u32, tree: u64, leaf: u32, message: &Value, part: &[u8]) -> Value {
    let (wots, path) = part.split_at(35 * 16);
    let mut ends = vec![];
    for (i, (start, digit)) in wots.chunks(16).zip(digits(message)).enumerate() {
        let step = |x: Value, j| hash(seed, (layer, tree, 0, [leaf, i as u32, j]), &x);
        ends.extend((digit..15).fold(start.try_into().unwrap(), step));
    }
    climb(
        seed,
        (layer, tree, 2, 0),
        leaf,
        hash(seed, (layer, tree, 1, [leaf, 0, 0]), &ends),
        path,
    )
}

/// Where a signature is in the key's trees: a leaf in each FORS tree, the hypertree's bottom tree and the leaf there.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Place {
    fors: [u32; 14],
    tree: u64,
    leaf: u32,
}

fn digest(claim: &Claim, r: &[u8]) -> [u8; 32] {
    // All 32 bytes, because the program also hints the bits that the scheme does not read.
    let mut digest = [0; 32];
    shake256(&[r, &claim[..32], &[0, 0], &claim[32..]], &mut digest);
    digest
}

/// The place that a digest names.
fn place(digest: &[u8; 32]) -> Place {
    let number = |bytes: &[u8]| bytes.iter().fold(0, |n: u64, &byte| n << 8 | u64::from(byte));
    let bit = |k: usize| u32::from(digest[k / 8] >> (7 - k % 8) & 1);
    Place {
        fors: std::array::from_fn(|i| (0..12).fold(0, |n, k| n << 1 | bit(12 * i + k))),
        tree: number(&digest[21..28]) % (1 << 54),
        leaf: number(&digest[28..30]) as u32 % 512,
    }
}

struct Trace {
    accepts: bool,
    /// What the key of each layer signs, the bottom one first.
    messages: Vec<Value>,
    /// The streams of `ADVICE`, and the program's own stream `leaves`.
    advice: Witness,
}

fn reference(claim: &Claim, signature: &[u8; SIGNATURE]) -> Trace {
    at_place(claim, signature, place(&digest(claim, &signature[..16])))
}

/// FIPS 205 Algorithms 20 and 24, and the hints of the program for it. A liar may name another place than the digest.
fn at_place(claim: &Claim, signature: &[u8; SIGNATURE], place: Place) -> Trace {
    let (seed, root) = (&claim[..16], &claim[16..32]);
    let (r, rest) = signature.split_at(16);
    let digest = digest(claim, r);
    let Place { mut tree, mut leaf, .. } = place;
    let leaves = std::iter::once(u64::from(leaf)).chain((0..6).map(|layer| tree >> (9 * layer)));
    let leaves = leaves
        .flat_map(|leaf| [power(leaf % 32), power(leaf / 32 % 16)])
        .collect();

    // The three nibbles of each leaf, the high one first. The two of a byte change places.
    let nibble = |m: usize| place.fors[m / 3] >> (8 - 4 * (m % 3)) & 15;
    let nibbles = (0..42).map(|m| power(nibble(m ^ 1).into())).collect();
    let bits = digest[16..]
        .iter()
        .flat_map(|byte| (0..8).map(move |k| E::new(u64::from(byte >> k & 1), 0, 0)))
        .collect();
    let (mut x_digits, mut x_sums) = (vec![], vec![]);

    let (trees, layers) = rest.split_at(14 * 13 * 16);
    let mut roots = vec![];
    for (i, part) in trees.chunks(13 * 16).enumerate() {
        let index = ((i as u32) << 12) + place.fors[i];
        let first = hash(seed, (0, tree, 3, [leaf, 0, index]), &part[..16]);
        roots.extend(climb(seed, (0, tree, 3, leaf), index, first, &part[16..]));
    }
    let mut message = hash(seed, (0, tree, 4, [leaf, 0, 0]), &roots);
    let mut messages = vec![];
    for (layer, part) in layers.chunks(44 * 16).enumerate() {
        messages.push(message);
        let all = digits(&message);
        // The two nibbles of a byte change places: the low one is the first in its cell.
        x_digits.push((0..32).map(|i| power(all[i ^ 1].into())).collect());
        x_sums.push([34, 33, 32].map(|i| power(all[i].into())).to_vec());
        message = layer_root(seed, layer as u32, tree, leaf, &message, part);
        (tree, leaf) = (tree >> 9, (tree % 512) as u32);
    }
    let streams = [
        ("x_fors", vec![nibbles]),
        ("x_bits", vec![bits]),
        ("x_digits", x_digits),
        ("x_sums", x_sums),
        ("leaves", vec![leaves]),
    ];
    Trace {
        accepts: message == root,
        messages,
        advice: streams.map(|(name, entries)| (name.to_owned(), entries)).into(),
    }
}

/// A key from fixed seeds, and what signs with it at any place.
struct Signer {
    secret: [u8; 16],
    public: [u8; 32],
}

impl Signer {
    fn new(number: u8) -> Self {
        let [secret, prf, seed] = [1, 2, 3].map(|part| [number ^ (part << 4); 16]);
        let key = SigningKey::<Shake128s>::slh_keygen_internal(&secret, &prf, &seed);
        Self {
            secret,
            public: key.verifying_key().to_bytes()[..].try_into().unwrap(),
        }
    }

    /// All levels of a tree, and the path of one leaf.
    fn path(
        &self,
        (layer, tree, typ, pair): (u32, u64, u32, u32),
        first: u32,
        mut nodes: Vec<Value>,
        leaf: u32,
    ) -> (Vec<u8>, Value) {
        let (mut path, mut at, mut height) = (vec![], leaf as usize, 0);
        while nodes.len() > 1 {
            path.extend(nodes[at ^ 1]);
            (at, height) = (at / 2, height + 1);
            let address = |i: usize| (layer, tree, typ, [pair, height, (first >> height) + i as u32]);
            nodes = nodes
                .chunks(2)
                .enumerate()
                .map(|(i, two)| hash(&self.public[..16], address(i), &two.concat()))
                .collect();
        }
        (path, nodes[0])
    }

    fn sign(&self, r: &[u8; 16], place: Place) -> [u8; SIGNATURE] {
        let seed = &self.public[..16];
        let Place {
            fors,
            mut tree,
            mut leaf,
        } = place;
        let (mut signature, mut roots) = (r.to_vec(), vec![]);
        for (i, index) in fors.into_iter().enumerate() {
            let first = (i as u32) << 12;
            let secret = |j| hash(seed, (0, tree, 6, [leaf, 0, first + j]), &self.secret);
            let leaves = (0..4096)
                .map(|j| hash(seed, (0, tree, 3, [leaf, 0, first + j]), &secret(j)))
                .collect();
            signature.extend(secret(index));
            let (path, root) = self.path((0, tree, 3, leaf), first, leaves, index);
            signature.extend(path);
            roots.extend(root);
        }
        let mut message = hash(seed, (0, tree, 4, [leaf, 0, 0]), &roots);
        for layer in 0..7 {
            let start = |pair, i| hash(seed, (layer, tree, 5, [pair, i, 0]), &self.secret);
            let walk =
                |pair, i, steps| (0..steps).fold(start(pair, i), |x, j| hash(seed, (layer, tree, 0, [pair, i, j]), &x));
            for (i, digit) in digits(&message).into_iter().enumerate() {
                signature.extend(walk(leaf, i as u32, digit));
            }
            let key = |pair| {
                hash(
                    seed,
                    (layer, tree, 1, [pair, 0, 0]),
                    &(0..35).flat_map(|i| walk(pair, i, 15)).collect::<Vec<_>>(),
                )
            };
            let (path, root) = self.path((layer, tree, 2, 0), 0, (0..512).map(key).collect(), leaf);
            signature.extend(path);
            message = root;
            (tree, leaf) = (tree >> 9, (tree % 512) as u32);
        }
        assert_eq!(message, self.public[16..]);
        signature.try_into().unwrap()
    }
}

fn rustcrypto(claim: &Claim, signature: &[u8; SIGNATURE]) -> bool {
    let key = VerifyingKey::<Shake128s>::try_from(&claim[..32]).unwrap();
    Signature::try_from(&signature[..]).is_ok_and(|signature| key.verify(&claim[32..], &signature).is_ok())
}

// ------------------------------------------------------------------------------------------------------------- attempts

/// Whether a proof for `claim` comes out of these hints and the verifier of `program` accepts it.
fn forged(program: &Program, claim: &Claim, witness: &Witness) -> bool {
    prove(program, &[*claim], witness, 1).is_ok_and(|(proof, _)| verify(program, &[*claim], &proof))
}

fn flipped<const N: usize>(bytes: &[u8; N], bit: usize) -> [u8; N] {
    let mut bytes = *bytes;
    bytes[bit / 8] ^= 1 << (bit % 8);
    bytes
}

/// Wrong claims or signatures, each with a name: one bit in every kind of value and in every layer.
fn corruptions(claim: &Claim, signature: &[u8; SIGNATURE]) -> Vec<(String, Claim, [u8; SIGNATURE])> {
    let mut all = vec![];
    for (name, bit) in [
        ("seed", 3),
        ("root", 8 * 16 + 5),
        ("message", 8 * 32),
        ("message's end", 8 * CLAIM - 1),
    ] {
        all.push((name.to_owned(), flipped(claim, bit), *signature));
    }
    let mut at = |name: String, byte: usize| all.push((name, *claim, flipped(signature, 8 * byte + byte % 8)));
    at("randomizer".into(), 7);
    for i in [0, 5, 13] {
        at(format!("FORS secret {i}"), 16 + 208 * i + 3);
        at(format!("FORS path {i}"), 16 + 208 * i + 16 + 90 + i);
    }
    for layer in 0..7 {
        let start = 16 + 14 * 208 + 704 * layer;
        for i in [0, 17, 31, 32, 34] {
            at(format!("layer {layer} chain {i}"), start + 16 * i + 9);
        }
        at(format!("layer {layer} path"), start + 560 + 16 * layer + 1);
    }
    all
}

/// Every wrong statement that a program accepts, with the hints that go with it and with those of the right one.
fn successes(program: &Program, claim: &Claim, signature: &[u8; SIGNATURE]) -> Vec<String> {
    let right = reference(claim, signature);
    let mut found = vec![];
    for (name, claim, signature) in corruptions(claim, signature) {
        let own = reference(&claim, &signature);
        assert!(!own.accepts && !rustcrypto(&claim, &signature), "{name}");
        let streams = witness(&[claim], &[&signature]);
        if forged(program, &claim, &replaced(streams.clone(), own.advice)) {
            found.push(format!("{name}, its own hints"));
        }
        if forged(program, &claim, &replaced(streams, right.advice.clone())) {
            found.push(format!("{name}, the hints of the right one"));
        }
    }
    found
}

/// The streams of a witness, those of `advice` in place of its own of the same name.
fn replaced(witness: Witness, advice: Witness) -> Witness {
    let kept = witness
        .into_iter()
        .filter(|(name, _)| advice.iter().all(|(other, _)| other != name));
    kept.chain(advice.clone()).collect()
}

type Misplaced = (Claim, [u8; SIGNATURE], Vec<(String, Place, [u8; SIGNATURE])>);

/// A claim with its valid right-place signature plus 56 signatures that are right but for one window of the place,
/// which is not the digest's: 42 windows of the FORS leaves and 14 of the layers' leaves.
fn misplaced() -> &'static Misplaced {
    static MADE: std::sync::OnceLock<Misplaced> = std::sync::OnceLock::new();
    MADE.get_or_init(|| {
        let (signer, r) = (Signer::new(5), [9; 16]);
        let claim: Claim = [&signer.public[..], &[0xC3; 32]].concat().try_into().unwrap();
        let right = place(&digest(&claim, &r));
        let right_sig = signer.sign(&r, right);
        assert!(rustcrypto(&claim, &right_sig), "the signer is right");
        let mut places = vec![];
        for m in 0..42 {
            let mut wrong = right;
            wrong.fors[m / 3] ^= 1 << (4 * (2 - m % 3) + m % 4);
            places.push((format!("FORS window {m}"), wrong));
        }
        for bit in [2, 7] {
            places.push((
                format!("layer 0 bit {bit}"),
                Place {
                    leaf: right.leaf ^ 1 << bit,
                    ..right
                },
            ));
        }
        for layer in 1..7 {
            for bit in [layer % 5, 5 + layer % 4] {
                places.push((
                    format!("layer {layer} bit {bit}"),
                    Place {
                        tree: right.tree ^ 1 << (9 * (layer - 1) + bit),
                        ..right
                    },
                ));
            }
        }
        let signed = std::thread::scope(|scope| {
            let threads: Vec<_> = places
                .iter()
                .map(|(_, wrong)| scope.spawn(|| signer.sign(&r, *wrong)))
                .collect();
            threads
                .into_iter()
                .map(|thread| thread.join().unwrap())
                .collect::<Vec<_>>()
        });
        (
            claim,
            right_sig,
            places
                .into_iter()
                .zip(signed)
                .map(|((name, wrong), signature)| (name, wrong, signature))
                .collect(),
        )
    })
}

/// The bits of the digest's second cell that the program sums up, for a place.
fn second_cell(place: Place, digest: &[u8; 32]) -> u128 {
    let mut bytes = *digest;
    for m in 32..42 {
        let nibble = (place.fors[m / 3] >> (8 - 4 * (m % 3)) & 15) as u8;
        bytes[m / 2] = if m.is_multiple_of(2) {
            bytes[m / 2] & 15 | nibble << 4
        } else {
            bytes[m / 2] & 240 | nibble
        };
    }
    let unread = u64::from(digest[21] >> 6) << 54;
    bytes[21..28].copy_from_slice(&(place.tree | unread).to_be_bytes()[1..]);
    let unread = u16::from(digest[28] >> 1) << 9;
    bytes[28..30].copy_from_slice(&(place.leaf as u16 | unread).to_be_bytes());
    u128::from_le_bytes(bytes[16..].try_into().unwrap())
}

/// The wrong places that a program accepts. Tests each misplaced signature with: (1) its own digest-derived hints,
/// (2) the original right-place signature's hints, and (3) the liar's wrong-place hints plus unread-bit compensations.
fn misplaced_successes(program: &Program) -> Vec<String> {
    let (claim, right_sig, signed) = misplaced();
    let right_advice = reference(claim, right_sig).advice;
    let mut found = vec![];
    for (name, wrong, signature) in signed {
        let trace = at_place(claim, signature, *wrong);
        assert!(trace.accepts, "{name}: a right signature at its place");
        let own = reference(claim, signature);
        let accepted = [own.accepts, rustcrypto(claim, signature)];
        assert_eq!(accepted, [false, false], "{name}");
        let streams = witness(&[*claim], &[signature]);
        if forged(program, claim, &replaced(streams.clone(), own.advice)) {
            found.push(format!("{name}, its own hints"));
        }
        if forged(program, claim, &replaced(streams.clone(), right_advice.clone())) {
            found.push(format!("{name}, the hints of the right one"));
        }
        let witness = replaced(streams, trace.advice);
        if forged(program, claim, &witness) {
            found.push(name.clone());
        }
        let digest = digest(claim, &signature[..16]);
        let error = second_cell(*wrong, &digest) ^ u128::from_le_bytes(digest[16..].try_into().unwrap());
        for k in [46, 47, 97, 103, 112, 127] {
            let mut witness = witness.clone();
            let bits = &mut witness.iter_mut().find(|(name, _)| name == "x_bits").unwrap().1[0];
            // (bit + x) 2^k = error, in the field.
            let weight = E::new((1u128 << k) as u64, ((1u128 << k) >> 64) as u64, 0);
            bits[k] += E::new(error as u64, (error >> 64) as u64, 0) * inverse(weight);
            if error != 0 && forged(program, claim, &witness) {
                found.push(format!("{name}, with bit {k}"));
            }
        }
    }
    found
}

/// In the field of 2^192 elements.
fn inverse(x: E) -> E {
    // x^(2^192 - 2)
    let mut power = x;
    let mut product = E::new(1, 0, 0);
    for _ in 1..192 {
        power *= power;
        product *= power;
    }
    assert!(product * x == E::new(1, 0, 0));
    product
}

#[test]
fn no_signature_at_another_place_proves() {
    let (claim, _, signed) = misplaced();
    for (name, _, signature) in signed {
        assert!(!forged(program(), claim, &witness(&[*claim], &[signature])), "{name}");
    }
    let (_, lying) = compile_with_advice(SOURCE);
    assert_eq!(misplaced_successes(&lying), Vec::<String>::new());
}

#[test]
fn accepts_what_the_references_accept() {
    let (claims, signatures) = batch(8);
    for (claim, signature) in claims.iter().zip(&signatures) {
        assert!(reference(claim, signature).accepts && rustcrypto(claim, signature));
    }
    let (proof, _) = prove(
        program(),
        &claims,
        &witness(&claims, &signatures.iter().collect::<Vec<_>>()),
        1,
    )
    .unwrap();
    assert!(verify(program(), &claims, &proof));
    // Another statement, or another proof.
    let mut others = vec![
        claims[..7].to_vec(),
        claims.iter().rev().copied().collect(),
        [&claims[..], &claims[..1]].concat(),
        vec![],
    ];
    for bit in [0, 200, 300, 511] {
        let mut changed = claims.clone();
        changed[3] = flipped(&changed[3], bit);
        others.push(changed);
    }
    for other in others {
        assert!(!verify(program(), &other, &proof));
    }
    for at in (0..proof.len()).step_by(proof.len() / 60) {
        let mut changed = proof.clone();
        changed[at] ^= 1;
        assert!(!verify(program(), &claims, &changed), "byte {at}");
    }
    assert!(!verify(program(), &claims, &proof[..proof.len() - 1]));
}

#[test]
fn the_streams_change_no_instruction() {
    let (_, lying) = compile_with_advice(SOURCE);
    assert_eq!(lying.stacked_bytecode(), program().stacked_bytecode());
    // And with the right hints they prove.
    let (claims, signatures) = batch(1);
    let hints = replaced(
        witness(&claims, &[&signatures[0]]),
        reference(&claims[0], &signatures[0]).advice,
    );
    let (proof, _) = prove(&lying, &claims, &hints, 1).unwrap();
    assert!(verify(program(), &claims, &proof));
}

#[test]
fn no_wrong_signature_proves() {
    let (claims, signatures) = batch(4);
    let (_, lying) = compile_with_advice(SOURCE);
    for (claim, signature) in claims.iter().zip(&signatures) {
        assert_eq!(successes(&lying, claim, signature), Vec::<String>::new());
    }
}

/// The right signature with one hint wrong. Nothing would be forged, but a hint that may be wrong is not pinned.
#[test]
fn no_hint_is_free() {
    let (claims, signatures) = batch(1);
    let (_, lying) = compile_with_advice(SOURCE);
    let right = replaced(
        witness(&claims, &[&signatures[0]]),
        reference(&claims[0], &signatures[0]).advice,
    );
    let mut tried = 0;
    for (stream, (name, entries)) in right.iter().enumerate() {
        // The other streams are the statement and the signature.
        let largest = match name.as_str() {
            "x_fors" | "x_digits" | "x_sums" => 16,
            "leaves" => 32,
            "x_bits" => 0,
            _ => continue,
        };
        for (entry, values) in entries.iter().enumerate() {
            for (at, &expected) in values.iter().enumerate() {
                // The scheme's bits 46, 47, 97 to 103 and 112 on are the ones that the program reads.
                let read = (46..48).contains(&at) || (97..104).contains(&at) || at >= 112;
                let wrong: Vec<E> = if name == "x_bits" {
                    if !read {
                        continue;
                    }
                    let bit = expected.c0;
                    vec![
                        E::new(bit ^ 1, 0, 0),
                        E::new(2, 0, 0),
                        E::new(bit, 1, 0),
                        E::new(bit, 0, 1),
                    ]
                } else {
                    (0..=largest)
                        .step_by(5)
                        .chain([largest - 1])
                        .map(power)
                        .chain([E::new(0, 0, 0), E::new(3, 0, 0)])
                        .collect()
                };
                for wrong in wrong.into_iter().filter(|wrong| *wrong != expected) {
                    let mut hints = right.clone();
                    hints[stream].1[entry][at] = wrong;
                    assert!(!forged(&lying, &claims[0], &hints), "{name} {entry} {at} {wrong:?}");
                    tried += 1;
                }
            }
        }
    }
    println!("{tried} wrong hints");
}

/// `layer` alone, on hinted arguments, used to remove the WOTS+ checksum (`checksum_forgery`).
///
/// - **Public input**: two 16-byte cells `[top, message]` (`top` = computed layer XMSS root, `message` = the 16-byte
///   layer message shown signed).
/// - **Property checked**: `assert rest == sums[0] * sums[1] ** 16 * sums[2] ** 256` binds the WOTS+ checksum digits to
///   `480 - sum(message digits)`, stopping an attacker from incrementing a message digit and advancing its WOTS+ chain
///   while reusing the original checksum.
/// - **Why this cannot be done on the full program**: in the full program every `layer` message is a 16-byte SHAKE256
///   output (`T_k` over the 14 FORS roots at layer 0, or the child layer's XMSS root at layers 1..6), so producing a
///   second valid layer message with one digit incremented and a valid sub-signature beneath it requires inverting
///   SHAKE256.
const LAYER_ALONE: &str = "def main():
    x = StackBuf(6)
    hint_witness(x, \"x\")
    assert log(x[4]) < 32
    assert log(x[5]) < 16
    top = layer(x[0], x[1], x[2], x[3], x[4], x[5])
    public = GEN ** 0
    public[1] = top
    public[GEN] = x[3]
    return
";

fn cell(bytes: &[u8]) -> E {
    let [low, high] = [0, 8].map(|at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()));
    E::new(low, high, 0)
}

/// `source` with `LAYER_ALONE` in place of its `main`.
fn layer_alone(source: &str) -> Program {
    let (before, _) = source.split_once("def main():").unwrap();
    compile_with_advice(&format!("{before}{LAYER_ALONE}")).1
}

/// The streams of `LAYER_ALONE` for one layer's part of a signature.
fn layer_streams(
    seed: &[u8],
    (layer, tree, leaf): (u32, u64, u32),
    message: &Value,
    sums: &[u32; 35],
    part: &[u8],
) -> Witness {
    let all = digits(message);
    let address = [&layer.to_be_bytes()[..], &[0; 4], &tree.to_be_bytes()].concat();
    let x = vec![
        cell(seed),
        cell(&address),
        E::new(u64::from(leaf.swap_bytes()) << 32, 0, 0),
        cell(message),
        power(u64::from(leaf) % 32),
        power(u64::from(leaf) / 32),
    ];
    let cells = |bytes: &[u8]| bytes.chunks(16).map(cell).collect::<Vec<_>>();
    let streams = [
        ("x", x),
        ("wots", cells(&part[..560])),
        ("path", cells(&part[560..])),
        ("x_digits", (0..32).map(|i| power(all[i ^ 1].into())).collect()),
        ("x_sums", [34, 33, 32].map(|i| power(sums[i].into())).to_vec()),
    ];
    streams.map(|(name, entry)| (name.to_owned(), vec![entry])).into()
}

/// The attack that the checksum of WOTS+ stops: from a signature of `message` one of another message, with one digit
/// higher, whose chain anyone can walk on. `lie` keeps the checksum's old digits.
fn checksum_forgery(source: &str, change: bool, lie: bool) -> bool {
    let program = layer_alone(source);
    let (claims, signatures) = batch(1);
    let trace = reference(&claims[0], &signatures[0]);
    let part = &signatures[0][16 + 14 * 208 + 6 * 704..];
    // The top layer: tree 0, whose root is the key's.
    let seed = &claims[0][..16];
    let hints = |name: &str| &trace.advice.iter().find(|(stream, _)| stream == name).unwrap().1;
    let digits_of_top: Vec<u32> = hints("x_digits")[6]
        .iter()
        .map(|x| (0..16).find(|&d| power(d) == *x).unwrap() as u32)
        .collect();
    let mut message = [0; 16];
    for (i, digit) in digits_of_top.iter().enumerate() {
        message[i / 2] |= (*digit as u8) << (4 * (i % 2));
    }
    let leaf = (0..512)
        .find(|&leaf| layer_root(seed, 6, 0, leaf, &message, part) == claims[0][16..32])
        .unwrap();
    let mut part = part.to_vec();
    let before = digits(&message);
    if change {
        let i = (0..32).find(|&i| before[i] < 15).unwrap();
        let start: Value = part[16 * i..][..16].try_into().unwrap();
        let next = hash(seed, (6, 0, 0, [leaf, i as u32, before[i]]), &start);
        part[16 * i..][..16].copy_from_slice(&next);
        message[i / 2] += if i.is_multiple_of(2) { 16 } else { 1 };
    }
    let after = digits(&message);
    let sums = if lie { before } else { after };
    let streams = layer_streams(seed, (6, 0, leaf), &message, &sums, &part);
    let public = [cell(&claims[0][16..32]), cell(&message)];
    dispatch::TieredProver::prove(&program, &streams, public, 1).is_ok_and(|(proof, _)| {
        let public = lean_vm_core::cpu::public_input_bytes(&public.map(Into::into));
        verifier::verify_execution(program.bytecode(), &public, &proof).is_ok()
    })
}

#[test]
fn the_checksum_stops_a_higher_digit() {
    assert!(checksum_forgery(SOURCE, false, false), "the right signature");
    assert!(!checksum_forgery(SOURCE, true, false));
    assert!(!checksum_forgery(SOURCE, true, true));
}

fn empty_batch_forgery(source: &str) -> bool {
    let prog = compile(source);
    let streams: Witness = vec![("count".to_owned(), vec![vec![power(0)]])];
    prove(&prog, &[], &streams, 1)
        .is_ok_and(|(proof, _)| verifier::verify_execution(prog.bytecode(), &statement(&[]), &proof).is_ok())
}

#[test]
fn empty_batch_is_rejected_in_circuit() {
    assert!(!empty_batch_forgery(SOURCE));
}

fn fn_range(prog: &Program, name: &str) -> (u32, u32) {
    prog.fn_ranges
        .iter()
        .find(|(n, _, _)| n == name)
        .map(|&(_, entry, len)| (entry, len))
        .unwrap_or_else(|| panic!("missing function {name}"))
}

fn witness_base(prog: &Program, entry: u32, len: u32, stream: &str) -> u32 {
    for pc in entry..entry + len {
        if let Some(hints) = prog.hints.get(&pc) {
            for hint in hints {
                if let RHint::WitnessStack { name, base, .. } = hint
                    && name == stream
                {
                    return *base;
                }
            }
        }
    }
    panic!("missing WitnessStack {stream} in {entry}..{}", entry + len);
}

fn find_table_deref(prog: &Program, entry: u32, len: u32, src_cell: u32) -> u32 {
    for pc in entry..entry + len - 1 {
        if let Op::Deref {
            o1,
            o2,
            mode: DerefMode::Cell,
            ..
        } = prog.prog[pc as usize]
            && o1 == src_cell
            && matches!(prog.prog[pc as usize + 1], Op::Jump { .. })
        {
            return o2;
        }
    }
    panic!("missing match jump-table DEREF for cell {src_cell}");
}

fn allocs_in_range(prog: &Program, entry: u32, len: u32) -> Vec<u32> {
    let mut sizes = vec![];
    for pc in entry..entry + len {
        if let Some(hints) = prog.hints.get(&pc) {
            for hint in hints {
                if let RHint::Alloc { size, .. } = hint {
                    sizes.push(*size);
                }
            }
        }
    }
    sizes
}

/// Frame pointers of `verify` and its 7th `layer` call (index 6) for a 1-claim batch.
fn frame_pointers_for_one_claim(prog: &Program) -> (u32, u32) {
    let (m_entry, m_len) = fn_range(prog, "main");
    let mut loop_alloc = None;
    for pc in m_entry..m_entry + m_len {
        if let Some(hints) = prog.hints.get(&pc) {
            for hint in hints {
                if let RHint::AllocFrames { size, tail, .. } = hint {
                    assert!(loop_alloc.is_none());
                    loop_alloc = Some(*size + *tail);
                }
            }
        }
    }
    let loop_total = loop_alloc.expect("AllocFrames in main");
    // `chained = HeapBuf(count * count * GEN**2)` allocates 4 cells for count = g^1.
    let fp_verify = prog.main_frame + 4 + loop_total;

    let (v_entry, v_len) = fn_range(prog, "verify");
    let fors_fns: Vec<_> = prog
        .fn_ranges
        .iter()
        .filter(|(n, _, _)| n.starts_with("fors_tree"))
        .collect();
    assert_eq!(fors_fns.len(), 14);
    for &(_, f_entry, f_len) in fors_fns {
        assert!(allocs_in_range(prog, f_entry, f_len).is_empty());
    }
    let (l_entry, l_len) = fn_range(prog, "layer");
    assert!(allocs_in_range(prog, l_entry, l_len).is_empty());

    // The loop body has the sole `Alloc` outside `verify` (for `verify`'s frame); `verify` allocates 14 `fors_tree` + 7
    // `layer` frames.
    let non_verify_allocs: Vec<u32> = prog
        .fn_ranges
        .iter()
        .filter(|(n, _, _)| n != "verify")
        .flat_map(|&(_, e, l)| allocs_in_range(prog, e, l))
        .collect();
    assert_eq!(non_verify_allocs.len(), 1);
    let verify_frame_size = non_verify_allocs[0];
    let verify_callees = allocs_in_range(prog, v_entry, v_len);
    assert_eq!(verify_callees.len(), 14 + 7);
    let fp_layer6 = fp_verify + verify_frame_size + verify_callees[..14 + 6].iter().sum::<u32>();
    (fp_verify, fp_layer6)
}

fn pow_256(mut x: E) -> E {
    for _ in 0..8 {
        x *= x;
    }
    x
}

/// Out-of-bounds `match` jump-table forgeries for an arbitrary unsigned claim against the five `match` scrutinee range
/// checks (`leaves[2*u]`, `leaves[2*u+1]`, `fors`, `digits`, `sums`).
fn jump_table_forgeries(source: &str) -> Vec<String> {
    let (real, lying) = compile_with_advice(source);
    let (fp_verify, fp_layer6) = frame_pointers_for_one_claim(&real);
    let (v_entry, v_len) = fn_range(&real, "verify");
    let v_ret_pc = v_entry + v_len - 1;
    let (l_entry, l_len) = fn_range(&real, "layer");
    let l_ret_pc = l_entry + l_len - 1;

    let unsigned: Claim = [0x42; CLAIM];
    let dummy_sig = [0u8; SIGNATURE];
    let mut found = vec![];

    // 1 & 2: `leaves[2*u]` and `leaves[2*u+1]` (real program, no ADVICE needed).
    let leaves_base = witness_base(&real, v_entry, v_len, "leaves");
    for (idx, holder, label) in [
        (0u32, 2u32, "leaves[0] jump table"),
        (1u32, 3u32, "leaves[1] jump table"),
    ] {
        let table_o2 = find_table_deref(&real, v_entry, v_len, leaves_base + idx);
        let target_cell = fp_verify + leaves_base + holder;
        let mut w = witness(&[unsigned], &[&dummy_sig]);
        w.retain(|(n, _)| matches!(n.as_str(), "count" | "claims" | "r" | "leaves"));
        let leaves = &mut w.iter_mut().find(|(n, _)| n == "leaves").unwrap().1[0];
        leaves[idx as usize] = power(u64::from(target_cell)) * inverse(power(u64::from(table_o2)));
        leaves[holder as usize] = power(u64::from(v_ret_pc));
        if prove(&real, &[unsigned], &w, 1).is_ok_and(|(proof, _)| verify(&real, &[unsigned], &proof)) {
            found.push(label.to_owned());
        }
    }

    // 3: `fors` (`x_fors[1]` dispatched first at `m = 0`), hijacking `verify` to its return.
    let fors_base = witness_base(&lying, v_entry, v_len, "x_fors");
    let fors_o2 = find_table_deref(&lying, v_entry, v_len, fors_base + 1);
    let mut w = witness(&[unsigned], &[&dummy_sig]);
    w.retain(|(n, _)| matches!(n.as_str(), "count" | "claims" | "r"));
    let mut x_fors = vec![power(0); 42];
    x_fors[0] = power(u64::from(v_ret_pc));
    x_fors[1] = power(u64::from(fp_verify + fors_base)) * inverse(power(u64::from(fors_o2)));
    w.push(("x_fors".to_owned(), vec![x_fors]));
    if prove(&lying, &[unsigned], &w, 1).is_ok_and(|(proof, _)| verify(&real, &[unsigned], &proof)) {
        found.push("x_fors jump table".to_owned());
    }

    // 4 & 5: `digits` and `sums` in `layer` (on layer 6, returning early so `assert cur == root` back-solves `cur`).
    let trace = reference(&unsigned, &dummy_sig);
    let base_w = replaced(witness(&[unsigned], &[&dummy_sig]), trace.advice);
    let wots_base = witness_base(&lying, l_entry, l_len, "wots");
    let digits_base = witness_base(&lying, l_entry, l_len, "x_digits");
    let sums_base = witness_base(&lying, l_entry, l_len, "x_sums");

    // 4: `digits[1]` (dispatched first at `i = 0`) jumps to `l_ret_pc` stored in `wots[0]`.
    {
        let digits_o2 = find_table_deref(&lying, l_entry, l_len, digits_base + 1);
        let target_cell = fp_layer6 + wots_base;
        let mut w = base_w.clone();
        w.iter_mut().find(|(n, _)| n == "path").unwrap().1.truncate(6);
        w.iter_mut().find(|(n, _)| n == "wots").unwrap().1[6][0] = power(u64::from(l_ret_pc));
        let d1 = power(u64::from(target_cell)) * inverse(power(u64::from(digits_o2)));
        let mut d_entry = vec![power(0); 32];
        d_entry[1] = d1;
        d_entry[0] = power(480) * inverse(d1);
        w.iter_mut().find(|(n, _)| n == "x_digits").unwrap().1[6] = d_entry;
        w.iter_mut().find(|(n, _)| n == "x_sums").unwrap().1[6] = vec![power(0); 3];
        if prove(&lying, &[unsigned], &w, 1).is_ok_and(|(proof, _)| verify(&real, &[unsigned], &proof)) {
            found.push("x_digits jump table".to_owned());
        }
    }

    // 5: `sums[2]` (dispatched first at `i = 0`) jumps to `l_ret_pc` stored in `wots[32]`.
    {
        let sums_o2 = find_table_deref(&lying, l_entry, l_len, sums_base + 2);
        let target_cell = fp_layer6 + wots_base + 32;
        let mut w = base_w;
        w.iter_mut().find(|(n, _)| n == "path").unwrap().1.truncate(6);
        w.iter_mut().find(|(n, _)| n == "wots").unwrap().1[6][32] = power(u64::from(l_ret_pc));
        let honest_sums = w.iter().find(|(n, _)| n == "x_sums").unwrap().1[6].clone();
        let s1_pow16 = {
            let mut p = honest_sums[1];
            for _ in 0..4 {
                p *= p;
            }
            p
        };
        let rest = honest_sums[0] * s1_pow16 * pow_256(honest_sums[2]);
        let s2 = power(u64::from(target_cell)) * inverse(power(u64::from(sums_o2)));
        let s0 = rest * inverse(pow_256(s2));
        w.iter_mut().find(|(n, _)| n == "x_sums").unwrap().1[6] = vec![s0, power(0), s2];
        if prove(&lying, &[unsigned], &w, 1).is_ok_and(|(proof, _)| verify(&real, &[unsigned], &proof)) {
            found.push("x_sums jump table".to_owned());
        }
    }

    found
}

#[test]
fn no_jump_table_forgery_on_real_program() {
    assert_eq!(jump_table_forgeries(SOURCE), Vec::<String>::new());
}

/// Without any one of its soundness checks the program lets an attack through that the tests above make. So they see
/// what each check is for, and every check is needed.
#[test]
fn every_check_is_needed_and_tested() {
    let (claims, signatures) = batch(1);
    let lines: Vec<&str> = SOURCE.lines().collect();
    let mut capacity_checks = 0;
    for (number, line) in lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim_start().starts_with("assert "))
    {
        let mut without = lines.clone();
        // Not removed, because a loop must not become empty.
        let indent = &line[..line.len() - line.trim_start().len()];
        let nothing = format!("{indent}none = 0");
        without[number] = &nothing;
        let without = without.join("\n") + "\n";
        let (_, program) = compile_with_advice(&without);
        let mut found = successes(&program, &claims[0], &signatures[0]);
        found.extend(misplaced_successes(&program));
        if checksum_forgery(&without, true, true) {
            found.push("a higher digit".into());
        }
        found.extend(jump_table_forgeries(&without));
        if empty_batch_forgery(&without) {
            found.push("empty batch (count = g^0)".into());
        }
        println!(
            "line {}: {}\n    {} attacks: {}",
            number + 1,
            line.trim(),
            found.len(),
            found.first().map_or("", |s| s)
        );
        if line.trim() == "assert log(count) < MAX_COUNT + 1" {
            // Capacity / fail-fast bound: host `verify` checks `1..=MAX_COUNT` and loop termination already caps
            // `count` within leanVM's JUMP table limit.
            capacity_checks += 1;
        } else {
            assert!(
                !found.is_empty(),
                "removing soundness check on line {} ({}) was not caught by any attack",
                number + 1,
                line.trim()
            );
        }
    }
    assert_eq!(capacity_checks, 1);
}

/// The program itself refuses 1,025 signatures, before anything else that is wrong with them. Without its bound it goes on
/// to the last signature, which has no right root, so nothing is proved here.
#[test]
fn the_program_refuses_a_signature_too_many() {
    let (claims, mut signatures) = batch(1);
    let claims = vec![claims[0]; MAX_COUNT + 1];
    let right = signatures[0];
    signatures[0] = flipped(&right, 8 * SIGNATURE - 1);
    let mut all = vec![&right; MAX_COUNT];
    all.push(&signatures[0]);
    let streams = witness(&claims, &all);
    let bound = "    assert log(count) < MAX_COUNT + 1\n";
    assert_eq!(SOURCE.matches(bound).count(), 1);
    let without = compile(&SOURCE.replace(bound, "    none = 0\n"));
    let [refused, went_on] = [program(), &without].map(|program| prove(program, &claims, &streams, 1).unwrap_err());
    println!("with the bound: {refused}\nwithout it: {went_on}");
    assert!(
        refused.contains("main (line 377)"),
        "expected failure at line 377: {refused}"
    );
    assert!(
        went_on.contains("verify (line 371)"),
        "expected continuation to verify line 371: {went_on}"
    );
    assert_ne!(refused, went_on);
}

#[test]
fn the_host_refuses_counts_out_of_range() {
    assert!(!verify(program(), &[], &[]));
    assert!(!verify(program(), &vec![[0; CLAIM]; MAX_COUNT + 1], &[]));
}

/// The rows of every table and the memory of a run.
fn size(stats: &Stats) -> Vec<u64> {
    let rows = stats.table_heights.iter().map(|&rows| rows as u64);
    rows.chain([stats.memory_used as u64]).collect()
}

/// 1,024 signatures fit one proof of leanVM, whatever they are.
///
/// The work depends on the signature through the lengths of its WOTS+ chains. They are longest, 510 steps in a layer,
/// for a message of zeros. So each layer of a real signature is measured alone, with its message and with zeros, and the
/// difference is added to the measured signature. What is left of the choices, the order of two nodes in a hash and the
/// constants of an index, is covered by the largest of 16 signatures in every table, and then by one part in a hundred.
#[test]
fn the_largest_batch_fits_leanvm() {
    let alone = layer_alone(SOURCE);
    let (claims, signatures) = batch(16);
    let mut worst = vec![];
    for (claim, signature) in claims.iter().zip(&signatures) {
        let (_, stats) = prove(program(), &[*claim], &witness(&[*claim], &[signature]), 1).unwrap();
        let mut one = size(&stats);
        let trace = reference(claim, signature);
        let Place { mut tree, mut leaf, .. } = place(&digest(claim, &signature[..16]));
        for (layer, part) in signature[16 + 14 * 208..].chunks(704).enumerate() {
            let measure = |message: &Value| {
                let layer = (layer as u32, tree, leaf);
                let root = layer_root(&claim[..16], layer.0, tree, leaf, message, part);
                let streams = layer_streams(&claim[..16], layer, message, &digits(message), part);
                let public = [cell(&root), cell(message)];
                size(&dispatch::TieredProver::prove(&alone, &streams, public, 1).unwrap().1)
            };
            let [longest, own] = [[0; 16], trace.messages[layer]].map(|message| measure(&message));
            for (sum, (longest, own)) in one.iter_mut().zip(longest.iter().zip(own)) {
                *sum = (*sum + longest).checked_sub(own).unwrap();
            }
            (tree, leaf) = (tree >> 9, (tree % 512) as u32);
        }
        worst.push(one);
    }
    let largest: Vec<u64> = (0..worst[0].len())
        .map(|at| worst.iter().map(|one| one[at]).max().unwrap())
        .collect();
    println!("a signature takes at most {largest:?}, the last is memory");
    // The hashes can be counted: the claim, the message, FORS with its key, then chains, keys and paths of 7 layers.
    assert_eq!(
        largest[verifier::layout::OP_KECCAK],
        1 + 1 + 14 * 13 + 3 + 7 * (510 + 5 + 9)
    );
    let all: Vec<u64> = (largest.iter().enumerate())
        .map(|(table, rows)| {
            rows * MAX_COUNT as u64 * if table == verifier::layout::OP_KECCAK { 100 } else { 101 } / 100
        })
        .collect();
    let (memory, rows) = all.split_last().unwrap();
    let log_memory = u64::from(memory.next_power_of_two().trailing_zeros());
    // It checks the limits of the memory and of every table.
    let layout = verifier::layout::build_layout(program().bytecode(), log_memory, rows).unwrap();
    println!("1,024 of them: memory 2^{log_memory}, committed 2^{}", layout.stack_log);
    assert!(layout.stack_log <= verifier::layout::MAX_STACKED_LOG);
}

/// The public input for 1 and 2 claims, from tests/statement.py, which shares no code with leanVM.
#[test]
fn the_statement_has_known_answers() {
    let claims: Vec<Claim> = (0..2).map(|k| std::array::from_fn(|at| (64 * k + at) as u8)).collect();
    let hex = |bytes: [u8; 32]| bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
    let known: Vec<&str> = include_str!("statement.txt").lines().collect();
    assert_eq!([1, 2].map(|n| hex(statement(&claims[..n]))).to_vec(), known);
}

/// Signatures with every index at both of its ends, and with the bits that the scheme does not read all
/// zero and all one. The key's owner may choose the randomizer, so the digests are found by trying.
#[test]
fn accepts_the_edges() {
    let signer = Signer::new(7);
    let claim: Claim = [&signer.public[..], &[0x96; 32]].concat().try_into().unwrap();
    // The 25 bits that the scheme does not read.
    let unread = |d: &[u8; 32]| [d[21] >> 6, d[28] >> 1, d[30], d[31]];
    type Wanted = Box<dyn Fn(&[u8; 32]) -> bool + Sync>;
    let mut wanted: Vec<Wanted> = vec![];
    for end in [0, 4095] {
        wanted.extend((0..14).map(|i| Box::new(move |d: &[u8; 32]| place(d).fors[i] == end) as Wanted));
    }
    let leaf = |d: &[u8; 32], layer: u32| match layer {
        0 => u64::from(place(d).leaf),
        _ => place(d).tree >> (9 * (layer - 1)) & 511,
    };
    for end in [0, 511] {
        wanted.extend((0..7).map(|layer| Box::new(move |d: &[u8; 32]| leaf(d, layer) == end) as Wanted));
    }
    wanted.push(Box::new(move |d| unread(d) == [0; 4]));
    wanted.push(Box::new(move |d| unread(d) == [3, 127, 255, 255]));

    let threads = std::thread::available_parallelism().unwrap().get() as u128;
    // Deterministic parallel block search: always returns the smallest matching `r` regardless of core count or
    // thread scheduling.
    const BLOCK: u128 = 16_384;
    let find = |wanted: &Wanted| {
        let mut base = 0u128;
        loop {
            let chunk = BLOCK.div_ceil(threads);
            let best = std::thread::scope(|scope| {
                let handles: Vec<_> = (0..threads)
                    .map(|t| {
                        let start = base + t * chunk;
                        let end = (start + chunk).min(base + BLOCK);
                        scope.spawn(move || (start..end).find(|&r| wanted(&digest(&claim, &r.to_le_bytes()))))
                    })
                    .collect();
                handles.into_iter().filter_map(|h| h.join().unwrap()).min()
            });
            if let Some(r) = best {
                return r.to_le_bytes();
            }
            base += BLOCK;
        }
    };
    let randomizers: Vec<[u8; 16]> = wanted.iter().map(find).collect();
    let signatures: Vec<[u8; SIGNATURE]> = std::thread::scope(|scope| {
        let sign = |r: &[u8; 16]| signer.sign(r, place(&digest(&claim, r)));
        let threads: Vec<_> = randomizers.iter().map(|r| scope.spawn(move || sign(r))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });

    // What is covered is counted from the signatures, not from what was asked for.
    let digests: Vec<_> = signatures
        .iter()
        .map(|signature| digest(&claim, &signature[..16]))
        .collect();
    let messages: Vec<_> = signatures
        .iter()
        .map(|signature| reference(&claim, signature).messages)
        .collect();
    for end in [0, 1] {
        for i in 0..14 {
            assert!(
                digests.iter().any(|d| place(d).fors[i] == [0, 4095][end]),
                "FORS index {i}, end {end}"
            );
        }
        for layer in 0..7 {
            assert!(
                digests.iter().any(|d| leaf(d, layer) == [0, 511][end]),
                "leaf {layer}, end {end}"
            );
            let digit = |message: &Value| digits(message)[..32].contains(&[0, 15][end]);
            assert!(
                messages.iter().any(|all| digit(&all[layer as usize])),
                "digits of layer {layer}, end {end}"
            );
        }
        assert!(
            digests.iter().any(|d| unread(d) == [[0; 4], [3, 127, 255, 255]][end]),
            "unread bits, end {end}"
        );
    }

    let claims = vec![claim; signatures.len()];
    for signature in &signatures {
        assert!(reference(&claim, signature).accepts && rustcrypto(&claim, signature));
    }
    let (proof, _) = prove(
        program(),
        &claims,
        &witness(&claims, &signatures.iter().collect::<Vec<_>>()),
        1,
    )
    .unwrap();
    assert!(verify(program(), &claims, &proof));
    println!("{} signatures at the edges", signatures.len());
}

#[test]
#[should_panic(expected = "claims and signatures count mismatch")]
fn witness_rejects_mismatched_lengths() {
    let claim = [0u8; CLAIM];
    witness(&[claim], &[]);
}

/// The program that was reviewed and measured (README.md). Its identity is the hash that seeds Fiat-Shamir.
#[test]
fn the_program_is_the_reviewed_one() {
    let digest: String = (program().bytecode().fiat_shamir_iv().iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert_eq!(
        digest,
        "549abcfe53e227b6ec2211cc1fdf2b9d4299b24eb0174c13fa9511773b9ce166"
    );
}
