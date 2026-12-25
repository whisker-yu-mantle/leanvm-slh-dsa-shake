from snark_lib import *

# Batch verification of SLH-DSA-SHAKE-128s (FIPS 205 Algorithm 24, pure, empty context, 32-byte messages) for leanVM.
#
# The public input is a Keccak-256 chain over the claims: the start is DOMAIN and g^count, and each step hashes the
# digest so far and one claim. The program shows that for every claim of the chain the prover knows a signature.
#
# Every value of the scheme has 16 bytes, one cell of memory. A cell is read little endian, its first byte the lowest.
# F, H and T_l are SHAKE256(PK.seed | ADRS | M) cut to 16 bytes. PK.seed is a message's cell 0, ADRS its cells 1 (the
# layer and the tree) and 2 (the type, the key pair and the last two words), and M starts at cell 3.
#
# KECCAK proves that a cell which it reads is below 2^128, so every cell of a claim or a signature is 16 bytes.

# "SLH-DSA-SHAKE128", little endian.
DOMAIN = 74697381934986120139733122502544084051
# Pinned by `verify_enforces_batch_bounds`: 1,024 worst-case signatures stay within leanVM's `MAX_STACKED_LOG = 30`.
MAX_COUNT = 1024

# SHAKE's padding: its first byte, and its last bit in lane 16, the low limb of a one-block message's cell 8.
PAD = 31
CLOSE = 9223372036854775808

# An address's type, in cell 2.
WOTS_PK = 16777216
TREE = 33554432
FORS_TREE = 50331648
FORS_ROOTS = 67108864

# 14 FORS trees of height 12, 7 layers of height 9, 32 + 3 WOTS chains of 16 values.


@inline
def adr(high: Const, low: Const):
    # The last two words of an address, big endian: `high` the chain or the height, below 2^8, and `low` the step or the
    # index, below 2^16. The words of numbers without a bit in common add up.
    return const(high * 2 ** 88 + low // 256 * 2 ** 112 + low % 256 * 2 ** 120)


@inline
def key_pair(v: Const):
    # The key pair v of an address, big endian, below 2^9.
    return const(v // 256 * 2 ** 48 + v % 256 * 2 ** 56)


@inline
def nibble(v: Const, m: Const, c: Const):
    # Nibble m of a string, the high one of a byte first, at value v: its part of the string's cell c.
    part = 0
    if const(m // 32 == c):
        part = const(v * 2 ** (4 * (m % 32 + 1 - 2 * (m % 2))))
    return part


@inline
def last_block(state, m0, m1, m2, m3, m4):
    # The last block of a longer hash, from the state before it: the cells m0 to m4, the last with SHAKE's padding byte.
    # Returns the first 16 bytes of the output.
    tail = [state[4] + m4, state[5], state[6], state[7]]
    out = StackBuf(2)
    keccak_row([state[0] + m0, state[1] + m1, state[2] + m2, state[3] + m3, tail[0], tail[1], tail[2], tail[3], state[8] + CLOSE], out, cap=state[9:13], two=1)
    return out[0]


# ---------------------------------------------------------------------------------------------------------- hash trees


@inline
def node(seed, a, b, cur, sib, bit: Const):
    # The parent of `cur` and its sibling, the left one by `bit`, under the address cells a and b.
    tail = StackBuf(4)
    out = StackBuf(2)
    if const(bit == 0):
        left = cur
        tail[0] = sib
    else:
        left = sib
        tail[0] = cur
    tail[1] = PAD
    tail[2] = 0
    tail[3] = 0
    keccak_row([seed, a, b, left, tail[0], tail[1], tail[2], tail[3], CLOSE], out, two=1)
    return out[0]


@inline
def fors_high(q, v: Const):
    # The top nibble v of a leaf's index in the index of its node at each height below 9.
    for z in unroll(0, 9):
        part = adr(0, v * 2 ** (8 - z))
        q[z] = part
    return 0


@inline
def fors_middle(q, v: Const):
    # The same for the middle nibble and the heights below 5.
    for z in unroll(0, 5):
        part = adr(0, v * 2 ** (4 - z))
        q[z] = part
    return 0


@inline
def fors_climb_low(seed, a, q, pad, sig, ch: Const, v: Const):
    # From the secret of tree ch to the node at height 4. The leaf's index ends in the nibble v.
    word = q[0] + adr(0, ch * 4096 + v)
    out = StackBuf(2)
    keccak_row([seed, a, word, sig[0], pad[0], pad[1], pad[2], pad[3], CLOSE], out, two=1)
    cur = out[0]
    for z in unroll(1, 5):
        word = q[z] + adr(z, ch * 2 ** (12 - z) + v // 2 ** z)
        cur = node(seed, a, word, cur, sig[z], v // 2 ** (z - 1) % 2)
    return cur


@inline
def fors_climb_middle(seed, a, q, cur, sig, ch: Const, v: Const):
    for z in unroll(5, 9):
        word = q[z] + adr(z, ch * 2 ** (12 - z) + v // 2 ** (z - 4))
        cur = node(seed, a, word, cur, sig[z], v // 2 ** (z - 5) % 2)
    return cur


@inline
def fors_climb_high(seed, a, base, cur, sig, ch: Const, v: Const):
    for z in unroll(9, 13):
        word = base + adr(z, ch * 2 ** (12 - z) + v // 2 ** (z - 8))
        cur = node(seed, a, word, cur, sig[z], v // 2 ** (z - 9) % 2)
    return cur


def fors_tree(seed, a, kp, high, middle, low, ch: Const):
    # The root of FORS tree ch over the leaf that the three nibbles name, each below 16 by its caller.
    sig = StackBuf(13)
    hint_witness(sig, "fors")
    pad = [PAD, 0, 0, 0]
    base = kp + FORS_TREE
    from_high = StackBuf(9)
    done = match(log(high), range(0, 16), lambda v: fors_high(from_high, v))
    from_middle = StackBuf(5)
    done = match(log(middle), range(0, 16), lambda v: fors_middle(from_middle, v))
    q = StackBuf(9)
    for z in unroll(0, 5):
        q[z] = base + from_high[z] + from_middle[z]
    for z in unroll(5, 9):
        q[z] = base + from_high[z]
    cur = match(log(low), range(0, 16), lambda v: fors_climb_low(seed, a, q, pad, sig, ch, v))
    cur = match(log(middle), range(0, 16), lambda v: fors_climb_middle(seed, a, q, cur, sig, ch, v))
    cur = match(log(high), range(0, 16), lambda v: fors_climb_high(seed, a, base, cur, sig, ch, v))
    return cur


# --------------------------------------------------------------------------------------------------------------- WOTS+


@inline
def chain(seed, a, ja, pad, sig, pk, i: Const, d: Const):
    # Chain i from its digit d to its end, which is cell 3 + i of the key's message.
    cur = sig[i]
    if const(d != 15):
        word_i = adr(i, 0)
        for j in unroll(d, 15):
            word = ja[j] + word_i
            out = StackBuf(2)
            keccak_row([seed, a, word, cur, pad[0], pad[1], pad[2], pad[3], CLOSE], out, two=1)
            cur = out[0]
    pk[3 + i] = cur
    return 0


@inline
def message_chain(seed, a, ja, pad, sig, pk, signed, i: Const, d: Const):
    done = chain(seed, a, ja, pad, sig, pk, i, d)
    return signed + nibble(d, i, 0)


@inline
def path_high(q, v: Const):
    # The top four bits v of a leaf's index in the index of its node at each height from 1 to 5.
    for z in unroll(1, 6):
        part = adr(0, v * 2 ** (5 - z))
        q[z] = part
    return 0


@inline
def climb_low(seed, a, q, cur, sib, v: Const):
    for z in unroll(1, 6):
        word = q[z] + TREE + adr(z, v // 2 ** z)
        cur = node(seed, a, word, cur, sib[z - 1], v // 2 ** (z - 1) % 2)
    return cur


@inline
def climb_high(seed, a, cur, sib, v: Const):
    for z in unroll(6, 10):
        word = const(TREE + z * 2 ** 88 + v // 2 ** (z - 5) * 2 ** 120)
        cur = node(seed, a, word, cur, sib[z - 1], v // 2 ** (z - 6) % 2)
    return cur


def layer(seed, a, kp, message, low, high):
    # The root of the tree a whose key pair kp signs `message`. `low`, below 32, and `high`, below 16, are the leaf's
    # index in the exponent; the caller shows that they agree with kp.
    sig = StackBuf(35)
    hint_witness(sig, "wots")
    # The digits of the message, each in the exponent. Digit i is window i ^ 1 of the cell.
    digits = StackBuf(32)
    hint_windows_exponent(digits, message, 0, 4, 32)
    product = digits[0]
    for i in unroll(0, 32):
        assert log(digits[i]) < 16
        if const(i != 0):
            product = product * digits[i]
    # The checksum 480 - sum has three digits, the lowest first.
    rest = GEN ** 480 / product
    sums = StackBuf(3)
    hint_decompose_digits_exponent(sums, rest, 12, 3, 4, 0)
    for i in unroll(0, 3):
        assert log(sums[i]) < 16
    assert rest == sums[0] * sums[1] ** 16 * sums[2] ** 256

    pad = [PAD, 0, 0, 0]
    ja = StackBuf(15)
    ja[0] = kp
    for j in unroll(1, 15):
        ja[j] = kp + adr(0, j)
    # The key's message: 38 cells, four blocks of 136 bytes and 64 bytes more.
    pk = StackBuf(38)
    pk[0] = seed
    pk[1] = a
    pk[2] = kp + WOTS_PK
    signed = 0
    for i in unroll(0, 32):
        signed = match(log(digits[i + 1 - 2 * (i % 2)]), range(0, 16), lambda d: message_chain(seed, a, ja, pad, sig, pk, signed, i, d))
    assert signed == message
    for i in unroll(0, 3):
        done = match(log(sums[2 - i]), range(0, 16), lambda d: chain(seed, a, ja, pad, sig, pk, 32 + i, d))
    state = StackBuf(13)
    keccak_cells(pk[0:34], state, final=0)
    leaf = last_block(state, pk[34], pk[35], pk[36], pk[37], PAD)

    sib = StackBuf(9)
    hint_witness(sib, "path")
    q = StackBuf(6)
    done = match(log(high), range(0, 16), lambda v: path_high(q, v))
    cur = match(log(low), range(0, 32), lambda v: climb_low(seed, a, q, leaf, sib, v))
    cur = match(log(high), range(0, 16), lambda v: climb_high(seed, a, cur, sib, v))
    return cur


# ------------------------------------------------------------------------------------------------- the message's digest


@inline
def digest_bits(v: Const, t: Const, n: Const):
    # The n bits of v as the bits t, t + 1, ... of the tree's index: their part of the digest's second cell, whose bytes
    # 5 to 11 are the index, big endian.
    part = 0
    for r in unroll(0, n):
        part = const(part + v // 2 ** r % 2 * 2 ** (8 * (11 - (t + r) // 8) + (t + r) % 8))
    return part


@inline
def tree_bits(v: Const, t: Const, n: Const):
    # The same bits as the bits t, t + 1, ... of an address's tree, big endian in cell 1.
    part = 0
    for r in unroll(0, n):
        part = const(part + v // 2 ** r % 2 * 2 ** (64 + 8 * (7 - (t + r) // 8) + (t + r) % 8))
    return part


@inline
def index_window(trees, u: Const, w: Const, n: Const, v: Const):
    # Window w, n bits, of the leaf of layer u > 0. The leaf is the bits 9 (u - 1) on of the tree's index, and so is a
    # part of the tree of every layer j below u. Returns its part of the digest and of the leaf's key pair.
    for j in unroll(0, u):
        part = tree_bits(v, 9 * (u - 1 - j) + 5 * w, n)
        trees[12 * j + 2 * (u - 1) + w] = part
    return digest_bits(v, 9 * (u - 1) + 5 * w, n), key_pair(v * 2 ** (5 * w))


@inline
def leaf_window(w: Const, v: Const):
    # The same for the bottom layer's leaf: bytes 12 and 13 of the digest's second cell, big endian.
    leaf = const(v * 2 ** (5 * w))
    return const(leaf // 256 * 2 ** 96 + leaf % 256 * 2 ** 104), key_pair(leaf)


@inline
def digest_nibble(c0, c1, m: Const, v: Const):
    return c0 + nibble(v, m, 0), c1 + nibble(v, m, 1)


def verify(seed, root, m0, m1, m2):
    # m0, m1 and m2 are 0 | 0 | M in cells: FIPS 205's framing of a message M with an empty context.
    r = hint_witness("r")
    d = StackBuf(2)
    framed = [m1, m2 + 2031616, 0, 0]
    keccak_row([r, seed, root, m0, framed[0], framed[1], framed[2], framed[3], CLOSE], d, two=1)

    # 21 bytes name the FORS leaves, 12 bits a tree, the high bit first.
    fors = StackBuf(42)
    hint_windows_exponent(fors, d[0], 0, 4, 32)
    hint_windows_exponent(fors, d[1], 0, 4, 10, 32)
    sum0 = 0
    sum1 = 0
    for m in unroll(0, 42):
        assert log(fors[m + 1 - 2 * (m % 2)]) < 16
        sum0, sum1 = match(log(fors[m + 1 - 2 * (m % 2)]), range(0, 16), lambda v: digest_nibble(sum0, sum1, m, v))

    # The leaf of each layer, the bottom one first: its low five bits, then its high four.
    leaves = StackBuf(14)
    hint_witness(leaves, "leaves")
    for u in unroll(0, 7):
        assert log(leaves[2 * u]) < 32
        assert log(leaves[2 * u + 1]) < 16
    kp = StackBuf(7)
    trees = StackBuf(72)
    low, kp_low = match(log(leaves[0]), range(0, 32), lambda v: leaf_window(0, v))
    high, kp_high = match(log(leaves[1]), range(0, 16), lambda v: leaf_window(1, v))
    sum1 = sum1 + low + high
    kp[0] = kp_low + kp_high
    for u in unroll(1, 7):
        low, kp_low = match(log(leaves[2 * u]), range(0, 32), lambda v: index_window(trees, u, 0, 5, v))
        high, kp_high = match(log(leaves[2 * u + 1]), range(0, 16), lambda v: index_window(trees, u, 1, 4, v))
        sum1 = sum1 + low + high
        kp[u] = kp_low + kp_high

    # The digest's bits that nothing reads: above the tree's 54 and the leaf's 9, and bytes 30 and 31.
    bits = StackBuf(128)
    hint_decompose_bits(bits, d[1], 128)
    for k in unroll(0, 2):
        assert bits[46 + k] == bits[46 + k] * bits[46 + k]
        sum1 = sum1 + bits[46 + k] * const(2 ** (46 + k))
    for k in unroll(97, 104):
        assert bits[k] == bits[k] * bits[k]
        sum1 = sum1 + bits[k] * const(2 ** k)
    for k in unroll(112, 128):
        assert bits[k] == bits[k] * bits[k]
        sum1 = sum1 + bits[k] * const(2 ** k)
    assert sum0 == d[0]
    assert sum1 == d[1]

    # Cell 1 of each layer's addresses: the layer, and the tree from the leaves above it.
    a = StackBuf(7)
    for j in unroll(0, 7):
        word = const(j * 2 ** 24)
        for k in unroll(2 * j, 12):
            word = word + trees[12 * j + k]
        a[j] = word

    # The FORS key's message: 17 cells, which fill two blocks, and a block with the padding alone.
    roots = StackBuf(17)
    roots[0] = seed
    roots[1] = a[0]
    roots[2] = kp[0] + FORS_ROOTS
    for i in unroll(0, 14):
        top = fors_tree(seed, a[0], kp[0], fors[3 * i + 1 - 2 * (3 * i % 2)], fors[3 * i + 1 + 1 - 2 * ((3 * i + 1) % 2)], fors[3 * i + 2 + 1 - 2 * (3 * i % 2)], i)
        roots[3 + i] = top
    state = StackBuf(13)
    keccak_cells(roots, state, final=0)
    tail = [state[4], state[5], state[6], state[7]]
    out = StackBuf(2)
    keccak_row([state[0] + PAD, state[1], state[2], state[3], tail[0], tail[1], tail[2], tail[3], state[8] + CLOSE], out, cap=state[9:13], two=1)

    cur = out[0]
    for j in unroll(0, 7):
        cur = layer(seed, a[j], kp[j], cur, leaves[2 * j], leaves[2 * j + 1])
    assert cur == root
    return


def main():
    count = hint_witness("count")
    assert log(count) < MAX_COUNT + 1
    assert count != 1
    size = count * count * GEN ** 2
    chained = HeapBuf(size)
    chained[1] = DOMAIN
    chained[GEN] = count
    for i in mul_range(1, count):
        at = i * i
        claim = StackBuf(5)
        hint_witness(claim, "claims")
        next = StackBuf(2)
        keccak_cells([chained[at], chained[at * GEN], claim[0], claim[1], claim[2], claim[3], claim[4]], next)
        chained[at * GEN ** 2] = next[0]
        chained[at * GEN ** 3] = next[1]
        verify(claim[0], claim[1], claim[2], claim[3], claim[4])
    public = GEN ** 0
    public[1] = chained[count * count]
    public[GEN] = chained[count * count * GEN]
    return
