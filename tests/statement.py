"""Writes tests/statement.txt: the public input for one and for two claims, without any code of leanVM.

    python3 tests/statement.py > tests/statement.txt

Claim k is the 64 bytes from 64 k on. g is the element x of GF(2)[x] / (x^64 + x^4 + x^3 + x + 1), so g^1 and g^2 need
no reduction.
"""


def keccak256(message):
    def rotate(word, by):
        return (word << by | word >> (64 - by)) & (1 << 64) - 1

    block = bytearray(message + b"\1" + bytes(-(len(message) + 1) % 136))
    block[-1] |= 0x80
    a = [[0] * 5 for _ in range(5)]
    for start in range(0, len(block), 136):
        for lane in range(17):
            a[lane % 5][lane // 5] ^= int.from_bytes(block[start + 8 * lane :][:8], "little")
        lfsr = 1
        for _ in range(24):
            c = [column[0] ^ column[1] ^ column[2] ^ column[3] ^ column[4] for column in a]
            a = [[lane ^ c[x - 1] ^ rotate(c[(x + 1) % 5], 1) for lane in a[x]] for x in range(5)]
            x, y, current = 1, 0, a[1][0]
            for t in range(24):
                x, y = y, (2 * x + 3 * y) % 5
                current, a[x][y] = a[x][y], rotate(current, (t + 1) * (t + 2) // 2 % 64)
            a = [[a[x][y] ^ ~a[(x + 1) % 5][y] & a[(x + 2) % 5][y] for y in range(5)] for x in range(5)]
            for j in range(7):
                if lfsr & 1:
                    a[0][0] ^= 1 << (1 << j) - 1
                lfsr = lfsr << 1 ^ (0x171 if lfsr & 0x80 else 0)
    return b"".join(a[x][0].to_bytes(8, "little") for x in range(4))


# The well-known digest of the empty message.
assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

for n in (1, 2):
    digest = b"SLH-DSA-SHAKE128" + (1 << n).to_bytes(8, "little") + bytes(8)
    for k in range(n):
        claim = bytes(range(64 * k, 64 * k + 64))
        digest = keccak256(digest + claim[:32] + bytes(2) + claim[32:] + bytes(14))
    print(digest.hex())
