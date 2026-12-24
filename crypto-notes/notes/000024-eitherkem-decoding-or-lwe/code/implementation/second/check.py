#!/usr/bin/env python3
"""Computes every test vector again, with kem.py and with ShannonKEM's second implementation, which is in C.

    second/check.py DIR

The C program is compiled into DIR. ../vectors/README.md describes the lines.
"""
import hashlib, os, subprocess, sys
import numpy as np
sys.dont_write_bytecode = True
from kem import HEAD, Q, SETS, Combination, Lwe, X, check_public_key, pack, tree, unpack

HERE = os.path.dirname(os.path.abspath(__file__))
SHANNONKEM = HERE + '/../../../../000021-shannonkem-from-random-codes/code/implementation/second'
HEDGE = bytes(range(48))


def fingerprint(s):
    return X(13, s, 16)

def flip(s, j):
    s = bytearray(s)
    s[j] ^= 1
    return bytes(s)

def cut(s, n):
    return [s[j:j + n] for j in range(0, len(s), n)]


def whole(ids, i):
    ids = bytes.fromhex(ids)
    c, inputs = Combination(ids[1], HEDGE), cut(X(0, ids + b'pair' + int(i).to_bytes(4, 'little'), 12 * 88), 88)
    arguments = [SHANNONKEM + '/parameters.txt', ids[:1].hex(), c.h1.hex(), b''.join(inputs[j] for j in (0, 1, 4, 5, 8, 9)).hex()]
    output = subprocess.run([program] + arguments, stdout=subprocess.PIPE, text=True, check=True).stdout
    sigma1, pkh1, pk1, a1, ka1, b1, kb1, *flipped = map(bytes.fromhex, output.split())

    sigma2 = c.sigma2(inputs[2:4])
    lwe = Lwe(ids[1], sigma2)
    (a2, ka2), (b2, kb2) = (lwe.encaps(*c.salt_and_message(lwe, inputs[j:j + 2])) for j in (6, 10))
    assert lwe.decaps(a2) == (ka2, True) and lwe.decaps(b2) == (kb2, True)
    def key(ct1, k1, ct2):
        return c.shared_key(lwe.pk, ct1, ct2, k1, lwe.decaps(ct2)[0])

    fields = [sigma1 + pkh1[:32] + sigma2 + c.check_value(pkh1, lwe.pk)] + [fingerprint(x) for x in (pk1, lwe.pk, a1, a2, b1, b2)]
    fields += [ka1, ka2, key(a1, ka1, a2), key(b1, kb1, b2), key(a1, ka1, b2), key(b1, kb1, a2)]
    fields += [key(flip(a1, j), k1, a2) for j, k1 in zip((0, 15, 16, 40, 200, -1), flipped)]
    fields += [key(a1, ka1, flip(a2, j)) for j in (0, 39, 40, 271, 272, -1)]
    return fields + [key(flip(a1, -1), flipped[-1], flip(a2, -1)), key(a1, ka1, bytes(len(a2))), key(a1, ka1, a2[:HEAD] + b'\xff' * lwe.body_bytes)]

def hashes(n):
    s = X(0, b'hash', int(n))
    return [fingerprint(X(33, s, 300)), hashlib.sha3_384(s).digest(), tree(56, b'\xc1', b'\1\2\3', s, 64)]

def lwe_alone(pid, i):
    pid = int(pid, 16)
    stream = X(0, b'half' + bytes([pid]) + int(i).to_bytes(4, 'little'), 1 << 18)
    lwe = Lwe(pid, stream[:48])
    ct, key = lwe.encaps(stream[48:88], stream[88:][:lwe.message_bytes])
    random = stream[88 + lwe.message_bytes:][:lwe.body_bytes]
    def rejected(ct):
        key, valid = lwe.decaps(ct)
        assert not valid
        return key

    numbers, zero = unpack(ct[HEAD:], 13), ['-', '-']
    for p in np.flatnonzero(numbers == 0)[:1]:
        numbers[p] = Q
        zero = [p, rejected(ct[:HEAD] + pack(numbers, 13))]
    fields = [lwe.pkh, fingerprint(ct), key, lwe.decode(random), rejected(ct[:HEAD] + random)]
    return fields + zero + [rejected(flip(ct, j)) for j in (0, 31, 32, 39, 40, 207, 208, 271, 272, -1)]

def public_key(pid, *numbers):
    (_, _, n, la, *_), (row, count, value, other) = SETS[int(pid, 16)], map(int, numbers)
    y = np.zeros((la, n), np.int64)
    y[:, :n // 2] = 4096
    y[row, :count], y[row, count:] = value, other
    return [int(check_public_key(y))]

def self_test():
    """ShannonKEM does not run: h1 stands for its ciphertext, the hedging key for its key, and the LWE component's key hash for its own."""
    out = b''
    for pid in 0xc8, 0xc9:
        c, inputs = Combination(pid, HEDGE), cut(X(0, b'self' + bytes([pid]), 4 * 88), 88)
        lwe = Lwe(pid, c.sigma2(inputs[:2]))
        ct, k2 = lwe.encaps(*c.salt_and_message(lwe, inputs[2:]))
        out += c.check_value(lwe.pkh, lwe.pk) + c.shared_key(lwe.pk, c.h1, ct, HEDGE[:c.kb], k2)
        for ct in ct, flip(ct, -1):
            k2, valid = lwe.decaps(ct)
            out += c.shared_key(lwe.pk, c.h1, ct, HEDGE[:c.kb], k2) + (b'\0' if valid else b'\xff')
    return [fingerprint(out)]


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    os.makedirs(sys.argv[1], exist_ok=True)
    program, count, wrong = os.path.abspath(sys.argv[1]) + '/shannonkem', 0, 0
    subprocess.run(['gcc', '-O3', '-march=native', '-w', '-I', SHANNONKEM, HERE + '/shannonkem.c', '-o', program, '-lm'], check=True)
    KINDS = {'hash': (hashes, 2), 'lwe': (lwe_alone, 3), 'check': (public_key, 6), 'self': (self_test, 1)}  # and where the results start
    for name in 'parts.txt', 'kem.txt':
        lines = [line.split() for line in open(f'{HERE}/../vectors/{name}')]
        if not lines:
            sys.exit(name + ' is empty')
        for line in lines:
            f, at = KINDS.get(line[0], (lambda i: whole(line[0], i), 2))
            count += 1
            if [x.hex() if isinstance(x, bytes) else str(x) for x in f(*line[1:at])] != line[at:]:
                wrong += 1
                print('DIFFERS:', *line[:at], flush=True)
    print(f'{count - wrong} of {count} lines agree')
    sys.exit(wrong > 0)
