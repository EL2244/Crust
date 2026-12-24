#!/usr/bin/env python3
"""The reduction of Section 3 of the paper, for 3XOR at toy size.

Vectors of bits are integers. A table is three arrays, and the triple (i, k) takes
position i of the first, k of the second and i ^ k of the third.
"""
import random
import sys
from itertools import product

N, r = 64, 4  # lengths of the arrays in the input and in a piece
d, D = 12, 4  # bits in a vector, and number of masks
KAPPA = d - D
TRIPLES = list(product(range(r), repeat=2))
PIECES = list(product(range(N // r), repeat=2))


def random_table(length):
    return [[random.getrandbits(d) for _ in range(length)] for _ in range(3)]


def triple_sum(table, j):
    i, k = j
    return table[0][i] ^ table[1][k] ^ table[2][i ^ k]


def echelon(vectors):
    """A basis of the span, as a map from leading bit to vector."""
    basis = {}
    for v in vectors:
        while v and v.bit_length() - 1 in basis:
            v ^= basis[v.bit_length() - 1]
        if v:
            basis[v.bit_length() - 1] = v
    return basis


def modulo(v, basis):
    """v modulo the span: clear the leading bits of the basis and keep the others."""
    rest = 0
    for bit in reversed(range(d)):
        if bit not in basis:
            rest = 2 * rest + (v >> bit & 1)
        elif v >> bit & 1:
            v ^= basis[bit]
    return rest


# The protocol's function, and an inverter for it


def phi(index, j):
    """The first table's sum modulo the sums of the others, or None where undefined."""
    u, *rows = (triple_sum(table, j) for table in index)
    basis = echelon(rows)
    return modulo(u, basis) if set(basis) == set(range(KAPPA + 1, d)) else None


def eve(index, y):
    """Tries every triple, and returns a random preimage of y."""
    preimages = [j for j in TRIPLES if phi(index, j) == y]
    return random.choice(preimages) if preimages else None


# The reduction


def fourier(f):
    """The Walsh-Hadamard transform."""
    if len(f) == 1:
        return f
    low, high = fourier(f[: len(f) // 2]), fourier(f[len(f) // 2 :])
    return [a + b for a, b in zip(low, high)] + [a - b for a, b in zip(low, high)]


def count_candidates(table, j, span):
    """The number of pieces in which the triple j is a candidate."""
    size = (N // r) << KAPPA
    transforms = []
    for array, position in zip(table, (j[0], j[1], j[0] ^ j[1])):
        points = [0] * size
        for segment, entry in enumerate(array[position::r]):
            points[segment << KAPPA | modulo(entry, span)] = 1
        transforms.append(fourier(points))
    return sum(a * b * c for a, b, c in zip(*transforms)) // size


def change_basis(index):
    """Multiply every entry by one random invertible matrix."""
    rows = []
    while len(echelon(rows)) < d:
        rows = [random.getrandbits(d) for _ in range(d)]

    def image(v):
        w = 0
        for bit, row in enumerate(rows):
            w ^= row * (v >> bit & 1)
        return w

    return [[[image(v) for v in array] for array in table] for table in index]


def list_false_positives(piece, masks, spans):
    found = set()
    for m, mask in enumerate(masks):
        masked = [[w ^ x for w, x in zip(*arrays)] for arrays in zip(piece, mask)]
        index = [masked] + masks[:m] + masks[m + 1 :]  # uniform, whatever the piece is
        for _ in range(40):  # in any one basis, phi is undefined at most triples
            j = eve(change_basis(index), 0)
            w = j and triple_sum(piece, j)
            if w and modulo(w, spans[j]) == 0:  # check her answer
                found.add(j)
    return found


def count_and_list(table):
    while True:
        masks = [random_table(r) for _ in range(D)]
        spans = {j: echelon(triple_sum(mask, j) for mask in masks) for j in TRIPLES}
        if all(len(span) == D for span in spans.values()):
            break
    counted = sum(count_candidates(table, j, spans[j]) for j in TRIPLES)
    listed = 0
    for g, h in PIECES:
        piece = [array[s * r : s * r + r] for array, s in zip(table, (g, h, g ^ h))]
        listed += len(list_false_positives(piece, masks, spans))
    return counted, listed


def main():
    random.seed(sys.argv[1] if len(sys.argv) > 1 else "3xor")
    table = [[v | 1 for v in array] for array in random_table(N)]  # every sum is odd
    for plant in (False, True):
        if plant:
            table[2][17 ^ 42] = table[0][17] ^ table[1][42]
        counted, listed = count_and_list(table)
        truth = sum(triple_sum(table, j) == 0 for j in product(range(N), repeat=2))
        print(f"{counted} candidates - {listed} false positives = {counted - listed};"
              f" exhaustive search finds {truth}.")


if __name__ == "__main__":
    main()
