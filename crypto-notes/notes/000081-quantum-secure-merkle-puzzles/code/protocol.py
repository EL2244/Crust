#!/usr/bin/env python3
"""The protocol of the paper at a toy size, with SHAKE256 as the hash.

Lists have 256 entries and the tree has 8 leaves, which gives no security.
A label is one byte, read as an element of the field with 256 elements.
A tuple is a sequence of pairs (place in the list, entry), one for each leaf.
"""
import hashlib
import secrets
from collections import defaultdict

M = 256                 # length of a list
DEPTH = 3
K = 2**DEPTH            # number of leaves
ENTRY = K + DEPTH - 1   # bytes in an entry: 2^h + 1 coefficients for each h < DEPTH
POSITIONS = [(leaf, x) for leaf in range(K) for x in range(M)]
OUTER = 0               # the index of Bob's puzzle; Alice's are indexed by POSITIONS


class Abort(Exception):
    """A list was too long, or the tag did not single out one solution."""


class Oracle:
    """The hash under one session's salt, with a count of the queries."""

    def __init__(self, salt):
        self.salt, self.queries = salt, 0

    def __call__(self, *point):
        self.queries += 1
        return hashlib.shake_256(self.salt + repr(point).encode()).digest(ENTRY)


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a = (a << 1) ^ (0x11B if a & 0x80 else 0)
        b >>= 1
    return product


def label(z):
    """Evaluate each entry's affine function for this height at the places of z, and add."""
    height = len(z).bit_length() - 1
    start = len(z) - 1 + height
    total = 0
    for _, entry in z:
        constant, *coefficients = entry[start:start + len(z) + 1]
        total ^= constant
        for c, (x, _) in zip(coefficients, z):
            total ^= multiply(c, x)
    return total


def make(H, i, table):
    """Return a puzzle and its key, reading one entry of the table at each leaf."""
    targets = {}

    def pick(lo, hi):   # the maker's tuple at the node above the leaves lo, ..., hi - 1
        if hi - lo == 1:
            x = secrets.randbelow(M)
            return ((x, table((lo, x))),)
        mid = (lo + hi) // 2
        left, right = pick(lo, mid), pick(mid, hi)
        targets[lo, hi] = label(left) ^ label(right)
        return left + right

    z = pick(0, K)
    return (targets, H("tag", i, z)), H("key", i, z)


def solve(H, i, table, puzzle):
    """Return the key of a puzzle, reading the whole table."""
    targets, tag = puzzle

    def merge(lo, hi):  # the list at the node above the leaves lo, ..., hi - 1
        if hi - lo == 1:
            return [((x, table((lo, x))),) for x in range(M)]
        mid = (lo + hi) // 2
        by_label = defaultdict(list)
        for right in merge(mid, hi):
            by_label[label(right)].append(right)
        merged = []
        for left in merge(lo, mid):
            merged += [left + right for right in by_label[label(left) ^ targets[lo, hi]]]
            if len(merged) > K * M:
                raise Abort
        return merged

    tagged = [z for z in merge(0, K) if H("tag", i, z) == tag]
    if len(tagged) != 1:
        raise Abort
    return H("key", i, tagged[0])


def inner_table(H, i):
    return lambda p: H("table", i, p)


def alice_sends(H):
    """Return Alice's message and the table of keys, which she keeps."""
    puzzles, keys = {}, {}
    for i in POSITIONS:
        puzzles[i], keys[i] = make(H, i, inner_table(H, i))
    return puzzles, keys


def bob_replies(H, puzzles):
    """Return Bob's message and his key. He reads the table of keys by solving."""
    try:
        return make(H, OUTER, lambda i: solve(H, i, inner_table(H, i), puzzles[i]))
    except Abort:
        return None, secrets.token_bytes(ENTRY)


def alice_finishes(H, keys, reply):
    """Return Alice's key."""
    try:
        return solve(H, OUTER, keys.get, reply) if reply else bytes(ENTRY)
    except Abort:
        return bytes(ENTRY)


if __name__ == "__main__":
    salt = secrets.token_bytes(32)
    alice, bob = Oracle(salt), Oracle(salt)
    puzzles, keys = alice_sends(alice)
    reply, bob_key = bob_replies(bob, puzzles)
    alice_key = alice_finishes(alice, keys, reply)
    print(f"Alice: key {alice_key.hex()} after {alice.queries} queries")
    print(f"Bob:   key {bob_key.hex()} after {bob.queries} queries")
    print(f"The inner tables hold {len(POSITIONS)**2} entries in all.")
