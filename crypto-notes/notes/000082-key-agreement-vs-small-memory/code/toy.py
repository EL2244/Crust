#!/usr/bin/env python3
"""The protocol at a toy size, and the attack that decrypts each table in batches.

A vertex is a tuple: the number of its tree, then its path down from the top.
"""
import hashlib
import random
import struct

N = 64        # rows of a leaf
SPARE = 1     # names of a vertex that appear in none of its rows
TREES = 2
TOKEN = 16    # bytes
ROUNDS = 24   # of swap-or-not, in each stage of the shuffle


def H(*x):
    return hashlib.shake_128(repr(x).encode()).digest(2 + TOKEN)


def xor(a, b):
    return (int.from_bytes(a, "big") ^ int.from_bytes(b, "big")).to_bytes(len(a), "big")


def pack(name, token):
    return struct.pack(f">H{TOKEN}s", name, token)


def unpack(content):
    return struct.unpack(f">H{TOKEN}s", content)


def rows(level):
    """The number of rows at this level, and of names at the level below."""
    return N + level * SPARE


def children(v, level):
    return [v + (k,) for k in range(4)] if level else []


def needs(v, level, i, offsets):
    """The (child, name) pairs of the tokens that encrypt row i. A leaf has none."""
    return [(u, (i + d) % rows(level)) for u, d in zip(children(v, level), (0, *offsets))]


class Bob:
    """Keeps a seed, and derives each token and each shuffled name when he needs it."""

    def __init__(self, seed):
        self.seed = seed

    def token(self, v, name):
        return H(0, self.seed, "token", v, name)[:TOKEN]

    def shuffle(self, v, x, size):
        """The image of x under the sometimes-recurse shuffle of 0, ..., size - 1."""
        while size > 1 and x < size:
            for r in range(ROUNDS):
                key = int.from_bytes(H(0, self.seed, "key", v, size, r), "big")
                partner = (key - x) % size
                if H(0, self.seed, "swap", v, size, r, max(x, partner))[0] & 1:
                    x = partner
            size //= 2
        return x

    def table(self, v, level, offsets):
        for i in range(rows(level)):
            name = self.shuffle(v, i, rows(level + 1))
            pad = H(1, v, i, *(self.token(u, a) for u, a in needs(v, level, i, offsets)))
            yield xor(pad, pack(name, self.token(v, name)))

    def key(self, names):
        return H(1, "root", *(self.token((k,), a) for k, a in enumerate(names)))


class Transcript:
    def __init__(self, height):
        self.height, self.offsets, self.tables, self.names = height, {}, {}, None


def exchange(height, rng):
    """Plays Alice against Bob, depth first. Returns the transcript and their key."""
    bob, transcript = Bob(rng.randbytes(TOKEN)), Transcript(height)

    def send(v, level, offsets):
        transcript.offsets[v], transcript.tables[v] = offsets, []
        for ciphertext in bob.table(v, level, offsets):
            transcript.tables[v].append(ciphertext)
            yield ciphertext

    def climb(v, level):
        held = [climb(u, level - 1) for u in children(v, level)]
        mine = held[0][0] if level else rng.randrange(N)
        offsets = [(name - mine) % rows(level) for name, _ in held[1:]]
        [kept] = [c for i, c in enumerate(send(v, level, offsets)) if i == mine]
        return unpack(xor(kept, H(1, v, mine, *(token for _, token in held))))

    transcript.names, tokens = zip(*(climb((k,), height) for k in range(TREES)))
    key = H(1, "root", *tokens)
    assert key == bob.key(transcript.names)
    return transcript, key


class Eve:
    """Reads the transcript as often as she likes, but holds only one batch a level."""

    def __init__(self, transcript, batches):
        self.transcript, self.batches, self.queries = transcript, batches, 0

    def query(self, *x):
        self.queries += 1
        return H(*x)

    def make_pass(self, v, level):
        """Yields the name and token in each row of v that can be decrypted."""
        table, offsets = self.transcript.tables[v], self.transcript.offsets[v]
        for first in range(self.batches):
            batch = {i: needs(v, level, i, offsets)
                     for i in range(first, len(table), self.batches)}
            wanted = {pair: None for pairs in batch.values() for pair in pairs}
            for u in children(v, level):
                for name, token in self.make_pass(u, level - 1):
                    if (u, name) in wanted:
                        wanted[u, name] = token
            for i, pairs in batch.items():
                tokens = [wanted[pair] for pair in pairs]
                if None not in tokens:
                    yield unpack(xor(table[i], self.query(1, v, i, *tokens)))

    def key(self):
        tokens = [token for k, announced in enumerate(self.transcript.names)
                  for name, token in self.make_pass((k,), self.transcript.height)
                  if name == announced]
        return self.query(1, "root", *tokens)


def main():
    rng = random.Random(0)  # fixed coins, so that the table can be reproduced
    choices = (1, 2, 4)
    print("height  rows sent" + "".join(f"{f'Eve, B = {b}':>13}" for b in choices))
    for height in range(4):
        transcript, key = exchange(height, rng)
        line = f"{height:6}{sum(map(len, transcript.tables.values())):11,}"
        for batches in choices:
            eve = Eve(transcript, batches)
            assert eve.key() == key
            assert eve.queries <= 2 * TREES * N * (4 * batches) ** height
            line += f"{eve.queries:13,}"
        print(line)


if __name__ == "__main__":
    main()
