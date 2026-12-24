"""Builds small members of the family and compares them with the paper.

For each example in data/toys.json the test counts the nodes, the public nodes
and the messages of the circuit, evaluates it on 60 sets of coins, and recomputes
the keys from the transcript alone. The examples are far too small to be secure.
"""
import random

from check_algebra import remainder
from circuit import build
from parameters import Parameters, load, message_bound, nodes, transcript_bits

RUNS = 60
ALL = 2 ** RUNS - 1


def require(condition, name):
    if not condition:
        raise SystemExit("FAILED: " + name)


class Evaluator:
    """Receives the nodes; bit i of a value belongs to run i."""

    def __init__(self):
        self.random = random.Random(1)
        self.values, self.owners, self.turns = [0, ALL], [None, None], [0, 0]
        self.public = set()

    def emit(self, node):
        owner = node[1]
        turn = "AB".index(owner)
        if node[0] == "c":
            value = self.random.getrandbits(RUNS)
        else:
            for wire in node[3:]:
                received = self.owners[wire] not in (None, owner)
                turn = max(turn, self.turns[wire] + received)
                if received:
                    self.public.add(wire)
            x, y = self.values[node[3]], self.values[node[4]]
            cases = (ALL & ~(x | y), y & ~x, x & ~y, x & y)
            value = sum(case for i, case in enumerate(cases) if node[2] >> i & 1)
        self.values.append(value)
        self.owners.append(owner)
        self.turns.append(turn)

    def number(self, wires, run):
        return int("".join(str(self.values[wire] >> run & 1) for wire in reversed(wires)), 2)


class Bits:
    """Reads a number in pieces, least significant bits first."""

    def __init__(self, value):
        self.value = value

    def take(self, count):
        self.value, piece = divmod(self.value, 2 ** count)
        return piece


def multiply(x, y, modulus):
    product = 0
    for i in range(y.bit_length()):
        if y >> i & 1:
            product ^= x << i
    return remainder(product, modulus)


def power(x, exponent, modulus):
    if exponent == 0:
        return 1
    result = power(multiply(x, x, modulus), exponent // 2, modulus)
    return multiply(result, x, modulus) if exponent % 2 else result


def code_bit(code, block, position):
    result = block.take(1)
    for formula in code.formulas:
        root = 1
        for leaves in formula:
            value = None
            for leaf in leaves:
                term = (code.forms[leaf] & position).bit_count() % 2 ^ block.take(1)
                value = term if value is None else (value & term) ^ block.take(1)
            root &= value
        result ^= root
    return result


def hash_value(s, xi, zeta, compacted):
    modulus = 2 ** s.m + 2 ** s.m_middle + 1
    condensed = 0
    for k in range(s.f):
        point = power(xi, 2 ** (s.eta * k), modulus)
        string = Bits(compacted)
        for h in range(compacted.bit_length() // s.m + 1):
            factor = power(point, 2 ** ((s.m - s.eta) * k) * h % s.C, modulus)
            condensed ^= multiply(string.take(s.m), factor, modulus) << k * s.m
    result, product = divmod(condensed, 2 ** s.v)
    for start in range(0, s.output_bits, s.v):
        product = multiply(product, zeta, 2 ** s.v + 2 ** s.v_middle + 1)
        result ^= product << start
    return result % 2 ** s.output_bits


def hull(points):
    return {x ^ y ^ z for x in points for y in points for z in points}


def key_from_transcript(p, groups, transcript):
    """Returns the key and the number of successful buckets."""
    transcript = Bits(transcript)
    randomiser = transcript.take(groups * p.group_bits)
    seed = Bits(transcript.take(p.first_seed_bits))
    disclosed, revealed, total = {}, set(), 0
    for s in p.stages:
        sampler = [seed.take(s.mask_bits)] + [seed.take(s.w) for _ in range(p.theta - 1)]
        buckets = groups * s.buckets_per_group
        window = s.mu * 2 ** p.kappa
        compacted = successes = 0
        for bucket in range(buckets):
            mask = 0
            for coefficient in reversed(sampler):
                mask = multiply(mask, bucket, s.sampler_modulus) ^ coefficient
            mask = Bits(mask)
            z_high, z_low = divmod(transcript.take(p.r) ^ mask.take(p.r), 2 ** p.g)
            point = z_high + (mask.take(p.c0) << p.r - p.g)
            z_hat, x, label = (transcript.take(k) ^ mask.take(k) for k in (p.g, p.a, len(s.label)))
            level_masks = [mask.take(2) for _ in range(s.e)]
            points, tiles = disclosed.setdefault((s.word, bucket), ([], []))
            regular = point not in hull(points) and x not in hull(tiles)
            if regular:
                points.append(point)
                tiles.append(x)
            active = regular and label == int(s.label[::-1], 2)
            group, index = divmod(bucket, s.buckets_per_group)
            segment = (group * 2 ** p.a + x) * s.buckets_per_group + index
            for h in reversed(range(s.e)):
                bit_b, bit_a = divmod(transcript.take(2) ^ level_masks[h], 2)
                active = active and (s.word[:h], segment) not in revealed
                if active:
                    revealed.add((s.word[:h], segment))
                active = active and bit_a == bit_b
                segment = 2 * segment + bit_a
            if active:
                row = Bits(randomiser >> (segment * 2 ** p.g + (z_low ^ z_hat)) * p.row_bits)
                entry = sum((successes >> i & 1) << p.kappa - 1 - i for i in range(p.kappa))
                entry = entry * -(-buckets // window) + bucket // window
                for i in range(p.lam):
                    compacted ^= code_bit(p.code, row, z_hat + (z_high << p.g)) << entry * p.lam + i
                successes += 1
        total += successes
        xi, zeta, offset = seed.take(s.m), seed.take(s.v), seed.take(s.offset_bits)
        seed = Bits(hash_value(s, xi, zeta, compacted) ^ offset)
    return seed.value, total


def main():
    for number, data in enumerate(load("toys.json")):
        p, groups = Parameters(data), data["groups"]
        circuit = Evaluator()
        key_a, key_b = build(p, groups, circuit.emit)
        counts = circuit.owners.count("A"), circuit.owners.count("B")
        public = sorted(circuit.public)
        messages = 1 + max(circuit.turns[wire] for wire in public)
        require(counts == nodes(p, groups), "numbers of nodes")
        require(len(public) == transcript_bits(p, groups), "length of the transcript")
        require(messages <= message_bound(p), "number of messages")
        nonzero = successes = 0
        for run in range(RUNS):
            key, count = key_from_transcript(p, groups, circuit.number(public, run))
            require(key == circuit.number(key_a, run) == circuit.number(key_b, run), "keys")
            nonzero += key != 0
            successes += count
        print("example %d: %d + %d nodes, %d public, %d messages (bound %d); "
              "%d successful buckets and %d non-zero keys in %d runs" % (
                  number, *counts, len(public), messages, message_bound(p),
                  successes, nonzero, RUNS), flush=True)
    print("All counts and keys agree.")


if __name__ == "__main__":
    main()
