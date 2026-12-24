"""Generates the protocol as a circuit (Section 9).

    python3 circuit.py N        the protocol of size at most N, for N >= 2^43
    python3 circuit.py toy I    example I of data/toys.json (not secure)

Nodes are numbered from 2 in the order of printing. "c P" is a coin of party P,
and "g P f x y" is a gate of P (see gates.py). The last line lists the key
wires of Alice and then those of Bob.
"""
import sys
from itertools import combinations

from gates import AND, AND_NOT, EQUAL, OR, XOR, Builder, Circuit, constant
from parameters import FOUR_LABELS, Parameters, first_difference, load, member


class Bucket:
    """What one party holds for one bucket."""

    def __init__(self, word, group, index):
        self.word = word
        self.group = group
        self.index = index  # of its segment within a tile
        self.stored = []    # for each tile, the code bits of a unit and e switch bits
        self.hull = []      # pairs (p, x), with repetitions
        self.descents = []  # one for each finished stage


class Party(Builder):
    def __init__(self, circuit, owner, p):
        super().__init__(circuit, owner)
        self.p = p
        self.buckets = {}
        self.seed = None

    def precompute(self, group, randomiser):
        p = self.p
        buckets = [Bucket(word, group, index)
                   for word in p.classes for index in range(2 ** (p.e_max - len(word)))]
        maps = {(b.word, b.index): self.draw_positions(b) for b in buckets}
        for (word, index), coefficients in maps.items():
            if word[:-1] in p.parents and word[-1] == "1":  # replace it by the sum of two maps
                for monomial, vector in maps[word[:-1] + "0", index].items():
                    coefficients[monomial] = self.add(coefficients[monomial], vector)
        tables = {name: self.tabulate(maps[name], self.degree, 2 ** p.a) for name in maps}
        prefixes = {word[:i] for word in p.classes for i in range(len(word))}
        switches = [(prefix, index) for prefix in sorted(prefixes, key=lambda y: (len(y), y))
                    for index in range(2 ** (p.e_max - len(prefix) - 1))]
        for tile in range(2 ** p.a):
            bits = dict(zip(switches, self.coins(len(switches))))
            down = {name: table[tile] for name, table in tables.items()}
            for y, i in reversed(switches):
                swap = self.swap_given_sum if y in p.parents else self.swap_if
                pair = swap(bits[y, i], down[y + "0", i], down[y + "1", i])
                down[y, 2 * i], down[y, 2 * i + 1] = pair
            up = {}
            for unit in range(2 ** p.e_max):
                first = ((group * 2 ** p.a + tile) * 2 ** p.e_max + unit) * p.unit_blocks
                up["", unit] = self.encode(randomiser[first:first + p.unit_blocks], down["", unit])
            for y, i in switches:
                left, right = self.swap_if(bits[y, i], up[y, 2 * i], up[y, 2 * i + 1])
                up[y + "0", i] = left + [bits[y, i]]
                up[y + "1", i] = right + [bits[y, i]]
            for bucket in buckets:
                bucket.stored.append(up[bucket.word, bucket.index])
        for bucket in buckets:
            self.buckets[bucket.word, group, bucket.index] = bucket

    def encode(self, blocks, position):
        values = list(position)
        for i, j in self.p.code.sums:
            values.append(self.gate(XOR, values[i], values[j]))
        return [self.code_bit(self.p.code, block, values, self.shift(i // self.p.lam))
                for i, block in enumerate(blocks)]

    def in_a_hull(self, bucket, point, tile):
        result = 0
        for pair in bucket.hull:
            hit = self.gate(OR, self.equal(pair, point), self.equal(pair[self.p.a:], tile))
            result = self.gate(OR, result, hit)
        return result

    def update_hull(self, bucket, index, pair, irregular):
        if index == 0:
            bucket.hull.append(pair)
        elif index + 1 < len(self.p.labels[bucket.word]):
            direction = [self.gate(AND_NOT, x, irregular) for x in self.add(pair, bucket.hull[0])]
            bucket.hull += [self.add(old, direction) for old in bucket.hull]


class Alice(Party):
    degree = 2  # of her position as a function of the tile

    def shift(self, row):
        return row

    def draw_positions(self, bucket):
        p, gate = self.p, self.gate
        bucket.positions = {label: self.coins(p.r) for label in p.labels[bucket.word]}
        z00, z01, z10, z11 = (bucket.positions[value if value in bucket.positions else value[0]]
                              for value in FOUR_LABELS)
        first, second = self.add(z00, z10), self.add(z00, z01)
        both = self.add(first, self.add(z01, z11))
        columns = bucket.affine_map = [self.coins(2) for _ in range(p.a + 1)]
        coefficients = {}
        # The coefficient of x_i x_j in the product of the two bits of lab(x), where x_0 = 1.
        for i, j in [(0, 0)] + list(combinations(range(p.a + 1), 2)):
            factor = gate(XOR, columns[i][1], columns[j][1] if i == 0 else 0)
            bit = gate(XOR, gate(AND, columns[i][0], columns[j][1]), gate(AND, columns[j][0], factor))
            value = self.scale(bit, both)
            if i == 0:
                value = self.add_if(self.add_if(value, columns[j][0], first), columns[j][1], second)
            coefficients[2 ** i // 2 + 2 ** j // 2] = value
        coefficients[0] = self.add(coefficients[0], z00)
        return coefficients


class Bob(Party):
    degree = 1

    def shift(self, row):
        return 0

    def draw_positions(self, bucket):
        p = self.p
        bucket.involutions = self.draw_involutions(p.a, p.W + p.k1)
        bucket.translation = self.coins(p.a)
        bucket.affine_map = [self.coins(p.g) for _ in range(p.a + 1)]
        columns = [bucket.translation]
        for i in range(p.a):
            involutions = [pair for pair in bucket.involutions if len(pair[0]) >= i]
            columns.append(self.apply_involutions(involutions, constant(1 << i, p.a)))
        return {2 ** i // 2: (bucket.affine_map[i] + columns[i])[:p.r] for i in range(p.a + 1)}


class Descent:
    """One party's descent from a segment to a row, in one bucket and stage."""

    def __init__(self, party, bucket, stage, position, point, reply, irregular, label):
        p = party.p
        tile = reply[p.g:]
        self.party = party
        self.word = stage.word
        party.update_hull(bucket, stage.index, point + tile, irregular)
        right_label = party.gate(1 << int(stage.label[0] + stage.label[-1], 2), label[0], label[-1])
        self.active = party.gate(AND_NOT, right_label, irregular)
        indicator = party.decode(tile[1:])
        even, odd = (party.select(indicator, bucket.stored[i::2]) for i in (0, 1))
        self.stored = party.add_if(even, tile[0], party.add(even, odd))
        self.row = party.add(position[:p.g], reply)
        self.tile = tile
        self.halves = constant(bucket.index, p.e_max - stage.e)[::-1]  # from the tile downwards
        self.revealed = {}
        self.earlier = []
        for word in stage.earlier_classes:
            index = bucket.index >> (len(word) - stage.e)
            self.earlier += party.buckets[word, bucket.group, index].descents
        bucket.descents.append(self)

    def send(self, h, mask_bit):
        """The masked bit for level h + 1."""
        gate = self.party.gate
        for other in self.earlier:
            if first_difference(other.word, self.word) == h + 1:
                start = self.party.p.e_max - len(other.word)
                hit = self.party.equal(self.tile + self.halves[start:],
                                       other.tile + other.halves[start:], other.revealed[h])
                self.active = gate(AND_NOT, self.active, hit)
        self.revealed[h] = self.active
        noise = gate(AND_NOT, self.party.coins(1)[0], self.active)
        switch = self.stored[self.party.p.unit_blocks + h]
        bit = gate(EQUAL if self.word[h] == "1" else XOR, switch, noise)
        self.halves.append(bit)
        return gate(XOR, bit, mask_bit)

    def receive(self, masked_bit, mask_bit):
        gate = self.party.gate
        agree = gate(EQUAL, self.halves[-1], gate(XOR, masked_bit, mask_bit))
        self.active = gate(AND, self.active, agree)

    def result(self):
        """Whether the bucket is successful, followed by its symbol (zero if it is not)."""
        party, p = self.party, self.party.p
        rows = [self.stored[i:i + p.lam] for i in range(0, p.unit_blocks, p.lam)]
        return [self.active] + party.select(party.scale(self.active, party.decode(self.row)), rows)


def exchange(alice, bob, stage, number, mask_a, mask_b):
    """One stage in one bucket. Names ending in _a and _b belong to Alice and Bob."""
    p = alice.p
    name = (stage.word, *divmod(number, stage.buckets_per_group))
    bucket_a, bucket_b = alice.buckets[name], bob.buckets[name]
    reply_start = p.r + p.c0  # places in the mask
    label_start = 2 * reply_start

    position_a = bucket_a.positions[stage.label]
    position_b = bob.add(alice.add(position_a, mask_a), mask_b)
    point_a = position_a[p.g:] + mask_a[p.r:reply_start]
    point_b = position_b[p.g:] + mask_b[p.r:reply_start]

    fresh = bob.coins(p.a)
    irregular_b = bob.in_a_hull(bucket_b, point_b, fresh)
    tile = bob.add(point_b, bucket_b.translation)
    tile = bob.apply_involutions(bucket_b.involutions[::-1], tile)
    tile = bob.add_if(tile, irregular_b, bob.add(tile, fresh))
    reply_b = bob.value_or_coins(bucket_b.affine_map, tile, irregular_b) + tile
    reply_a = alice.add(bob.add(reply_b, mask_b[reply_start:]), mask_a[reply_start:])

    irregular_a = alice.in_a_hull(bucket_a, point_a, reply_a[p.g:])
    label_map = [column[:len(stage.label)] for column in bucket_a.affine_map]
    label_a = alice.value_or_coins(label_map, reply_a[p.g:], irregular_a)
    label_b = bob.add(alice.add(label_a, mask_a[label_start:]), mask_b[label_start:])

    descent_a = Descent(alice, bucket_a, stage, position_a, point_a, reply_a, irregular_a, label_a)
    descent_b = Descent(bob, bucket_b, stage, position_b, point_b, reply_b, irregular_b, label_b)
    for h in reversed(range(stage.e)):
        place = label_start + len(stage.label) + 2 * h
        sent_a = descent_a.send(h, mask_a[place])
        sent_b = descent_b.send(h, mask_b[place + 1])
        descent_a.receive(sent_b, mask_a[place + 1])
        descent_b.receive(sent_a, mask_b[place])
    return descent_a.result(), descent_b.result()


def build(p, groups, emit):
    """Emits all nodes and returns the key wires of Alice and of Bob."""
    circuit = Circuit(emit)
    alice, bob = Alice(circuit, "A", p), Bob(circuit, "B", p)
    randomiser = [alice.coins(p.code.b) for _ in range(groups * p.group_bits // p.code.b)]
    alice.seed = bob.seed = alice.coins(p.first_seed_bits)
    for party in (alice, bob):
        for group in range(groups):
            party.precompute(group, randomiser)
    for stage in p.stages:
        buckets = groups * stage.buckets_per_group
        masks_a = alice.masks(alice.seed, buckets, stage, p)
        masks_b = bob.masks(bob.seed, buckets, stage, p)
        results = [exchange(alice, bob, stage, i, masks_a[i], masks_b[i]) for i in range(buckets)]
        padding = [[0] * (p.lam + 1)] * (-buckets % 2 ** p.kappa)
        for party, words in zip((alice, bob), zip(*results)):
            string = party.compact(list(words) + padding, p.kappa, stage.mu)
            party.seed = party.hash(party.seed[stage.sampler_bits:], string, stage)
    return alice.seed, bob.seed


def main():
    if not (len(sys.argv) == 2 + (sys.argv[1:2] == ["toy"]) and sys.argv[-1].isdigit()):
        sys.exit(__doc__)
    if sys.argv[1] == "toy":
        data = load("toys.json")[int(sys.argv[2])]
        p, groups = Parameters(data), data["groups"]
    else:
        p, groups = member(int(sys.argv[1]))
    key_a, key_b = build(p, groups, lambda node: print(*node))
    print("keys", *key_a, *key_b)


if __name__ == "__main__":
    main()
