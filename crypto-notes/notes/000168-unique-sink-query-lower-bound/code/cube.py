"""The hard cubes: instances and runs, as in Section 3 of the paper.

A vertex is a tuple of bits, with coordinates numbered from 0.
A string on a set of coordinates is a dict.
"""
import random
from collections import namedtuple

# The string and the blocks refer to positions 0, 1, ... among the coordinates of the phase.
Phase = namedtuple("Phase", "string blocks decoy")


class Instance:
    """A random instance. It has exponentially many phases, so each is drawn when first needed.

    block_lengths[l] is the length of the blocks of level l, by default the paper's 16^l h.
    """

    def __init__(self, level, dimension, h, seed=0, block_lengths=None):
        self.level, self.dimension, self.h, self.seed = level, dimension, h, seed
        self.block_lengths = block_lengths or [16**l * h for l in range(level + 1)]
        assert dimension % self.block_lengths[level] == 0
        self.phases = {}
        if level == 0:
            rng = random.Random(str(seed))
            self.string = [rng.getrandbits(1) for _ in range(dimension)]

    def phase(self, name):
        """The phase whose predecessors set aside name[0], name[1], ... blocks."""
        if name not in self.phases:
            rng = random.Random(f"{self.seed} phase {name}")
            b = self.block_lengths[self.level]
            m = self.dimension - sum(name) * b
            order = rng.sample(range(m), m)
            self.phases[name] = Phase(
                string=[rng.getrandbits(1) for _ in range(m)],
                blocks=[order[i:i + b] for i in range(0, m, b)],
                decoy=Instance(self.level - 1, m, self.h, f"{self.seed} decoy {name}", self.block_lengths),
            )
        return self.phases[name]


class Refused(Exception):
    pass


class Run:
    """The run of an instance on a vertex. Its output is (history, target)."""

    def __init__(self, instance, vertex):
        self.vertex, self.h = vertex, instance.h
        self.z = [0] * len(vertex)
        self.witness_sets = []
        self.history = ""
        self.persistent = set(range(len(vertex)))
        try:
            self.run(instance, list(range(len(vertex))))
        except Refused:
            pass
        self.target = tuple(self.z)
        self.output = (self.history, self.target)

    def light(self, coordinates):
        return sum(self.vertex[i] != self.z[i] for i in coordinates) < self.h

    def record(self, outcome):
        self.history += "1" if outcome else "0"
        return outcome

    def write(self, y):
        changed = {i for i in y if y[i] != self.z[i]}
        remaining = [s - changed for s in self.witness_sets]
        if self.record(any(self.light(s) for s in remaining)):
            raise Refused
        self.witness_sets = remaining
        for i, bit in y.items():
            self.z[i] = bit
            if bit == self.vertex[i]:
                self.persistent.discard(i)

    def first_light_block(self, blocks, y):
        """Writes and tests the blocks in order. Returns the number of the first light one, or None."""
        for j, block in enumerate(blocks, 1):
            self.write({i: y[i] for i in block})
            if self.record(self.light(block)):
                return j
        return None

    def run(self, instance, coordinates):
        if instance.level == 0:                                      # R1
            return self.write(dict(zip(coordinates, instance.string)))
        left, name = coordinates, ()
        while 2 * len(left) > len(coordinates):                      # R3
            phase = instance.phase(name)
            blocks = [{left[i] for i in block} for block in phase.blocks]
            j = self.first_light_block(blocks, dict(zip(left, phase.string)))
            if j is None:                                            # R4
                self.witness_sets += blocks
                return self.run(phase.decoy, left)
            aside = set().union(*blocks[:j])
            left, name = [i for i in left if i not in aside], name + (j,)
        self.write({i: 0 for i in left})                             # R2


def jumps(instance, vertex):
    """The vertices visited by jumping from each vertex to its target, ending with the sink."""
    while True:
        yield vertex
        target = Run(instance, vertex).target
        if target == vertex:
            return
        vertex = target
