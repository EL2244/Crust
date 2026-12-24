"""Run the simulation on tiny random machines, starting from random registers.

Each call of state, add and cell is compared with an ordinary run of the machine
and must have the effect stated in Proposition 5.2. Each call of eval must restore
the registers. The calls on the stack are counted against Lemma 6.2.

Usage: python3 check.py [seed]
"""
import random
import sys
from collections import Counter

from simulate import Machine, Simulator


def random_machine(w, rng):
    size = 1 << w

    def table():
        return [rng.randrange(size) for _ in range(size)]

    return Machine(w, rng.randrange(size), table(), table(), table(), table(),
                   [table() for _ in range(size)])


def ordinary_run(machine, t):
    """Return the states and the memories after 0, 1, ..., t steps."""
    states, memories = [machine.start], [machine.init]
    for _ in range(t):
        s, memory = states[-1], list(memories[-1])
        s = machine.next[s][memory[machine.raddr[s]]]
        memory[machine.waddr[s]] = machine.wdata[s]
        states.append(s)
        memories.append(memory)
    return states, memories


def needs_all_three_reads(machine, t, a, b):
    """Does each kind of read in Figure 2 occur, where missing the write would change the state?"""
    states, memories = ordinary_run(machine, t)
    kinds = set()
    for i in range(1, t + 1):
        address = machine.raddr[states[i - 1]]
        r = max((r for r in range(1, i) if machine.waddr[states[r]] == address), default=0)
        if r and machine.next[states[i - 1]][memories[r - 1][address]] != states[i]:
            same_block = (r - 1) // a == (i - 1) // a
            same_epoch = (r - 1) // b == (i - 1) // b
            kinds.add((same_block, same_epoch))
    return len(kinds) == 3


class Checked(Simulator):
    """The simulator, with every call checked."""

    def __init__(self, machine, a, blocks, t, rng):
        super().__init__(machine, a, blocks)
        self.U = [rng.randrange(self.field.size) for _ in self.U]
        self.V = [rng.randrange(self.field.size) for _ in self.V]
        self.states, self.memories = ordinary_run(machine, t)
        self.rng, self.frames, self.replays = rng, Counter(), 0

    def call(self, procedure, e, limit, *args):
        key = procedure.__name__, e
        self.frames[key] += 1
        assert self.frames[key] <= limit
        result = procedure(*args)
        self.frames[key] -= 1
        return result

    def restoring_call(self, procedure, e, *args):
        before = self.U + self.V
        result = self.call(procedure, e, 1, *args)
        assert self.U + self.V == before
        return result

    def state(self, i):
        self.replays += i > 0
        s = self.restoring_call(super().state, (i - 1) // self.b, i)
        assert s == self.states[i]
        return s

    def add(self, e, j, A, B):
        expected_A, expected_B = list(A), list(B)
        for p in range(j * self.a * self.w):
            k, l = divmod(p, self.w)
            expected_B[p] ^= self.states[e * self.b + k + 1] >> l & 1
        self.call(super().add, e, self.blocks + 1, e, j, A, B)
        assert A == expected_A and B == expected_B

    def eval(self, e, j, p, A):
        # The values returned are checked through their sum, in add.
        return self.restoring_call(super().eval, e, e, j, p, A)

    def cell(self, e, address):
        v = self.restoring_call(super().cell, e, e, address)
        assert v == self.memories[e * self.b][address]
        return v


class Sampled(Checked):
    """For two epochs: run two inner replays, and answer the rest from the ordinary run.

    The two interrupt the last block, when a register holds a padded history.
    """

    def eval(self, e, j, p, A):
        if e == 1:
            self.block = j
        return super().eval(e, j, p, A)

    def state(self, i):
        if i > self.b or (self.replays < 3 and self.block == self.blocks
                          and self.rng.random() < 0.001):
            return super().state(i)
        return self.states[i]


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    # simulator, word length, steps in a block, blocks in an epoch, epochs, machines
    for kind, w, a, blocks, epochs, count in [(Checked, 2, 1, 1, 2, 20),
                                              (Checked, 1, 1, 1, 3, 10),
                                              (Checked, 1, 2, 1, 2, 10),
                                              (Checked, 1, 1, 2, 2, 2),
                                              (Sampled, 2, 2, 2, 2, 2)]:
        t, inner = a * blocks * epochs, 0
        for _ in range(count):
            machine = random_machine(w, rng)
            while kind is Sampled and not needs_all_three_reads(machine, t, a, a * blocks):
                machine = random_machine(w, rng)
            simulator = kind(machine, a, blocks, t, rng)
            simulator.state(t)
            inner += simulator.replays - 1
        print(f"t={t} w={w} a={a} b={a * blocks}: {count} machines correct, "
              f"{inner} inner replays run ({'a sample' if kind is Sampled else 'all'})", flush=True)


if __name__ == "__main__":
    main()
