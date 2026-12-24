"""Tests of the paper's deterministic claims on small cubes, and the dimension quoted in Section 1."""
import math
from itertools import combinations, product

from cube import Instance, Phase, Run, jumps

FREE = "*"  # A face is a tuple of 0, 1 and FREE.

# (dimension, h, block lengths from level 0 up). The blocks are much shorter than the paper's.
SMALL = [(6, 1, [1, 2]), (6, 1, [1, 1, 3]), (6, 2, [1, 3, 6]), (6, 1, [1, 1, 2, 6]),
         (8, 1, [1, 2, 2]), (8, 1, [1, 2, 4]), (8, 2, [1, 4, 8])]


class RunWithoutRefusals(Run):
    def write(self, y):
        self.witness_sets = []
        super().write(y)


def vertices(face):
    return list(product(*[(0, 1) if x == FREE else (x,) for x in face]))


def free_coordinates(face):
    return [i for i, x in enumerate(face) if x == FREE]


def flip(v, i):
    return v[:i] + (1 - v[i],) + v[i + 1:]


def check_square():
    """Figure 1 and Example 3.4."""
    decoy = Instance(0, 2, 1)
    decoy.string = [1, 0]
    square = Instance(1, 2, 1, block_lengths=[1, 2])
    square.phases[()] = Phase([0, 0], [[0, 1]], decoy)
    expected = {(0, 0): ("010", (0, 0)), (1, 0): ("001", (0, 0)),
                (0, 1): ("000", (1, 0)), (1, 1): ("000", (1, 0))}
    assert all(Run(square, v).output == expected[v] for v in expected)
    assert [v for v in expected if RunWithoutRefusals(square, v).target == v] == [(0, 0), (1, 0)]


def check_unique_sinks(instance, runs):
    """Proposition 4.3, on every face."""
    for face in product((0, 1, FREE), repeat=instance.dimension):
        free = free_coordinates(face)
        sinks = [v for v in vertices(face) if all(runs[v].target[i] == v[i] for i in free)]
        assert len(sinks) == 1


def check_no_cycles(runs):
    """Proposition 4.4, on every edge."""
    for u, run in runs.items():
        for i in range(len(u)):
            if run.target[i] != u[i]:
                following = runs[flip(u, i)]
                assert run.history < following.history or run.output == following.output


def check_first_phase(instance, runs):
    """Lemma 5.3 (first case) and Lemma 5.4, in the first phase. Returns how often 5.4 applied."""
    y, blocks, decoy = instance.phase(())
    all_heavy, hidden = "00" * len(blocks), 0
    for v, run in runs.items():
        if run.history.startswith(all_heavy):
            assert len(run.persistent) >= instance.h * len(blocks)
        alone = Run(decoy, v)
        if all(sum(i in alone.persistent and y[i] != v[i] for i in b) >= instance.h for b in blocks):
            assert run.output == (all_heavy + alone.history, alone.target)
            hidden += 1
    return hidden


def check_jumps(instance, runs):
    """Proposition 7.1, first step: until the sink is reached, every jump increases the history."""
    for start in runs:
        histories = [runs[v].history for v in jumps(instance, start)][:-1]
        assert all(a < b for a, b in zip(histories, histories[1:]))


def violates_holt_klee(instance, runs):
    """Does some 3-face lack three internally disjoint directed paths from its source to its sink?"""
    for face in product((0, 1, FREE), repeat=instance.dimension):
        free = free_coordinates(face)
        if len(free) != 3:
            continue
        arrows = {v: [flip(v, i) for i in free if runs[v].target[i] != v[i]] for v in vertices(face)}

        def paths(v):
            return [[v] + p for w in arrows[v] for p in paths(w)] or [[v]]

        source = next(v for v in arrows if len(arrows[v]) == 3)
        interiors = [set(p[1:-1]) for p in paths(source)]
        if not any(not (a & b or a & c or b & c) for a, b, c in combinations(interiors, 3)):
            return True
    return False


def first_superquadratic_dimension():
    """The least n at which Theorem 6.1 rules out success with probability 1/2 in n^2 classical queries."""
    found = []
    for levels in range(3, 14):          # Fewer levels give P^L < n^2, and more give n > 2^56.
        for h in range(1, 2000):
            c = 4 * h * 16**levels       # n = c P
            low, high = 1, c * c + 1
            while low < high:            # the least P with P^L > n^2
                middle = (low + high) // 2
                low, high = (low, middle) if middle ** (levels - 2) > c * c else (middle + 1, high)
            n = c * low
            if math.log(2 * (n * n + 1) * (levels + 1) * n) < h / 4:
                found.append(n)
                break
    return min(found)


def main():
    check_square()
    cubes = hidden = violations = 0
    for (m, h, lengths), seed in product(SMALL, range(3)):
        instance = Instance(len(lengths) - 1, m, h, seed, lengths)
        runs = {v: Run(instance, v) for v in vertices((FREE,) * m)}
        check_unique_sinks(instance, runs)
        check_no_cycles(runs)
        check_jumps(instance, runs)
        cubes += 1
        hidden += check_first_phase(instance, runs)
        violations += violates_holt_klee(instance, runs)
    print(f"{cubes} small cubes pass; the decoy hid the first phase at {hidden} vertices")
    print(f"{violations} of them have a 3-face that violates the Holt-Klee condition")
    print(f"the bound first exceeds n^2 at n = 2^{math.log2(first_superquadratic_dimension()):.2f}")


if __name__ == "__main__":
    main()
