"""Checks that the strategy in sets/strategy.txt is balanced, and computes how often it keeps a run.

    python3 strategy.py

check.py calls this file for the numbers s, kappa_1 and kappa_2. README.md describes the lines of the strategy.
"""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from exact import Fr, need, show, up

STATES = [None, (0, 1), (0, 2), (1, 1), (1, 2)]  # the positive counter and its value, cut at 2


def numbers(p):
    """Returns the depth, the number of inner nodes, s_*, and two upper bounds on the probability of a disagreeing run:
    one if Alice decodes correctly, and one whatever she decodes."""
    nodes, q = [list(map(int, x.split())) for x in open(Path(__file__).parent / "sets" / "strategy.txt")], Fr(1, p)
    total = {"nodes": 0, "s": 0, 0: 0, 1: 0}
    none = {(x, c): 0 for x in (0, 1) for c in STATES}

    def leaf(rule, A, B):
        sums = [[sum(y for c, y in B.items() if c and c[0] == x and min(c[1], 2) == i) for i in (1, 2)] for x in (0, 1)]
        g = min(A[x] * ((rule >> x & 1) * sums[x][0] + sums[x][1]) for x in (0, 1))
        keep = {None: 0}
        for x, (one, more) in enumerate(sums):
            keep[x, 1], keep[x, 2] = one and max(0, g / A[x] - more) / one, more and min(1, g / A[x] / more)
            need(0 <= keep[x, 1] <= 1 and A[x] * (keep[x, 1] * one + keep[x, 2] * more) == g, "a leaf is not balanced")
            total[1 - x] += up(A[1 - x] * sum(y * q ** c[1] * keep[x, min(c[1], 2)] for c, y in B.items() if c and c[0] == x))
        total["s"] += g
        return {(x, c): up(keep[c]) if c and c[0] != x else 0 for x, c in none}

    def visit(i, depth, A, B):
        """A is (A_0, A_1) and B maps the counters to the sum of the products B. Returns, for each bit of Alice and state of the counters,
        a bound on the probability that the run ends disagreeing, whatever she decodes."""
        if i < 0 or nodes[i][1] == 0:
            return none
        number, d, v, *after = nodes[i][:6]
        need(number == i and d == depth and v in (0, 1) and min(A) > 0 and nodes[i][6] < 4096 and all(0 <= x <= 4096 for x in nodes[i][6:]), f"node {i}")
        ga, ph, *th = (Fr(x, 4096) for x in nodes[i][6:]) if d > 1 else (0, 0, 1, 1, 1, 0, 0)
        one = lambda c: th[c and min(c[1], 2) + 2 * (c[0] == v) or 0]
        total["nodes"] += 1
        value = []
        for outcome, own, other in (0, 1 - ga, 1 - ph), (1, 1 - q * (1 - ga), ph), (2, ga, ph):
            new = {c: y * (one(c) if outcome == 1 else 1 - one(c)) for c, y in B.items()}
            for c, y in B.items() if outcome == 0 else ():
                if not c or c[0] != v:  # otherwise both counters become positive
                    raised = 1 - v, c[1] + 1 if c else 1
                    new[raised] = new.get(raised, 0) + y * one(c)
            A2 = [A[x] * (own if x == v else other) for x in (0, 1)]
            value.append(visit(after[outcome], d - 1, A2, new) if d > 1 else none if outcome else leaf(nodes[i][6], A2, new))
        out = {}
        for x, c in none:
            c0, o1, o0 = (y[x, c] for y in value)
            c1 = 0 if c and c[0] == v else value[0][x, (1 - v, 2 if c else 1)]
            if x == v:
                out[x, c] = up((1 - one(c)) * ((1 - ga) * c0 + ga * o0) + one(c) * (q * (1 - ga) * c1 + (1 - q * (1 - ga)) * o1))
            else:
                out[x, c] = up((1 - one(c)) * ((1 - ph) * c0 + ph * o0) + one(c) * ((1 - ph) * max(c1, o1) + ph * o1))
        return out

    worst = visit(0, nodes[0][1], [Fr(1), Fr(1)], {None: Fr(1)})
    return nodes[0][1], total["nodes"], total["s"], max(total[0], total[1]), max(worst[0, None], worst[1, None])


if __name__ == "__main__":
    depth, count, s, k1, k2 = numbers(53)
    print(f"depth {depth}, {count} inner nodes, balanced")
    print(f"{show(s - Fr(1, 10**7), 7)} <= s_* <= {show(s, 7)}")
    print(f"a run is disagreeing with probability at most {show(k1, 7)} if Alice decodes correctly, and {show(k2, 7)} otherwise")
