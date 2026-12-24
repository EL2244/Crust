#!/usr/bin/env python3
"""Builds the formula for toy games and carries out its short refutation.

A variable is a positive integer, and a literal is a variable or its negative.
A word is a list of K variables, least significant first.
A line (a, d) is the inequality  sum of a[v] * v  >=  d.
"""
from collections import namedtuple
from itertools import combinations, count, product

from sizes import clause_count, word_length


class Proof:
    """The axioms and the three rules. Every line is made by one of them."""

    def __init__(self):
        self.clauses = set()
        self.length = 0
        self.largest = 0

    def _line(self, a, d):
        a = {v: c for v, c in a.items() if c}
        self.length += 1
        self.largest = max([self.largest, *map(abs, a.values())])
        return a, d

    def clause(self, *literals):
        assert frozenset(literals) in self.clauses
        return self._line({abs(x): 1 if x > 0 else -1 for x in literals},
                          1 - sum(x < 0 for x in literals))

    def bound(self, literal):
        """The literal is at least 0."""
        if literal > 0:
            return self._line({literal: 1}, 0)
        return self._line({-literal: -1}, -1)

    def add(self, line, *others):
        """Adds two lines at a time."""
        for b, d in others:
            a = dict(line[0])
            for v, c in b.items():
                a[v] = a.get(v, 0) + c
            line = self._line(a, line[1] + d)
        return line

    def times(self, t, line):
        a, d = line
        assert t > 0
        return self._line({v: t * c for v, c in a.items()}, t * d)

    def divide(self, line, t):
        a, d = line
        assert t > 0 and all(c % t == 0 for c in a.values())
        return self._line({v: c // t for v, c in a.items()}, -(-d // t))


# An input or gate: its words in the two halves, and the line Q - P >= 0.
Gate = namedtuple("Gate", "P Q line")


def refute(w, n, L, k):
    """Writes down each part of the formula, followed by its derivation."""
    K, T = word_length(w, k), 2 ** (k + 1) * (w + 3)
    proof, fresh = Proof(), count(1)
    clause, bound = proof.clause, proof.bound
    add, times, divide = proof.add, proof.times, proof.divide

    def require(*literals):
        proof.clauses.add(frozenset(literals))

    def word():
        return [next(fresh) for _ in range(K)]

    def binary(lines):
        """Adds lines with multipliers 1, 2, 4, ..."""
        return add(*[times(2 ** i, line) for i, line in enumerate(lines)])

    def nonnegative(A):
        return binary([bound(x) for x in A])

    def gate(P, Q, line):
        expected = {x: 2 ** i for i, x in enumerate(Q)}
        expected.update({x: -2 ** i for i, x in enumerate(P)})
        assert line == (expected, 0)
        return Gate(P, Q, line)

    def full_adder(a, b, c, s, d):
        """Derives a + b + c - s - 2d >= 0."""
        carry = divide(add(clause(a, b, -d), clause(a, c, -d),
                           clause(b, c, -d), bound(-d)), 2)
        both = add(*[divide(add(clause(x, y, -d), clause(x, z, -d),
                                clause(x, -y, -z, -s), bound(-d),
                                times(2, bound(-s))), 3)
                     for x, y, z in ((a, b, c), (b, a, c), (c, a, b))])
        return divide(add(times(4, carry), clause(a, b, c, -s), times(2, both)), 7)

    def addition(A, B, G):
        """Requires [A + B = G], and derives A + B >= G and G >= A + B."""
        d = [next(fresh) for _ in range(K + 1)]
        require(-d[0])
        require(-d[K])
        for i in range(K):
            summands = A[i], B[i], d[i]
            for bits in product((0, 1), repeat=3):
                require(*[-x if bit else x for x, bit in zip(summands, bits)],
                        G[i] if sum(bits) % 2 else -G[i])
            for x, y in combinations(summands, 2):
                require(x, y, -d[i + 1])
                require(-x, -y, d[i + 1])
        at_least, at_most = (
            binary([full_adder(*[sign * x for x in (A[i], B[i], d[i], G[i], d[i + 1])])
                    for i in range(K)])
            for sign in (1, -1))
        return (add(at_least, clause(-d[0]), times(2 ** K, bound(d[K]))),
                add(at_most, bound(d[0]), times(2 ** K, clause(-d[K]))))

    def weight():
        P, Q, lines = word(), word(), []
        for i in range(K):
            if i < k + 2:
                require(-P[i], Q[i])
                lines.append(clause(-P[i], Q[i]))
            else:
                require(-P[i])
                require(-Q[i])
                lines.append(add(clause(-P[i]), bound(Q[i])))
        return gate(P, Q, binary(lines))

    def plus(g, h):
        P, Q = word(), word()
        return gate(P, Q, add(addition(g.P, h.P, P)[0], addition(g.Q, h.Q, Q)[1],
                              g.line, h.line))

    def merge_cases(P, Q, cases):
        """Derives Q - P >= 0 from its two cases, one bit at a time from the top."""
        low = [[]]  # low[r] holds the bound on the lowest r bits, if r > 0
        for r in range(K - 1):
            low.append([add(times(2 ** r, add(bound(-Q[r]), bound(P[r]))), *low[-1])])
        high = []  # holds the line H >= 0 for the bits so far, if any
        for i in range(1, K + 1):
            nearly = add(bound(Q[K - i]), bound(-P[K - i]), *[times(2, x) for x in high])
            tight = []
            for case in cases:
                top = divide(add(case, *low[K - i]), 2 ** (K - i))
                tight.append(divide(add(top, times(2 ** i - 1, nearly)), 2 ** i))
            high = [divide(add(*tight), 2)]
        return high[0]

    def max_or_min(is_max, g, h):
        G, sigma, cases = (word(), word()), (next(fresh), next(fresh)), []
        chooser = 0 if is_max else 1  # the half whose sigma gives the two cases
        for argument, sign in ((g, -1), (h, 1)):
            slack, equation = (word(), word()), []
            for half, A in enumerate((argument.P, argument.Q)):
                equation.append(addition(A, slack[half], G[half]) if is_max
                                else addition(G[half], slack[half], A))
                for x in slack[half]:
                    require(sign * sigma[half], -x)
            other_case = sign * sigma[chooser]
            no_slack = add(binary([clause(other_case, -x) for x in slack[chooser]]),
                           bound(other_case))
            cases.append(add(equation[chooser][0], no_slack, equation[1 - chooser][1],
                             nonnegative(slack[1 - chooser]), argument.line))
        return gate(*G, merge_cases(*G, cases))

    def best(is_max, gates):
        result = gates[0]
        for g in gates[1:]:
            result = max_or_min(is_max, result, g)
        return result

    def max_moves(copies):
        return best(True, [plus(weight(), g) for g in copies])

    # Backward induction. A layer is a list of vertices, and a vertex a list of copies.
    layer = [[weight() for _ in range(L)] for _ in range(n)]
    for vertices in [n] * w + [1]:
        layer = [[best(False, [max_moves(v) for v in layer]) for _ in range(L)]
                 for _ in range(vertices)]
    out = max_moves(layer[0])

    # Max wins the first instance and loses the second.
    def constant(value):
        A = word()
        for i, x in enumerate(A):
            require(x if value >> i & 1 else -x)
        return A

    U, V, U1, V1 = constant(T), constant(T - 1), word(), word()
    wins = add(addition(U, U1, out.P)[1], nonnegative(U1),
               binary([clause(x) if T >> i & 1 else bound(x) for i, x in enumerate(U)]))
    loses = add(addition(out.Q, V1, V)[1], nonnegative(V1),
                binary([bound(-x) if (T - 1) >> i & 1 else clause(-x)
                        for i, x in enumerate(V)]))
    assert add(out.line, wins, loses) == ({}, 1)  # 0 >= 1

    assert len(proof.clauses) == clause_count(w, n, L, k)
    assert max(map(len, proof.clauses)) == 4
    assert proof.largest <= 2 ** (2 * K)
    return proof


if __name__ == "__main__":
    for w, n, L, k in ((0, 2, 2, 1), (0, 2, 2, 8), (0, 2, 2, 32), (1, 2, 2, 2)):
        proof = refute(w, n, L, k)
        print(f"w={w} n={n} L={L} k={k}: {len(proof.clauses)} clauses, "
              f"{proof.length / len(proof.clauses):.2f} lines per clause, "
              f"coefficients of up to {proof.largest.bit_length()} bits")
