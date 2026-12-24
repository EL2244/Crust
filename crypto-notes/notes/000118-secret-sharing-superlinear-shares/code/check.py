#!/usr/bin/env python3
"""Checks certificates for lower bounds on the sum of share entropies of perfect schemes.

Usage: python3 check.py FILE...

The first line of a file names an access structure: "grid D" or "latin m".
Every further line "X Y Z s" has three sets of parties (hexadecimal bit masks) and a bit s.
It stands for the Shannon inequality I(X;Y|Z) >= 0 if s = 0, and I(X;Y|Z,S) >= 0 if s = 1.

In a perfect scheme H(A,S) = H(A) for authorized A, and H(A,S) = H(A) + H(S) otherwise.
After this substitution each inequality is a linear form in H(S) and the joint entropies H(A).
The file is accepted if these forms add up to  sum_{v in V0} H(v) - c H(S),
where V0 and c are fixed below by the first line. All arithmetic is on integers.
"""
import sys
from collections import defaultdict


def grid(D):
    """Points [D] x [2D^2], then lines y = ax + b with a in [D], b in [D^2]; c = D^4."""
    points = [(x, y) for x in range(1, D + 1) for y in range(1, 2 * D * D + 1)]
    lines = [(a, b) for a in range(1, D + 1) for b in range(1, D * D + 1)]
    edges = [(1 << i) | (1 << (len(points) + j)) for i, (x, y) in enumerate(points)
             for j, (a, b) in enumerate(lines) if y == a * x + b]
    n = len(points) + len(lines)
    return n, edges, range(n), D ** 4


def latin(m):
    """Parties p_a = a, q_b = m + b, y_r = 2m + r; V0 = P and Q; c = m^2."""
    Q = (2 ** m - 1) << m
    minimal = [(1 << a) | (Q ^ (1 << (m + b))) | (1 << (2 * m + (a + b) % m))
               for a in range(m) for b in range(m)]
    return 3 * m, minimal, range(2 * m), m * m


def check(path):
    with open(path) as f:
        name, size = f.readline().split()
        n, minimal, V0, c = {"grid": grid, "latin": latin}[name](int(size))
        form = defaultdict(int)
        count = 0
        for line in f:
            X, Y, Z, s = (int(w, 16) for w in line.split())
            if s not in (0, 1) or min(X, Y, Z) < 0 or (X | Y | Z) >> n:
                raise ValueError("malformed line: " + line)
            count += 1
            for A, sign in ((X | Z, 1), (Y | Z, 1), (X | Y | Z, -1), (Z, -1)):
                if A:
                    form[A] += sign
                if s and not any((A & B) == B for B in minimal):
                    form["S"] += sign
    target = {1 << v: 1 for v in V0}
    target["S"] = -c
    ok = {A: w for A, w in form.items() if w} == target
    print(f"{path}: {n} parties, {count} inequalities, bound {c} H(S):",
          "accepted" if ok else "REJECTED")
    return ok


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    sys.exit(0 if all([check(p) for p in sys.argv[1:]]) else 1)
