#!/usr/bin/env python3
"""The paper's construction over small fields (Sections 2.4 and 2.6). No proof depends on it."""
from collections import defaultdict
from itertools import product


def reduce_by(basis, vector):
    """Reduce a vector over F_2, held as an integer, by a basis indexed by leading bits."""
    while vector and vector.bit_length() in basis:
        vector ^= basis[vector.bit_length()]
    return vector


def insert(basis, vector):
    """Add a vector to the basis, and say whether it was independent."""
    vector = reduce_by(basis, vector)
    if vector:
        basis[vector.bit_length()] = vector
    return vector != 0


def vertex_dimension(Q, girth, bar):
    """The exact dimension of L_v over the field with q = Q^2 elements.

    The triangles at the vertex are the points (x, y, z_1) for girth 6, and (x, y, z_1, z_2) for
    girth 8. Around an edge of one type only x varies, so the functions of low degree there are
    spanned by the monomials whose exponent of x is below q/2. Around an edge of the other type,
    x and w_r = z_r + x^r y^T are constant, where T is Q with the bar and 1 without it. We rewrite
    each monomial in x, y and the w_r, and keep the terms whose exponent of y is at least q/2.
    L_v is the kernel of this linear map. Its matrix has entries in F_2, so its rank can be
    computed there.
    """
    q, T, extra = Q * Q, Q if bar else 1, girth // 2 - 2

    def exponent(n):  # t^q = t
        return (n - 1) % (q - 1) + 1 if n else 0

    def weights(powers):  # the exponents of x and y in the product of the (x^r y^T)^(powers_r)
        return sum(r * c for r, c in enumerate(powers, 1)), T * sum(powers)

    odd_binomials = [[j for j in range(q) if j & c == j] for c in range(q)]
    # The map commutes with scaling x and y, so it splits into small blocks.
    bases, columns = defaultdict(dict), defaultdict(dict)
    dimension = 0
    for powers in product(range(q), repeat=extra):
        wx, wy = weights(powers)
        terms = [(tuple(c - j for c, j in zip(powers, js)), *weights(js))
                 for js in product(*(odd_binomials[c] for c in powers))]
        for a, b in product(range(q // 2), range(q)):
            block = (a + wx) % (q - 1), (b + wy) % (q - 1)
            column, image = columns[block], 0
            for w, dx, dy in terms:
                if exponent(b + dy) >= q // 2:
                    monomial = exponent(a + dx), exponent(b + dy), w
                    image ^= 1 << column.setdefault(monomial, len(column))
            dimension += not insert(bases[block], image)
    return dimension


def lamps_go_out_for_q_4():
    """Whether the cochain phi is a coboundary on X itself, when K is the field with 4 elements."""
    times = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    bar = square = [0, 1, 3, 2]
    I = {0, 1}

    def multiply(g, h):
        mu = (times[g[0]][bar[h[1]]], times[g[1]][bar[h[2]]], times[g[2]][bar[h[0]]],
              times[square[g[0]]][bar[h[1]]])
        return tuple(a ^ b ^ c for a, b, c in zip(g, h, (0, 0, 0) + mu))

    def u(i, t):
        return tuple(t if j == i else 0 for j in range(7))

    index = {g: n for n, g in enumerate(product(range(4), repeat=7))}
    coboundaries = {}
    for i in range(3):
        for g in index:
            if g[i] == 0:  # one triangle from each edge of type i
                insert(coboundaries, sum(1 << index[multiply(g, u(i, t))] for t in range(4)))
    phi = sum(1 << n for g, n in index.items() if set(g[:3]) <= I)
    return reduce_by(coboundaries, phi) == 0


if __name__ == "__main__":
    print("girth   q  bar  triangles  dim L_v  code angle")
    cases = [(Q, 6, bar) for bar in (False, True) for Q in (2, 4, 8)] + [(2, 8, True), (4, 8, True)]
    for Q, girth, bar in cases:
        size, dimension = (Q * Q) ** (girth // 2), vertex_dimension(Q, girth, bar)
        print(f"{girth:5} {Q * Q:3}  {'yes' if bar else 'no':>3} {size:10} {dimension:8}"
              f" {360 * dimension / size:11.2f}")
    out = lamps_go_out_for_q_4()
    print("For q = 4, phi is a coboundary on X:", out)
    raise SystemExit(not out)
