#!/usr/bin/env python3
"""The finite computations in "An Inequality for Quantum Entropy beyond Strong
Subadditivity", in exact arithmetic.

A linear form in entropies is a dictionary {set of systems: coefficient}.
"""
from itertools import combinations, permutations, product


def total(*forms):
    out = {}
    for form in forms:
        for subset, coefficient in form.items():
            out[subset] = out.get(subset, 0) + coefficient
    return {subset: c for subset, c in out.items() if subset and c}


def times(n, form):
    return {subset: n * c for subset, c in form.items()}


def S(x, given=()):
    return total({frozenset(x) | frozenset(given): 1}, {frozenset(given): -1})


def I(x, y, given=()):
    return total(S(x, given), times(-1, S(x, set(y) | set(given))))


def ZY(a, b, c, d):
    return total(I(a, b), times(2, I(c, d, a)), I(c, d, b),
                 I(a, c, d), I(a, d, c), times(-1, I(c, d)))


def check(claim, holds):
    print("ok    " if holds else "FAILED", claim)
    if not holds:
        raise SystemExit(1)


# Theorem 7.1: the vector f(J) = g(labels of J).

def g(labels):
    return 4 if set(labels) == set("ab") else (0, 2, 3, 4, 4)[len(labels)]


def value_at_f(form):
    return sum(c * g({v for v, _ in subset}) for subset, c in form.items())


# The value of a basic inequality at f depends only on the label sets of X, Y
# and Z. These may overlap, so the 16^3 triples cover every instance.
label_sets = [set(w) for k in range(5) for w in combinations("abcd", k)]
triples = list(product(label_sets, repeat=3))
check("f satisfies strong subadditivity",
      all(g(x | z) + g(y | z) >= g(x | y | z) + g(z) for x, y, z in triples))
check("f satisfies weak monotonicity",
      all(g(x | y) + g(x | z) >= g(y) + g(z) for x, y, z in triples))
delta = total(*(S([(v, i)], [(v, j)]) for v, n in zip("abcd", (6, 6, 8, 8))
                for i, j in permutations(range(1, n + 1), 2)))
left = total(ZY(*([(v, 1)] for v in "abcd")), times(10**5, delta))
check("at f the penalty is 0 and the inequality has left side -1",
      (value_at_f(delta), value_at_f(left)) == (0, -1))


# Lemma 2.1: the five-system inequality.

def read_e_as_a(form):
    return total(*({frozenset("a" if v == "e" else v for v in subset): c}
                   for subset, c in form.items()))


seven = [I("a", "b"), I("c", "d", "a"), I("c", "d", "b"), times(-1, I("c", "d")),
         I("c", "d", "e"), I("e", "c", "d"), I("e", "d", "c")]
five = total(*seven, times(3, I("ab", "e", "cd")))
ten = "a,b,e a,e,c a,e,d b,e,c b,e,d a,e,bcd b,e,acd c,d,ae c,d,be cd,e,ab"
check("the five-system expression is a sum of ten conditional mutual informations",
      five == total(*(I(*term.split(",")) for term in ten.split())))
check("its first seven terms give ZY when e is read as a",
      read_e_as_a(total(*seven)) == ZY(*"abcd"))


# Section 7.2, Step 3: the expression after cancellation and its error terms.

def entropies(**coefficients):
    return {frozenset(subset): c for subset, c in coefficients.items()}


line1 = entropies(ac=1, ad=1, bc=1, bd=1, abcd=3, c=-2, d=-2, ab=-1, acd=-1, bcd=-1)
line2 = entropies(ce=2, de=2, e=-1, cde=-3)
listed = {frozenset(w) for w in "a b c d ab ac ad bc bd acd bcd abcd".split()}
check("the expression after cancellation is correct",
      five == total(line1, line2, times(-3, S("ab", "cde"))))
check("it uses only the listed label sets", set(line1) | set(read_e_as_a(line2)) <= listed)
check("it gives ZY",
      total(line1, read_e_as_a(line2), times(-3, S("ab", "cd"))) == ZY(*"abcd"))
check("the errors are 14 and 48",
      (sum(map(abs, line1.values())),
       sum(abs(c) * (4 * len(subset & set("cd")) + 1) for subset, c in line2.items())) == (14, 48))
q, s, size_B = 4, 9, 2
error = 3 * (4 * size_B + 2) + 14 + 48
check("the total error is 92, and the constant is below 10^5",
      error == 92 and error * q * (16 * s + 33) < 10**5)


# Figure 4: the sets whose typical projectors are applied.

boxes = [frozenset(box.split()) for box in (
    "a1,b1,c1,d1,a1 c1,b1 d1,a1 b1 c1 d1,a2 d2,a2 c2 d2,b2 c3,b2 c3 d3,"
    "a3 b3,c6 d6,a3 b3 c6 d6,c4,c5,c4 c5,d4,d5,d4 d5").split(",")]
traced = {"c5", "d5", "c6", "d6"}
last_row = set("a4 a5 a6 b4 b5 b6 c7 c8 d7 d8".split())
boxed = set().union(*boxes)


def systems(sizes):
    return {f"{v}{i}" for v, n in zip("abcd", sizes) for i in range(1, n + 1)}


check("any two boxes are disjoint or nested",
      all(x <= y or y <= x or not x & y for x, y in combinations(boxes, 2)))
check("the figure shows each of the 28 systems once",
      boxed | last_row == systems((6, 6, 8, 8)) and not boxed & last_row)
check("C acts on the boxed systems that are not traced out",
      boxed - traced == systems((3, 3, 4, 4)))
check("the boxes that avoid the traced systems have exactly the listed label sets",
      {frozenset(x[0] for x in box) for box in boxes if not box & traced} == listed)
