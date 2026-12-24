#!/usr/bin/env python3
"""Finite checks for the paper: exhaustive on small cubes, and the numerical constants."""
import itertools, math
from fractions import Fraction as Fr
fails = 0
def report(name, bad, total):
    global fails
    fails += bad + (total == 0)
    print(f"{name}: {total} cases, {bad} failures")

def sens(f, n): return [sum(f[x] != f[x ^ (1 << i)] for i in range(n)) for x in range(1 << n)]
def faces(n):
    for i in range(n):
        for j in range(i + 1, n):
            for x in range(1 << n):
                if not (x >> i) & 1 and not (x >> j) & 1:
                    yield (x, x | 1 << i, x | 1 << i | 1 << j, x | 1 << j)   # in cyclic order
def edges(n): return [(x, x | 1 << i) for i in range(n) for x in range(1 << n) if not (x >> i) & 1]
def delta(f, q): return abs(f[q[0]] - f[q[1]] + f[q[2]] - f[q[3]])
def phi(f, n): return Fr(4, 1 << n) * (Fr(sum(f[a] != f[b] for a, b in edges(n)), 2) + sum(delta(f, q) for q in faces(n)))
def common(f, g, a, b): return f[a] != f[b] and g[a] != g[b]
def bad(f, g, q):
    for k in range(4):
        y, c1, c2 = q[k], common(f, g, q[k], q[k - 1]), common(f, g, q[k], q[(k + 1) % 4])
        if c1 and c2: return True
        if not c1 and not c2:
            for s, t in ((f, g), (g, f)):
                if s[y] == 1 and sum(s[z] for z in q) == 1 and t[y] == 0: return True
    return False

# moment inequality: all pairs of monotone functions on 4 variables
n = 4
def monotone(n):
    if n == 0: return [(0,), (1,)]
    m = monotone(n - 1)
    return [a + b for a in m for b in m if all(u <= v for u, v in zip(a, b))]
mono = monotone(n); S = {f: sens(f, n) for f in mono}; b = t = 0
for q, th in ((2.5, 0.9961), (2.51, 0.99986)):
    for c in [None] + list(range(1 << n)):
        w = [1.0 if c is None else th ** bin(x ^ c).count("1") for x in range(1 << n)]
        P = {f: sum(w[x] * S[f][x] ** q for x in range(1 << n)) for f in mono}
        for f, g in itertools.combinations(mono, 2):
            t += 1
            if max(P[tuple(map(min, f, g))], P[tuple(map(max, f, g))]) > P[f] + P[g] + 1e-9: b += 1
report("moment inequality", b, t)
m5 = [f for f in monotone(5) if max(sens(f, 5)) <= 2]
def minterms(f, n): return [x for x in range(1 << n) if f[x] and all(not f[x ^ 1 << i] for i in range(n) if x >> i & 1)]
report("monotone functions of sensitivity at most 2", sum(len(minterms(f, 5)) > 4 for f in m5), len(m5))

# inequality on one face, and the slack inequality on all pairs of functions of 3 variables
b = 0; q = (0, 1, 3, 2); lit = lambda f, i: all(f[x] != f[x ^ 1 << i] and f[x] == f[x ^ 1 << (1 - i)] for x in range(4))
for f in itertools.product((0, 1), repeat=4):
    for g in itertools.product((0, 1), repeat=4):
        e = delta(f, q) + delta(g, q) - delta(tuple(map(min, f, g)), q)
        k = sum(f[z] == g[z] == 0 and any(s[z ^ 1] and s[z ^ 2] and not u[z ^ 1] and not u[z ^ 2] for s, u in ((f, g), (g, f))) for z in range(4))
        b += e < k + bad(f, g, q) - (lit(f, 0) and lit(g, 1) or lit(f, 1) and lit(g, 0))
report("inequality on a face", b, 256)
n = 3; F3 = list(itertools.product((0, 1), repeat=8)); P3 = {f: phi(f, n) for f in F3}; Q3 = list(faces(n)); b = t = 0
for f, g in itertools.combinations_with_replacement(F3, 2):
    lam = P3[f] + P3[g] - P3[tuple(map(min, f, g))]
    mu = [sum(common(f, g, x, x ^ 1 << i) for i in range(n)) for x in range(8)]
    t += 1; b += lam < Fr(sum(mu), 8) + Fr(4 * sum(bad(f, g, q) for q in Q3), 8) or Fr(sum(u * u for u in mu), 8) > 2 * lam
report("slack inequality", b, t)

# closure of the class K on 5 variables
forms = {1: [lambda a: a], 2: [lambda a, b: a & b, lambda a, b: a | b],
         3: [lambda a, b, c: a & (b | c), lambda a, b, c: a | (b & c), lambda a, b, c: (a & b) | (c & (a | b))],
         4: [lambda a, b, c, d: (a | b) & (c | d), lambda a, b, c, d: (a & b) | (c & d)]}
def klass(n):
    N = 1 << n; full = (1 << N) - 1
    par = [sum((bin(x & s).count("1") & 1) << x for x in range(N)) for s in range(N)]
    K = {0, full}
    for k in forms:
        for asg in itertools.product(range(k + 1), repeat=n):
            bl = [sum(1 << i for i in range(n) if asg[i] == j) for j in range(1, k + 1)]
            if all(bl):
                for neg in itertools.product((0, full), repeat=k):
                    K.update(F(*[par[s] ^ e for s, e in zip(bl, neg)]) for F in forms[k])
    return K
n = 5; K = klass(n); N = 1 << n; E5 = edges(n); Q5 = list(faces(n))
tab = {f: tuple(f >> x & 1 for x in range(N)) for f in K}
em = {f: sum((tab[f][a] != tab[f][c]) << i for i, (a, c) in enumerate(E5)) for f in K}
lone = {f: sum(1 << y for y in {z for q in Q5 if sum(tab[f][u] for u in q) == 1 for z in q if tab[f][z]}) for f in K}
b = t = 0; Kl = sorted(K)
for i, f in enumerate(Kl):
    ef, lf = em[f], lone[f]
    for g in Kl[i:]:
        if not ef & em[g] and not lf & ~g and not lone[g] & ~f:
            t += 1; b += (f & g) not in K
report(f"closure of K ({len(K)} functions)", b, t)

# constants
C = [("condition at (1/2, 0.9961)", 2 * (2 * Fr(9961, 10000) ** 2) ** 3 >= Fr(5, 2) ** 3),
     ("condition at (0.51, 0.99986)", (2 * Fr(99986, 100000) ** 2) ** 151 >= Fr(251, 100) ** 151 * Fr(51, 100) ** 51),
     ("1500", (Fr(39, 10000) * 1500) ** 2 >= 2 ** 5), ("531", 8 * 531 ** 2 >= 1500 ** 2), ("11", 1500 < 2 ** 11),
     ("0.5103", 2.5103 * 0.5103 ** (0.5103 / 1.5103) < 1.9999),
     ("0.51037", 2.51037 * 0.51037 ** (0.51037 / 1.51037) < 2 < 2.51038 * 0.51038 ** (0.51038 / 1.51038)), ("34", 2 * 12 ** 2 <= 17 ** 2),
     ("55", 2 * math.sqrt(207) * math.log2(2 + math.sqrt(3)) <= 55), ("1/3", 3 * 69 <= 207),
     ("1299", 640 * 2 < 1299), ("910", Fr(1301, 1300) ** 910 >= 2), ("2736", 2 * 1370 - 4 == 2736 > 3 * 910),
     ("394848", 12 * 12 * 2742 == 394848 < 400000), ("361920", 12 * (2740 + 10 * 2742) == 361920)]
report("constants", sum(not ok for _, ok in C), len(C))
print("total failures:", fails)
raise SystemExit(fails > 0)
