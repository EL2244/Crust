# usage: taylor.py k t_A t_B l_A table (t is t_B).
# Writes the numbers j! (n/t)^j G_j(u) as doubles, for j <= 170 and u, v <= l_A.
# The arithmetic is exact, except for one truncation at 2^-384.
# An entry x has an error of at most 2^-52 |x| + 2^(l_A - 384).
import sys
from array import array
from math import factorial, perm
from operator import add

k, ta, t, l = map(int, sys.argv[1:5])
n = 2 * k
J = 170
P = 384
W = 768
# coefficients of n (n - 1) .. (n - t + 1) p_t(y), by the three-term recurrence
a, b = [], [1]
for i in range(t):
    m = i * (n - i + 1)
    a, b = b, [x - m * y for x, y in zip([0] + b, a + [0, 0])]
den = perm(n, t)
kap = []  # kap[s][j] = floor(2^P (n/t)^j p_t^(j)(n - 2 t_A s))
for s in range(l + 1):
    y = n - 2 * ta * s
    c = b[::-1]
    row = []
    for j in range(J + 1):  # repeated synthetic division gives the Taylor coefficients at y
        v = 0
        for i, x in enumerate(c):
            v = v * y + x
            c[i] = v
        row.append(((c.pop() if c else 0) * factorial(j) * n**j << P) // (den * t**j))
    kap.append(row)
X = 1 << W  # a polynomial in z is stored as its value at X
kraw = [(1 + X) ** (l - s) * (1 - X) ** s for s in range(l + 1)]
half = X >> 1
off = sum(half << W * w for w in range(l + 1))
nb = W // 8
out = array('d')
for j in range(J + 1):
    assert max(abs(kap[s][j]) for s in range(l + 1)) << 2 * l < half
    v = [kap[s][j] * kraw[s] for s in range(l + 1)]
    res = []
    while v:
        res.append(v[-1])
        v = list(map(add, v, v[1:]))  # res[l - u] = sum_s C(l - u, s - u) v_s
    for u in range(l + 1):
        by = (res[l - u] + off).to_bytes(nb * (l + 1), 'little')
        sc = (-1) ** u * 2.0 ** (u - l - P)
        out.extend(float(int.from_bytes(by[i : i + nb], 'little') - half) * sc for i in range(0, len(by), nb))
open(sys.argv[5], 'wb').write(out.tobytes())
print('table', k, ta, t, l, 'mass at j = u = 0:', sum(out[: l + 1]))
