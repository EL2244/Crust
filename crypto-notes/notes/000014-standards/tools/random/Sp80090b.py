#!/usr/bin/env python3
"""Sp80090b.py SEED COUNT: vectors on random inputs. The vetted functions come from hashlib and the cryptography
package, the formulas from Python's fractions and decimals, and the tests from counting over whole runs and windows."""
import hashlib, itertools, os, random, sys
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import ceil, comb
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../convert"))
from Sp80090a import Ctr, x
from Sp80090b import HASHES, vetted
getcontext().prec = 80
rng = random.Random(int(sys.argv[1]))
b = lambda s: "b" + "".join(str(int(v)) for v in s)
q = lambda *v: " ".join(f"{F(t).numerator} {F(t).denominator}" for t in v)
dec = lambda t: D(t.numerator) / D(t.denominator) if isinstance(t, (F, int)) else t
real = lambda t: int((dec(t) * 10**9 + D("0.5")).to_integral_value("ROUND_FLOOR"))
exp2 = lambda t: F(2) ** t if t.denominator == 1 else D(2) ** dec(t)
log2 = lambda t: dec(t).ln() / D(2).ln()
ratio = lambda top: F(rng.randrange(1, 10 * top + 1), rng.choice([10, 10, 7, 20]))
near = lambda n: max(n + rng.choice([0, 0, 1, -1]), 0)
tail = lambda n, p, k: sum(comb(n, j) * p**j * (1 - p)**(n - j) for j in range(k, n + 1))
crit = lambda n, p, c: next((k for k, s in enumerate(itertools.accumulate(
    comb(n, j) * p**j * (1 - p)**(n - j) for j in range(n))) if s >= c), n)

def output_entropy(n_in, n_out, nw, h):
    high, n = dec(exp2(-h)), min(n_out, nw)
    low, m = (1 - high) / (2**n_in - 1), D(2) ** (n_in - n)
    return -log2(max(m * low + high, (m + (2 * n * m * D(2).ln()).sqrt()) * low))

def most(k, a, u, c, v):
    M = [[k if i == a and j < u or j == c and 1000 <= i + v else (i + j) % k for j in range(1000)] for i in range(1000)]
    return max(max(Counter(r).values()) for r in itertools.chain(M, zip(*M)))

for t in range(int(sys.argv[2])):
    w = [rng.randrange(rng.randrange(9) > 0, 9) for _ in range(rng.randrange(rng.randrange(9) > 0, 6))]
    p = [F(v, sum(w) or 1) for v in w]
    print("min-entropy", q(*p), "=>", real(-log2(max(p))) if p and min(p) else "fail")
    n, binary, h = rng.randrange(1, 9), rng.randrange(2), [ratio(8), ratio(1), ratio(8)]
    print(f"H_I {binary} {n} {q(*h)} =>", real(min(h[0], h[2]) if binary else min(h[0], n * h[1], h[2])))
    r, c = rng.randrange(1, 5), rng.randrange(1, 5)
    s = rng.randbytes(r * c)
    print(f"datasets {r} {c} {x(s)} => {x(s)} {x(b''.join(s[j::c] for j in range(c)))}")
    s = bytes(rng.choices(range(4), k=rng.randrange(12)))
    print(f"highest-count {x(s)} =>", max(Counter(s).values(), default=0))
    n, p = rng.randrange(12), F(rng.randrange(11), 10)
    k = rng.randrange(n + 1)
    print(f"choose {n} {k} => {comb(n, k)}\nbinomial {n} {k} {q(p)} => {real(comb(n, k) * p**k * (1 - p)**(n - k))}")
    print(f"tail {n} {(k := near(k))} {q(p)} => {real(F(tail(n, p, k)))}")
    c = rng.choice([1 - tail(n, p, k), F(rng.randrange(12), 10)])
    print(f"CRITBINOM {n} {q(p, c)} =>", crit(n, p, c) if c <= 1 else "fail")

    if t % 5 == 0:  # The longest run lies in a row or in a column, and its length is near the limit.
        H, k = F(rng.randrange(4, 13), 4), 16
        top = crit(1000, exp2(-H), 1 - dec(F(5, 10**6)) if H.denominator > 1 else 1 - F(5, 10**6)) + t % 2
        m = [k, rng.choice([0, 999]), top, rng.choice([0, 999]), 0]
        m = m if t % 4 < 2 else [k, m[1], 0, m[3], top]
        print("sanity", *m, q(H), "=>", b([t % 2 == 0]))
        assert most(*m) == top
    H, h = F(rng.randrange(1, 4)), [ratio(4), ratio(4)]
    h[rng.randrange(2)] = rng.choice([H / 2, H / 2 - F(1, 99), h[0]])
    if t % 2:
        print("restart 16 0 0 0 0", q(H, *h), "=>", real(min(H, *h)) if min(h) >= H / 2 else "fail")

    for c in range(1, 7):
        p = rng.randrange(len(HASHES)) if c in (1, 4, 5) else rng.choice([128, 192, 256])
        key = rng.randbytes({1: rng.choice([0, 32, 64, 150]), 2: p // 8, 3: p // 8}.get(c, 0))
        s = rng.randbytes(rng.choice([0, 16, 48, rng.randrange(80)]))
        out = vetted(c, p, key, s)
        print(f"vetted {c} {p} {x(key)} {x(s)} => {8 * len(out)} {8 * len(out)}", x(out) if c != 3 or len(s) % 16 == 0 else "fail")
        if c == 3:
            print(f"CBC-MAC {p} {x(key)} {x(s)} =>", x(out) if len(s) % 16 == 0 else "fail")
        B = hashlib.new(HASHES[p]).block_size if p < 128 else 0
        n = near({1: 2**B - 8 * B, 2: 1, 3: 128 * t, 4: 2**B, 5: 2**B - 40, 6: rng.choice([2**35, 2**35 - 8, 4, 8])}[c])
        print(f"takes {c} {p} {x(key)} {n} =>", b([{1: n < 2**B - 8 * B, 2: 1, 3: n % 128 == 0, 4: n < 2**B, 5: n < 2**B - 40,
                                                    6: n % 8 == 0 and n < 2**35}[c]]))
    n = rng.choice([128, 512, 520, 4, 9, 8 * rng.randrange(65)])
    print(f"returning {p} {n} {x(s)} =>", f"{p} {n} {x(Ctr(p, 128, True).df(s, n // 8))}" if n % 8 == 0 and n <= 512 else "fail")
    n, w, h = rng.randrange(1, 5), rng.randrange(5), ratio(4)
    s = rng.choices([0, 1], k=n * w)
    more, n_out, nw = rng.choices([0, 1], k=rng.randrange(4)), rng.randrange(9), rng.randrange(9)
    print(f"input {n} {b(s)} {b(more)} => {b(s)} {b(s + more)}\nh_in {w} {q(h)} => {real(w * h)}")
    print(f"h_vetted {nw} {n_out} {w} {n} {q(h := min(h, F(n)))} =>", real(output_entropy(w * n, n_out, nw, w * h)) if w else "fail")
    for top in 8, 600:
        n_in, n_out, nw = (rng.randrange(top) for _ in range(3))
        h, h1 = min(ratio(top), F(n_in)), rng.choice([ratio(1), F(1), F(999, 1000)])
        e = n_in and output_entropy(n_in, n_out, nw, h)
        print(f"Output_Entropy {n_in} {n_out} {nw} {q(h)} =>", real(e) if n_in else "fail")
        print(f"non-vetted {n_in} {n_out} {nw} {q(h, h1)} =>", real(min(e, dec(F(999, 1000) * n_out), dec(h1 * n_out))) if n_in else "fail")
    m = near(n_out := rng.randrange(4))
    print(f"truncated {m} {n_out} {q(h)} =>", real(F(m, n_out) * h) if m <= n_out and n_out else "fail")

    a, H = rng.choice([0, 20, 30, 40, rng.randrange(50)]), rng.choice([ratio(8), ratio(8), ratio(1), F(t % 2)])
    print(f"RCT-cutoff {q(F(1, 2**a), H)} =>", 1 + ceil(a / H) if a and H else "fail")
    W, H = rng.randrange(1, 60), ratio(2)
    if W * H != a:  # else p^W = α, which approximations cannot decide
        print(f"APT-cutoff {W} {q(F(1, 2**a), H)} =>", 1 + crit(W, exp2(-H), 1 - (dec(F(1, 2**a)) if H.denominator > 1 else F(1, 2**a))))
    C, W, s = rng.randrange(6), rng.randrange(1, 9), bytes(rng.choices([0, 1, 2], [4, 1, 1], k=rng.randrange(1, 30)))
    run = lambda i: len(list(itertools.takewhile(lambda v: v == s[i], s[i::-1])))
    signal = [i for i in range(len(s)) if run(i) >= max(C, 2)]
    print(f"RCT {C} {x(s)} => {x(s[-1:])} {run(len(s) - 1)} {b([len(s) - 1 in signal])}", *signal)
    seen = lambda i: s[i - i % W:i + 1].count(s[i - i % W])
    signal, i = [i for i in range(len(s)) if i % W and seen(i) >= C], len(s) - 1
    print(f"APT {C} {W} {x(s)} => {x(s[i - i % W:][:1])} {seen(i)} {b([i in signal])}", *signal)
    for W in W, W + 3:
        s = rng.choices([0, 1], k=5 * W)
        print(f"APT {C} {W} {b(s)} =>", *(i for i in range(len(s)) if i % W and seen(i) >= C or i % W == W - 1 and W - seen(i) >= C))
    L = near(1024)
    u, v = rng.sample([rng.choice([0, near(L), L - 1]), L + rng.randrange(2)], 2)
    print(f"start-up {L} {u} {v} =>", b([min(u, v) >= L]) if L >= 1024 else "fail")

    n = rng.randrange(1, 7)
    c, s, m = bytes(rng.choices(range(4), k=n)), rng.choices([0, 1], k=n), near(rng.randrange(n + 1))
    r = sorted(rng.sample(range(n), n), key=lambda a: -c[a])
    print(f"reduce {x(bytes(r))} {m} {b(s)} =>", b(s[a] for a in r[:m]) if m <= n else "fail")
    r = rng.choice([r, r[::-1], r[:1] + r[:-1]])
    print(f"ranking {x(c)} {x(bytes(r))} =>", b([len(set(r)) == n and all(c[u] >= c[v] for u, v in zip(r, r[1:]))]))
