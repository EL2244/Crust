"""Checks the numerical conditions in the security proof of eKEX-402.

    python3 check.py SET                      one run, bytes, aborts and failures
    python3 check.py SET RECURSIONS           the same, and the security levels of the paper
    python3 check.py SET RECURSIONS KIND E    the same, and security level E against circuits of one KIND: classical or quantum

RECURSIONS is the binary of recursions.rs, which works in floating point and rounds up. Everything in this file is
checked in integers and fractions, and rounded only in the unfavourable direction. A condition that fails ends the
program with a non-zero status. README.md describes the lines of SET.
"""
import decimal
import hashlib
import subprocess
import sys
from collections import defaultdict, deque
from functools import cache
from itertools import groupby
from math import ceil, factorial, floor, isqrt, log2, perm

sys.dont_write_bytecode = True
import strategy
from exact import BITS, TWO, Fr, binomial, chernoff, comb, exp, fixed, lg, need, power, root, show, two, up

p, MARKED, BATCHES, SESSIONS, T_OFF, LONGEST = 53, 8, 8, 2**32, 2**80, 10500


# ---- Input and output

class File:
    def __init__(self, path):
        with open(path, "rb") as f:
            data = f.read()
        self.digest = hashlib.sha256(data).hexdigest()
        value = lambda w: int(w) if w.isdigit() else Fr(w) if w[0].isdigit() else w
        self.lines = [[*map(value, line.split())] for line in data.decode().splitlines() if line.strip()]

    def all(self, key):
        return [line[1:] for line in self.lines if line[0] == key]

    def one(self, key):
        need(len(self.all(key)) == 1, f"exactly one '{key}' line")
        return self.all(key)[0]


seen = defaultdict(lambda: defaultdict(set))
searches = set()  # u, n, P, the size R of the inverter, the numbers v of the steps and the last L, for each chain


def note(group, **values):
    """Records values, whose ranges are printed."""
    for name, x in values.items():
        seen[group][name].add(x)


# ---- The two ends of a run

def psi(w):
    """A lower bound on psi_0(a) for a^2 = w, in units of 2^-64. The series for sinc is cut after a positive term."""
    w = int(w * 2**40)
    s = Fr(sum((-w) ** i * perm(21, 20 - 2 * i) << 400 - 40 * i for i in range(11)) + 2**300 >> 300, factorial(21) << 100) if 400 * w < 2601 << 40 else 0
    return int((min(Fr(952, 1000), 1 - s * s) - TWO**-31) * 2**64)


@cache
def eligible(n, h, G, lam, l1, l2, eps, L, a, b):
    """The conditions on eligible vectors, with eps_1 = eps/1000 and x_i^2 = a/(100+b(i-1)). Returns n-bar and x_*."""
    l0, G2 = n - G - l1 - l2, G + l2
    mu = Fr(comb(n, G) * lam**G * comb(n - G, l1) * comb(n - G - l1, l2) << l1 + l2, 2 * p**h)
    need(mu <= 128 and l1 >= 400 > G2 and (l1 < l0 and lam % 2 == 0 and lam <= p - 5 if l0 else l2 == 0 and lam <= p - 2), "range of the eligible vectors")
    need(1 <= L <= 256 and min(eps, b) > 0 and a << 26 >= 100 + b * L, "range of the searches")
    alpha = 1 - (l0 * (l0 - 1) + Fr(l1 * (l1 - 1) + l2 * (l2 - 1), 2) + Fr(G * (G - 1), lam)) / (n * (n - 1))
    low, top = -up(-mu * alpha), up(mu)
    K = next(K for K in range(60, 400, 2) if up(mu * alpha) ** (K + 1) < factorial(K + 1) * TWO**-60)
    if l0:
        one, law, B = Fr(l1, n - G2), {0: 1}, {}
        for s in range(1, 13):
            law = {y: law.get(y, 0) * (1 - one) + (law.get(y - 1, 0) + law.get(y + 1, 0)) * one / 2 for y in range(-s, s + 1)}
            B[s] = s > 1 and (n / alpha) ** s * chernoff(n - s * G2, l0 - s * G2, law[0])
        beta = sum((2 * K * p) ** s * B[s] for s in range(2, 12)) + p ** (2 * K) * B[12]
    else:
        beta = p ** (2 * K) * comb(n, G) * Fr(3, 4) ** (n - 3 * G) / alpha**2
    need(n - 2 * h - 4 * K >= 300 and h - 2 * K >= 200 and beta * 3 ** ceil(max(mu, 2 * mu * alpha)) < TWO**-60, "bound on beta_*")
    V, x = [2**64] + [0] * (L + 1), 0
    for i in range(L):
        w = Fr(a, 100 + b * i)
        x += root(w)
        V = [V[0]] + [V[j] + (psi(w * j * (1 - TWO**-100)) * (V[j - 1] - V[j]) >> 64) if j <= i + 1 else 0 for j in range(1, L + 2)]
    T = lambda j: min(top ** (k := min(60, j - int(top))) / perm(j, k), top / (top + (j - top) ** 2)) if j > top else 1
    b12 = Fr(comb(l1, l1 // 2) * comb(l2, l2 // 2), 2 ** (l1 + l2))
    alpha2 = 0 if l1 % 2 or l2 % 2 else b12 * sum(Fr(perm(G, 2 * i), factorial(i) * 2**i * lam ** (G - i)) for i in range(G // 2 + 1) if lam % 2 or 2 * i == G)
    total = Fr(eps, 1000) + mu * mu * b12 * factorial(G) / lam**G + mu * alpha2
    total += comb(n, 2) * (1 / sum(low**i / factorial(i) for i in range(200)) + TWO**-58)
    total += sum(up(T(j) + TWO**-59) * Fr(V[j - 1] ** 2 - V[j] ** 2, 2**128) for j in range(1, L + 2))
    x = up(2 * root(mu) * x)
    need(total + TWO**-50 <= Fr(499, 1000) and L + 1 <= x, "success probability in a boundary case")
    return mu, x


def least_eta(v):
    return next(eta for i in range(1, 501) if v * (1 + (eta := Fr(i, 1000))) <= eta**4)


# ---- The search for the permutation

@cache
def one_pass(n, H, u, D, d, a1):
    """The requirements on pass parameters other than D >= 1, the range of the triple and the bound on beta. Returns C_1 and eps_pass."""
    c, k, A = n - u, d + d // p, 10
    L0 = isqrt(9 * c) + 2
    L1 = 5 * (c + L0) // 3 + 1
    eps = Fr("0.000046") + Fr(L1 + a1 * c, 11013**2)
    need(u >= 10 and 3500 <= c <= LONGEST and H - u >= 200 and D <= 9 and 2 * d <= c <= 12 * d and 1 <= a1 <= 600, f"range of the pass at {n, H, u}")
    need(H >= k + 2 and 105 * comb(c, d) << 130 <= 100 * comb(k, d) * p ** (H - k - 2), f"eta at {n, H, u}")
    need(1 / exp(Fr(2 * L0 * L0, L1)) + 4 * (L1 + a1 * c) / exp(2 * A) <= eps < 1, f"eps_pass at {n, H, u}")
    return (5 * c + Fr("7.5") * L0 + 18) * root(c) + 10800 + 2 * A * (L1 + a1 * c), eps


def iterations(I, L=1):
    """An integer t >= (pi/4) (I/L)^(1/2)."""
    return isqrt(7854**2 * I // (10**8 * L)) + 1


def Ch(l, i, b):
    """An upper bound on the number Ch(l,i,b)."""
    return (power(l * b / i, i) if i else 1) * (power(l * (1 - b) / (l - i), l - i) if i < l else 1)


@cache
def moment(l, i, e):
    """An upper bound on 1.01 p^e N_l(i)."""
    total = term = 1
    for j in range(i):
        term = term * ((l - j) * (p - 1)) // (j + 1)
        total += term
    return up(Fr(101 * total, 100 * (p - 1)) * Fr(p) ** e)


def chain_steps(n, H, P, u, varsigma, eps2, R, beta1, *words):
    """The steps J, .., 1 and the inequalities of (Chain) for them; eps2 is eps_J^2, and Pre, Run are the two sizes."""
    need(R >= 1 and 0 < beta1 <= 1 and words, f"form of the chain at {n, H, u}")
    A, B, Pre, Run, c, J, stages = 2**56, 12 * n * H + 1000, 0, R, n - u, 0, ()

    def references(s, a):
        need(s >= 1 and 1 <= a <= 200, f"swap test at {n, H, u}")
        return s * (2**a - 1)

    def cosets(I, s, a, k=0, r=0, Pre=0, Run=0, eps=0):
        """The search over cosets; without the last five arguments, a leaf."""
        r0, t = references(s, a), iterations(I)
        return k + s, r + r0, Pre, (2 * t + 1) * (Run + (k + s + 1) * A1 + r0 * B), eps + root(Fr(4 * t * t, 2 ** (a * s)))

    def node(s, a, w1, s1, a1, s2, a2):
        need(0 < w1 < v, f"recursion tree at {n, H, u}")
        (k1, r1, P1, R1, e1), (k2, r2, P2, R2, e2) = cosets(factorial(w1), s1, a1), cosets(factorial(v - w1), s2, a2)
        z = k1 + 1
        C = 2 * R1 + (z + 1) * A1
        return cosets(comb(v, w1), s, a, k2 * z + r1 + k1, r2 * z + r1, P1 + r2 * C + z * P2, P1 + (k2 + 1) * C + z * R2, e2 + 2 * root(k2 + r2 + 1) * e1)

    while words:
        length = dict(layer=7, leaf=9, node=14)[words[0]]
        (kind, v, L, e, s, a, m, *tree), words = words[:length], words[length:]
        c, J, L, r0, C, stages = c + v, J + 1, L << e, references(s, a), 2 * Run + 2 * A, stages + (v,)
        need(v >= 1 and 1 <= L <= comb(c, v) and m >= 1 and (kind != "layer" or J == 1), f"range of a step of the chain at {n, H, u}")
        A1, t = 8 * (100 * max(v, 100) ** 3 + 3 * v * v * (H + 50) + 2**23 * v), iterations(comb(c, v), L)
        if kind == "layer":
            t1 = iterations(factorial(v))
            d = 4 * (r0 + s + 1) * eps2 + Fr(8 * L * (2 * t1 + 1) ** 2, 2 ** (a * s))
            Pre, Run = m * L * (r0 * C + A), m * (2 * t + 1) * ((s + 1) * C + 2 * L * (2 * t1 + 2) * (r0 * B + (s + 1) * A1))
        else:
            k, r, P2, R2, e2 = node(*tree) if kind == "node" else cosets(factorial(v), *tree)
            Pre, Run, eps = Pre + r * C + P2, Pre + (k + 1) * C + R2, e2 + 2 * root((k + r + 1) * eps2)  # the direct product
            C, d = 2 * Run + 2 * A, 4 * (r0 + s + 1) * eps**2 + Fr(8 * L, 2 ** (a * s))
            Pre, Run = m * L * (Pre + r0 * C + A), m * (2 * t + 1) * (Pre + (s + 1) * C + 2 * L * r0 * B)
        need(d < 1, f"error of a step of the chain at {n, H, u}")
        eps2 = power(beta1 + d, m)
        note(f"steps of kind {kind}", v=v, m=m, **{"lg L": log2(L)})
    need(c == n and m == 1, f"step 1 of the chain at {n, H, u}")
    size, failure = Fr(Pre + Run + A, 2**P), (varsigma + TWO**-98) / beta1 ** (J - 1) + d
    need(size <= 1, f"size of the circuit at {n, H, u}")
    need(failure <= Fr("0.499"), f"failure probability at {n, H, u}")
    note(f"chains with J = {J}", u=u, **{"beta'": beta1, "lg R": log2(R), "size / 2^P": size, "failure probability": failure})
    searches.add((u, n, P, R, stages, L))


def chain(n, H, P, u, D, d, a1, La, passes, varsigma, beta, R, e, *rest):
    """Condition (Chain) for chain parameters, without the bound on y. Returns beta and y(T)/T."""
    c, (C1, eps) = n - u, one_pass(n, H, u, D, d, a1)
    need(D >= 1 and 0 < varsigma < 1 and passes >= 1 and 0 < La <= 16, f"range of the chain parameters at {n, H, u}")
    K, q = La + 6, (1 - eps) * Fr(63, 64) * two(-La)
    largest = varsigma * La * Fr(d, c * c) / (1 + K * Fr(c - d, c) ** a1)
    need(0 < beta <= largest and beta * p**D <= 2**50 and 400 * K * d * beta**2 * p ** (3 * D) <= 2**130, f"bounds on beta at {n, H, u}")
    chain_steps(n, H, P, u, varsigma, power(1 - q, passes), R << e, *rest)
    note("chain parameters", D=D, a_1=a1, Lambda=La, n_pass=passes)
    return beta, 2 * passes * C1 / (Fr("0.99") * (R << e))


def tolerant(n, H, P, u, D, S, S0, r, A, E0, E1, x, beta, R, e, *rest):
    """The same for tolerant parameters, with the least varsigma and eps. Rounding eps_chk up makes every inequality stronger."""
    c, checks = n - u, up(4 * r / exp(2 * A))
    pi, x1 = 1 - Fr("0.4") ** r - checks, x + checks
    need(c >= 1500 and H - u >= 200 and 0 <= D <= 9 and 0 <= E0 < S0 <= S <= c and 0 <= E1 < S and min(r, A) >= 1, f"range of the tolerant parameters at {n, H, u}")
    need(0 < beta < 1 and beta * p**D <= 2**50 and pi > 0 and x > 0 and x1 < 1, f"range of beta, pi_* and x at {n, H, u}")
    need(moment(n, 2 * E1, 1 - H) <= TWO**-30, f"dual distance at {n, H, u}")
    need(S0 - 1 <= pi * S and E0 + 1 >= x * S0 and E1 + 1 >= x1 * S, f"range of a binomial tail at {n, H, u}")
    eps2 = max(2**22 * moment(u + S0, E0 + 2, H + 1 - u - S0), Fr(8, 7) * (Ch(S, S0 - 1, pi) + Ch(S0, E0 + 1, x) + Ch(S, E1 + 1, x1)))
    varsigma = Fr("0.981") * c * beta / x + TWO**-18
    need(eps2 < 1 and varsigma < 1, f"eps and varsigma at {n, H, u}")
    chain_steps(n, H, P, u, varsigma, eps2, R << e, *rest)
    note("tolerant parameters", S=S, S_0=S0, r=r, A=A, E_0=E0, E_1=E1)
    return beta, 2 * r * S * (Fr("4.5") * root(c) + 2 * A) / (Fr("0.99") * (R << e))


# ---- The bound for one run

def moves(rounds):
    """For each round t >= 1: d_t, u_t, e_t, c_t, g_t, (N, h) of the rounds t and t-1, and A_(t-1)."""
    for (n, A, B), (n2, A2, B2) in zip(rounds, rounds[1:]):
        d, u, e, c = max(0, n - n2), max(0, n2 - n), B - B2, A2 - A
        g, odd = divmod(e + d - u - c, 2)
        need(n % 2 == n2 % 2 == (A2 + B2) % 2 == 1 and A2 * B2 == odd == A * g == 0 and min(e, c, g) >= 0, f"step to round {n2, A2, B2}")
        yield d, u, e, c, g, n + MARKED, (n + MARKED - A - B) // 2, n2 + MARKED, (n2 + MARKED - A2 - B2) // 2, A2


class Run:
    """Checks the reduction parameters and adds up tau and sigma. A weight is the multiplicity of a step times a sum of coefficients."""

    STEP_LINES = {"step", "distinguishers", "walk", "core", "main", "quantile", "truncation"}
    LINES = {"prime", "source", "size", "cell", "lock", "word", "samples", "batch", "pack", "hash", "marks", "delta"} | STEP_LINES

    def __init__(self, file):
        need({x[0] for x in file.lines} <= self.LINES and file.one("prime") == [p] and file.one("marks") == [MARKED], "form of the set")
        self.triples, self.used = {(n, h): P for n, h, P in file.all("source")}, set()
        mantissa, exponent = file.one("size")
        self.Tstar, self.rounds = mantissa << exponent, file.all("cell")
        self.l1, self.l2, self.nu, zero = file.one("lock")
        need(2**128 <= self.Tstar <= 2**300 and 2 <= len(self.rounds) <= 200 and self.l1 % 2 == zero == 0 and 1 <= self.nu <= 2**19, "range of the set")
        need(all(A + B >= 10 for _, A, B in self.rounds) and sum((n + MARKED) ** 2 // 2 for n, _, _ in self.rounds) < 2**32, "range of the rounds")
        need(self.l1 + self.l2 <= 2042 and self.rounds[-1][0] < 2**13, "size of a noise vector")
        self.delta = Fr(*file.one("delta"), 10**6)
        self.tau, self.sigma, self.terms, self.boundaries = TWO**-22, TWO**-60, [], []
        steps = self.masking_steps()
        self.ends(file, self.l1, self.l2)
        self.masks(steps, file)
        need(len(self.used) == len(file.all("source")), "a triple is unused or repeated")
        self.tau, self.sigma = (up(x / (1 - self.delta / 2)) for x in (self.tau, self.sigma))

    def masking_steps(self):
        """For each masking step: N, h, m, K' (0 unless the step is Bob's), the multiplicity, and q_t (0 if case (a) is not allowed)."""
        (n, A, B), (_, A0, B0), steps = self.rounds[0], self.rounds[-1], []
        need(A == B0 == 0 and B % 2 == 1 and min(B, A0) >= 400 and n + MARKED >= 1460 and n + MARKED - B >= 420, "first or last round")
        for d, u, e, c, g, N, h, N2, h2, A2 in moves(self.rounds):
            steps += [(N + e, h + e, MARKED + d + e, 8, 1, 0 if A2 else (e - u) // 2), (N2, h2, MARKED, 0, Fr(1, 2), 0)]
        self.most_marked = max(step[2] for step in steps)
        return steps + [(N2, h2, MARKED, 4, 1, 0), (N2, h2, MARKED, 0, 1, 0)]

    @cache
    def listed(self, n, h, fixed_places, longest=LONGEST, largest=2000):
        """Checks that a triple is listed at (n,h) and lies in the range. Returns P."""
        need((n, h) in self.triples, f"no triple at {n, h}")
        P, u, w = self.triples[n, h], max(fixed_places, 50), n // 4 + 20
        need(1500 <= n <= longest and 2 * h <= n <= 6 * h and u <= 300 and 200 <= P <= largest, f"range of triple {n, h}")
        need(comb(n, u) << 101 <= p ** (h - u - 1) and comb(n, w) << 101 <= p ** (n - h - w - 1), f"first moments at {n, h}")
        self.used.add((n, h))
        return P

    def boundary(self, kappa, marked, n, k, count, g, G, t, d, lam, l1, l2, *searches):
        """One set of boundary parameters with K_* = marked; count is the number of vectors e. Returns v and Y."""
        N, h = n + marked, k + g - t + d
        mu, x = eligible(N + g, h, G, lam, l1, l2, *searches)
        Delta = Fr(p ** (k + g + d + kappa), lam ** min(g, G) * count << max(0, g - G))
        need(N - 2 * k - 2 * d >= 404 and t >= 4 and t + d <= 11 and 0 <= g <= 99 and G <= g + marked and (kappa == 0 or G >= g) and d >= 0
             and l2 <= 200 and Delta >= 2**36 and comb(N + g, G) * p ** (t + kappa) >= 2**93, "range of the boundary parameters")
        P = self.listed(N + g, h, g + marked, 9068, 900)
        self.boundaries.append((N + g, h, P, show(mu, 1)))
        return Fr(1200 if d else 1080, searches[0]) * mu / p ** (t + d - 1), Fr("15.2") * x * root(Delta) * self.Tstar / 2**P

    def ends(self, file, l1, l2):
        (n, _, B), (g, t, G, lam, *searches) = self.rounds[0], file.one("word")
        v, Y = self.boundary(0, 8, n, (n + MARKED - B) // 2, 2**n, g, G, t, 0, lam, n + MARKED + g - G, 0, *searches)
        eta = least_eta(v)
        self.tau += up(Fr("2.08") * v / (1 - eta) ** 2)
        self.sigma += up((1 + 2 * eta) * Y)

        def sample(r, g, t, d, lam, *searches):
            n, A, _ = self.rounds[-1]
            return self.boundary(2, 12, n, (n + MARKED - A) // 2 + 4, comb(n, l1) * comb(n - l1, l2) << l1 + l2, g, g + r, t, d, lam, l1, l2, *searches)

        (v, Y), (v2, Y2) = (sample(*file.one("samples")[i:i + 9]) for i in (0, 9))
        eta = least_eta(v)
        self.tau += up(self.nu * Fr("3.7") * v2)
        self.sigma += up(self.nu * ((1 + 2 * eta) * Y + 4 * Y2 * root(v) / (1 - eta)))

    def ahead(self, word):
        return self.lines and self.lines[0][0] == word

    def take(self, word):
        need(self.ahead(word), f"a line '{word}' is missing {self.where}")
        return self.lines.popleft()[1:]

    def masks(self, steps, file):
        """Goes through all distinguishers of all masking steps and adds their terms of tau and sigma."""
        self.lines, self.distinguishers, self.cases = deque(x for x in file.lines if x[0] in self.STEP_LINES), 0, []
        for N, h, m, K1, times, q_t in steps:
            self.where, cases, bob = f"at step {N, h, m}", set(), K1 > 0
            need(self.take("step") == [N, h, m, "S" if bob else "independent"], "masking steps")
            need(1460 <= N <= LONGEST and h >= 210 and m <= 410 and (bob or N > 2 * h), f"ranges {self.where}")
            todo = [(m - 1 - i, 1) for i in range(K1 or m)] + [(m - K1, Fr(1, 2))] * K1  # j_0 and the coefficient
            self.distinguishers += len(todo) + (not bob)
            while todo:
                count, *core = self.take("core" if bob and self.ahead("core") else "distinguishers")
                need(0 < count <= len(todo) and (bob or not core), f"distinguishers {self.where}")
                j0, weight, todo = todo[0][0], times * sum(coef for _, coef in todo[:count]), todo[count:]
                self.tau += up(weight * (self.core(weight, N, h, j0, q_t, *core) if core else 2 * self.sequence(weight, N, h, j0, Fr(1), 2)))
                cases.add(f"case ({core[0]})" if core else "truncation parameters")
            if bob:
                self.cases.append(" and ".join(sorted(cases)))
            else:
                (t0,), t1 = self.take("walk"), N - h + 5
                need(1 <= t0 <= 20, f"t_0 {self.where}")
                q = self.sequence(times * t1, N + 2, h + 1, 1, Fr(1), 2, Fr("4.3") / t1)
                self.tau += up(times * ((2 * t0 + 2) * q + Fr("1.24") * root(q / p**t0) + TWO**-37))
        need(not self.lines, "lines after the last step")
        need(sum(weight for weight, _, _ in self.terms) < 2**90, "condition (Coefficients)")
        self.sigma_hat = self.sigma + sum(weight * y for weight, y, _ in self.terms)
        self.sigma += sum(up(weight * y * (1 + min(ybar * Fr(3, 4), Fr("3.8") * y / self.sigma_hat))) for weight, y, ybar in self.terms)
        self.y = max(y for _, y, _ in self.terms)

    @cache
    def parameters(self, n, H, u, D, kind, *numbers):
        """Chain or tolerant parameters. Returns beta and y at T*."""
        need(kind in ("chain", "tolerant"), f"kind of the parameters at {n, H, u}")
        beta, y = (chain if kind == "chain" else tolerant)(n, H, self.listed(n, H, u), u, D, *numbers)
        y = up(y * self.Tstar)
        need(y <= TWO**-7, f"bound on y at {n, H, u}")
        note("all parameters", u=u, c=n - u)
        return beta, y

    def truncation(self, N, h, j0, q, theta, g, s, j, D, *numbers):
        """One truncation with its number q, for j_0 marked coordinates on S(N,h). Returns y."""
        N2, h2 = N + 2 * g + s, h + g + s
        need(0 < theta < 1 and 0 <= g <= h - 200 and 0 <= s <= N - 2 * h and 1000 <= N2 <= LONGEST and j >= max(2, j0 + 2 * g + s) and D >= 1,
             f"range of a truncation {self.where}")
        beta, y = self.parameters(N2 + 2 * D, h2 + D, j + 2 * D, D, *numbers)
        v = Fr({2: 23, 3: 13}.get(j, 11), 10) / (p**D * beta)
        need(q >= v / (v + (1 - theta) ** 2), f"quantile of a truncation {self.where}")
        note("truncations", D=D, g=g, s=s)
        return y

    def sequence(self, weight, N, h, j0, above, factor, cap=2):
        """The truncations 1, .., k with q_0 = above and y-bar_i = min(factor (q_(i-1) theta_i)^(1/2), cap). Returns q_k."""
        k = 0
        while not k or self.ahead("truncation"):
            q, theta, *rest = self.take("truncation")
            need(q < above and 2 * q <= 1, f"order of the truncations {self.where}")
            y = self.truncation(N, h, j0, q, theta, *rest)
            self.terms.append((up(weight * root(above / theta)), y, min(factor * root(above * theta), cap)))
            above, k = q, k + 1
        note("core parameters" if factor == 1 else "truncation parameters", k=k)
        return above

    def core(self, weight, N, h, j0, q_t, case, j, q, s, n, theta, omega, d0, k0, kappa):
        """Core parameters. Returns the coefficient of rho in the bound through the shortened code."""
        B, c0 = N - 2 * h, N - j - 2
        need(j >= max(j0, 10) and 0 <= s <= B and h - j >= 200, f"range of j and s {self.where}")
        need(dict(a=s == 0 and 1 <= q <= q_t and j >= 2 * q + 2 and 0 < n <= 1, c=s == B and n == 0).get(case), f"case ({case}) {self.where}")
        la = dict(a=Fr({2: 25, 3: 14}.get(j - 2 * q, 12), 10 * p**q), c=Fr(0))[case]
        need(theta > 0 and omega >= TWO**-100 and 1 - omega - theta >= TWO**-10, f"range of theta and omega {self.where}")
        main = self.take("main")
        beta, y = self.parameters(N + s, h + s, j + s, 0, *main)
        need(main[0] == "tolerant" and omega + la / ((n or 1) * (1 - theta) ** 2) <= Fr("0.98") * beta, f"main parameters {self.where}")
        need(1 <= d0 <= k0 < c0 and comb(c0, d0) * p ** (k0 + 2) << 130 <= comb(k0, d0) * p ** (N - h), f"eta_0 {self.where}")
        need(TWO**-14 <= kappa <= Fr("0.99991") * d0 / c0, f"kappa {self.where}")
        second, n1, (theta1, *rest) = (N - j + 1, h - j + 1, 2), 2 * kappa * omega / (1 + 8 * omega), self.take("quantile")
        y1 = self.truncation(*second, n1, theta1, *rest)
        self.terms += [(up(weight * root(1 / theta)), y, 2 * root(theta)), (up(2 * weight * root(1 / (theta1 * n1))), y1, root(theta1 * n1))]
        note(f"core parameters, case ({case})", j=j, q=q, s=s, kappa=kappa)
        return 2 * n + 8 * self.sequence(8 * weight / (7 * kappa), *second, Fr(1, 4), 1) / (7 * kappa) + TWO**-126

    def report(self):
        """Prints the results. Ranges are rounded outwards."""
        cut = lambda x, way: x if isinstance(x, int) else decimal.Context(prec=4, rounding=way).divide(*x.as_integer_ratio())
        M, P = len(self.rounds), self.triples.values()
        print(f"{M} rounds, {2 * M + 2} long and {8 * M + 46} short messages, at most {self.most_marked} marked coordinates, {self.distinguishers} distinguishers")
        print(f"lg T* = {log2(self.Tstar):g}, length of the first code {self.rounds[0][0] + MARKED}")
        print(f"{len(self.triples)} triples: lengths {min(self.triples)[0]} to {max(self.triples)[0]}, P {min(P)} to {max(P)},",
              f"least rate {min(1000 * h // n for n, h in self.triples) / 1000}")
        for group, values in sorted(seen.items()):
            print(f"{group}:", ", ".join(f"{name} {cut(min(x), 'ROUND_FLOOR')} to {cut(max(x), 'ROUND_CEILING')}" for name, x in values.items()))
        for u, n, P, R, stages, L in sorted(x for x in searches if x[0] == max(searches)[0]):
            found = P - log2(R)
            print(f"chain with n {n}, u {u} = {' + '.join(map(str, stages))}, lg R {log2(R):.1f}, last lg L {log2(L):.1f}:",
                  f"P {P} = {log2(self.Tstar):g} + {log2(R / self.Tstar):.1f} + {found:.1f}, the last term {found / u:.2f} for each coordinate")
        print(f"guessing instead: lg (n!/(n-u)!)^(1/2) = {log2(perm(n, u)) / 2:.1f}, or {log2(perm(n, u)) / (2 * u):.2f} for each coordinate")
        print("steps of Bob, from the first round on:", ", ".join(f"{len([*x])} with {case}" for case, x in groupby(self.cases)))
        print("(n_*, h, P, n-bar) at the ends:", self.boundaries)
        print(f"{len(self.terms)} truncations, lg of the sum of w <= {show(log2(sum(x[0] for x in self.terms)), 1)}, sigma-hat <= {show(self.sigma_hat, 6)},",
              f"lg U_max >= {floor(100 * log2(self.Tstar / (64 * self.y) - T_OFF)) / 100}")
        print(f"tau <= {show(self.tau, 6)}, sigma <= {show(self.sigma, 6)}, y_* <= {show(self.y, 6)}")


# ---- Sessions

@cache
def tail(a, top):
    """The largest Pr[Bin(m,1/2) >= (m+a)/2] over m <= top. For a > 0 it does not decrease when m grows by two."""
    return max(Fr(sum(comb(m, i) for i in range(-(-(m + a) // 2), m + 1)), 2**m) for m in (top - 1, top)) if a > 0 else Fr(1)


def decoding_error(l1, l2, nu, digits=24):
    """An upper bound on delta_0. The two distributions are rounded down term by term, and the lost mass is counted in full."""
    exact, one = decimal.Context(prec=decimal.MAX_PREC, Emax=decimal.MAX_EMAX, traps=[decimal.Inexact]), 10**digits

    def convolve(x, y):
        a, b = (decimal.Decimal("".join(f"{t:0{2 * digits}}" for t in z)) for _, z in (x, y))
        text = str(exact.multiply(a, b)).zfill(2 * digits * (len(x[1]) + len(y[1]) - 1))
        z = [int(text[i:i + digits]) for i in range(0, len(text), 2 * digits)]
        support = [i for i, t in enumerate(z) if t]
        return x[0] + y[0] + support[0], z[support[0]:support[-1] + 1]

    def law(weights):
        total = single = 0, [w * (one - 1) // sum(weights) for w in weights]
        for bit in bin(nu)[3:]:
            total = convolve(total, total)
            if bit == "1":
                total = convolve(total, single)
        return total

    true = [0] * (p // 2 + 1)
    for i in range(l1 + 1):
        for j in range(l2 + 1):
            half = i - l1 // 2 + 2 * j - l2
            true[min(half % p, -half % p)] += comb(l1, i) * comb(l2, j)
    (y0, Y), (u0, U) = law(true), law([1] + [2] * (p // 2))
    below, bound, j = one - sum(U), (one - sum(Y)) * one, 0
    for i, x in enumerate(Y):
        while j < len(U) and u0 + j <= y0 + i:
            below, j = below + U[j], j + 1
        bound += x * min(one, (p**4 - 1) * below)
    return Fr(bound, one * one)


class Session:
    STEPS = 360  # the recursions use at most this many runs

    def __init__(self, file, run, recursions):
        (W, K0, K1), (deviation, c_bar, D_f), delta = file.one("batch"), file.one("pack"), run.delta
        depth, _, s_star, kappa1, kappa2 = strategy.numbers(p)
        s, c_f, D = Fr(floor(s_star * 10**6), 10**6), D_f - 1, W // 2 + deviation + c_bar
        kappa1, kappa2 = (Fr(ceil(x * 10**6), 10**6) for x in (kappa1 + s_star - s, kappa2))
        need(W % 2 == 0 and W < p * p and deviation > 0 and 0 < c_bar < D_f <= W and D <= W and 5 <= K0 <= K1 <= W <= 512, "range of the batch")
        need(depth == MARKED and 10 * s >= 7 and p**4 * run.nu <= 2**40 and delta < Fr(1, 25), "range of the final phase")
        need(file.one("hash") == [1, 256, 256, 512], "lengths of the salt, the tag and the seeds")
        need(sum(comb(K1, i) for i in range(5)) < 2**34, "number of evaluations of the tag")
        delta0 = decoding_error(run.l1, run.l2, run.nu)
        print(f"s = {float(s)}, kappa_1 = {float(kappa1):.6f}, kappa_2 = {float(kappa2):.6f}, delta = {float(delta)}, delta_0 <= {show(delta0, 6)}")
        need(2 * delta0 <= delta, "delta")

        self.run, self.recursions, self.W, self.K0, self.c_bar, self.c_f, self.D, self.D_f = run, recursions, W, K0, c_bar, c_f, D, D_f
        good = s * (1 - delta)  # the number s'
        self.law, self.kept_otherwise, self.chi = binomial(W, good), up((kappa1 + delta) / (1 - good)), up((1 - delta / 2) / (1 - delta))
        self.d_bar, self.s_minus, self.s_plus = 2 * D - W, floor(W * good) - 2 * isqrt(W), floor(W * good) + 2 * isqrt(W)
        need(c_bar < c_f < self.d_bar and self.s_minus > 2 * c_f, "range of c-bar_f")
        self.pi = Fr(sum(comb(W, i) for i in range(W // 2 - deviation, W // 2 + deviation + 1)), 2**W)
        too_few, too_many = binomial(W, -up(-s * (1 - delta / 2)))[:K0], binomial(W, up(s + kappa1 + delta / 2))[K1 + 1:]
        self.fail = up(sum(too_few + too_many + binomial(W, up(kappa1 + kappa2 * delta / 2))[5:]))
        need(self.fail**BATCHES + TWO**-70 < TWO**-64 and self.pi * (1 - self.fail) > Fr(1, 4), "probability of an abort")
        print(f"W {W}, K0 {K0}, K1 {K1}, Delta_w {deviation}, c-bar {c_bar}, D {D}, D_f {D_f}; c-bar_f {c_f}, d-bar {self.d_bar}, s_- {self.s_minus}, s_+ {self.s_plus}")
        print(f"1/pi_w <= {show(1 / self.pi, 4)}, lg f_p <= {lg(self.fail)}, lg(f_p^8+2^-70) <= {lg(self.fail**BATCHES + TWO**-70)}")
        collision = BATCHES * sum(comb(K1, i) for i in range(5)) * TWO**-256
        print(f"a wrong string with the right tag, in a session: 2^{lg(collision, 2)} (claim: 2^-219)")
        need(collision < TWO**-219, "probability of different keys")

    def long_bytes(self, D, D_f):
        """Alice's commitments, Bob's answers, steps (a) and (b) of the final phase, and the samples of one batch."""
        W, nu, bits = self.W, self.run.nu, (p**8 - 1).bit_length()
        size = lambda l: -(-bits * -(-l // 8) // 8)
        body = lambda N, h: size((h - 24) * (N - 2 * h + 24) + comb(h - 24, 2))  # one more element does not change the size of a list of odd length
        header = lambda N, h: 7 + 24 * size(N - 2 * h + 24)  # with the status byte
        alice = bob = 0
        for i, (n, A, B) in enumerate(self.run.rounds):
            N, h = n + MARKED, (n + MARKED - A - B) // 2
            alice += (D if i else D_f) * body(N, h) + W * (header(N, h) + size(N - h if A else h))
        for d, u, e, c, g, N1, h1, N2, h2, A2 in moves(self.run.rounds):
            sent, odd = divmod(e + min(u + c, e), 2)
            need(not odd, "pairs of frame vectors")
            bob += W * (sent * size(N1 - 2 * h1 + 24) + header(N2 + c, h2 + c) + body(N2 + c, h2 + c) + (g + 1) * size(N2 - h2 if A2 else h2 + c))
        final = W * (header(N, h) + body(N, h) + header(N + 4, h + 4) + body(N + 4, h + 4) + 3 * size(N - h))
        return alice, bob, final, W * sum(1 + (h + 10) * size(min(64, nu - i)) for i in range(0, nu, 64))

    def implementation(self):
        """Bytes, condition (Variant-failures) and the probability of a message 'stop'."""
        W, rounds, nu, M = self.W, self.run.rounds, self.run.nu, len(self.run.rounds)
        bits, (n0, A0, _), parts = (p**8 - 1).bit_length(), rounds[-1], self.long_bytes(self.D, self.D_f)
        short = (8 * M + 45) * (W + 2) + 1000
        total = sum(parts) + short
        self.mean_bytes = total / (1 - self.fail)
        print("a batch: {} bytes in long messages (Alice {}, Bob {}, steps (a) and (b) {}, samples {})".format(sum(parts), *parts), f"and at most {short} more")
        print(f"mean of a session: at most {show(self.mean_bytes / 10**9)} GB")
        h0 = (n0 + MARKED - A0) // 2
        eliminations = [(n0, 8, h0), (n0, 12, h0 + 4)]  # (n, m, h)
        for d, u, e, c, g, N1, h1, N2, h2, _ in moves(rounds):
            eliminations += [(N1 - MARKED - d, MARKED + d + e, h1 + e), (N2 - MARKED, MARKED + c, h2 + c)]
        need(all(n >= 1500 and 48 + 2 * m <= h and 100 * h <= 53 * n for n, m, h in eliminations), "range of an elimination")
        print(f"{len(eliminations)} eliminations, largest ratio h/n: {show(max(Fr(h, n) for n, _, h in eliminations), 4)}")
        need(Fr(101 * p, 100) + Fr(10**4, 7187) ** ((p - 1) // 4) < Fr(5 * (p - 1), 2), "bound for the cycles")
        runs, beta, noise = BATCHES * W, Fr(101, 100 * (p - 1) * p**23), nu * n0 * Fr(2 * n0, 2**16) ** 65
        stops = [
            ("exceptions and pivots of headers", runs * 6 * (M + 1) * beta, -98),
            ("elimination steps with j >= 24", runs * sum(h for _, _, h in eliminations) * Fr(5, 2 * p**31), -98),
            ("elimination steps with j < 24", runs * len(eliminations) * Fr(5 << 46, p**32), -98),
            ("sampler for almost balanced strings", BATCHES * (1 - self.pi) ** 128, -98),
            ("other samplers", 2**50 * Fr(max(256 % p, 256 % (p - 1)), 256) ** 64 + runs * noise
             + runs * len(eliminations) * (Fr(comb(max(rounds)[0], 2), 2**48) ** 8 + TWO**-190), -98),
            ("comparisons with 128 coins", runs * TWO ** (10 - 128), -98),
        ]
        for name, x, bound in stops + [
            ("stop in a session", sum(x for _, x, _ in stops), -96),
            ("sampler for noise vectors, one run", noise, -118),
            ("exception in one run", (2 * M + 3) * beta, -101),
            ("field elements in a batch", Fr(64 * total, bits), 41),
            ("bits of eight batches", Fr(64 * total), 45.9),
            ("bits of the views of a batch", Fr(6 * 64 * (sum(self.long_bytes(W, W)) + short), bits), 44),  # with all bodies
            ("bits of the view of a run", Fr(6 * ((2 * M + 1) * LONGEST + nu) * LONGEST), 40),
            ("size of the conditioning of the runs", Fr(256 * W * (2**40 + 2**53 + 2**34 * nu)), 71),
            ("size of the runs of a batch", Fr(W * (90 * (M + 1) + 4500) << 50), 74),
        ]:
            print(f"{name}: 2^{lg(x, 2)} (claim: 2^{bound})")
            need(x**10 < TWO ** round(10 * bound), name)

    def call(self, args, *x):
        out = subprocess.run([self.recursions, *args], input=" ".join(repr(float(y)) for y in x), capture_output=True, text=True, check=True).stdout
        return [[fixed(Fr(float(y))) + 1 for y in line.split()] for line in out.splitlines()]

    def probability(self, kind, k, start, cap, shifts, steps):
        """G(J,0,0) for J = 0..steps and each shift l; the initial values are at most 2^(start-l-j)."""
        rows = self.call([kind], 0, self.run.tau * self.chi, up(self.chi * k), start, cap, self.c_bar, steps, max(shifts) + 1)
        return [[v[j] for j in shifts] for v in zip(*rows)]

    def classical(self, k, lgq, cap):
        """The mean of B_d(S); cap is Lambda_0, top is i_*, and k(u) is the number k for circuits of u times the size of Eve."""
        W, d_bar, lo, hi, top = self.W, self.d_bar, self.s_minus, self.s_plus, lgq + 32 + 14
        k_i, cuts, B, mean = lambda i: k(1 + (552 + Fr(3 * i, 2)) / 1024), range(4, d_bar + 1, 4), [], 0
        rest = [x[0] for x in self.probability("c", k_i(top), lgq, cap, [0], top)]
        ks = [up(self.chi * k_i(i)) for i in range(1, self.STEPS + 1)]
        for d in cuts:
            omega = [Fr(lo - c, lo - c + min(0, d_bar - d - c)) for c in range(self.c_f)]
            factors = [x for c, a in enumerate(omega) for x in (2 * a, up(a * root(2 * (tail(d_bar - d - c, hi) + tail(d_bar - c, hi)))))]
            B.append([x[0] for x in self.call([], self.run.tau * self.chi, lgq, cap, self.c_f, len(ks), *factors, *ks)])
        for m, x in enumerate(self.law):
            pick = lambda gap: B[max(0, gap - 1) // 4][min(m, self.STEPS)] if gap <= cuts[-1] and lo <= m <= hi else rest[min(m, top)]
            mean += up(x * Fr(sum(comb(W - m, j) * pick(abs(2 * j - W + m)) for j in range(W - m + 1)), 2 ** (W - m)))
        return mean / 2**BITS

    def quantum(self, k, lgq, cap):
        """The mean of Upsilon(S) Q(S)."""
        I = min(self.STEPS // 2, lgq + 32 + 10)
        shifts = [max(0, lgq - i, i - lgq - 2) for i in range(I + 1)]
        G = self.probability("q", k(2 + Fr(8000, 1024)), 2 * lgq + 4, cap, shifts, min(self.W, self.STEPS))
        Q = [Fr((380 * v[30] + 354 * sum(v)) // 1000 + 1 + fixed(TWO ** (lgq + 1 - I)), 2**BITS) for v in G]

        def upsilon(J):
            n, x, j = self.W - J, self.kept_otherwise, self.K0 - J
            return 1 if j <= 0 else min(1, up(comb(n, j) * x**j)) if j > 40 else sum(binomial(n, x)[j:])

        return sum(up(x * upsilon(J) * Q[min(J, self.STEPS)]) for J, x in enumerate(self.law))

    def ratio(self, kind, E, T_key, size):
        """A bound on advantage / (T/2^E), if size(u) bounds U + T_off for circuits of u times the size of Eve."""
        need(kind in ("classical", "quantum") and 118 <= E <= 300 and E + 36 <= self.STEPS, "range of a claim")

        def k(u):
            need(self.run.y * max(size(u) / self.run.Tstar, 2) <= TWO**-6, "condition on y")
            return up(self.run.sigma * size(u) / self.run.Tstar)

        mean = getattr(self, kind)(k, E - 10, Fr(2**E, T_key))
        return SESSIONS * mean / (self.pi * (1 - self.fail)) + 2**E * (SESSIONS**2 * TWO**-246 + SESSIONS * TWO**-216 + TWO**-246)

    def circuits(self, kind, E):
        """Security level E against circuits, for 2^32 sessions and every query cost from 2^10 on."""
        T_key = 2**11 * SESSIONS
        r = self.ratio(kind, E, T_key, lambda u: max(u * 2**E + T_OFF, (u * T_key + T_OFF) * root(Fr(2**E, T_key))))
        print(f"{kind} circuits, level {E}: left-hand side <= {show(r)}")
        need(r < 1, f"security level {E}")

    def machines(self, kind, E, S):
        """Security level E against machines with memory, and level E - 3 if a step of a program takes eight of the machine."""
        low, high = two(Fr(S)), up(1 / two(-Fr(S)))  # bounds on 2^S
        r = self.ratio(kind, E, SESSIONS, lambda u: high)
        print(f"{kind} machines, level {E}, programs {E - 3}: left-hand side <= {show(r)} for S = {S}")
        need(r < Fr("0.96"), f"security level {E} against machines")
        L, factor = Fr("1.01") * SESSIONS * 8 * self.mean_bytes, 1 if kind == "classical" else 2
        sizes = {"no memory bound": lambda T: factor * (544 * T * T + Fr("1.1") * L * T + 2**44 * T)}
        if kind == "quantum":
            sizes["2^136 qubits"] = lambda T: factor * Fr("2.21") * 2**136 * T
        for name, U in sizes.items():
            print(f"    {name}: lg(U+T_off) <= {lg(U(2**E) + T_OFF, 2)} at T = 2^{E}, and {lg(U(SESSIONS) + T_OFF, 2)} at T = 2^32")
            fits = lambda l, slower: all((U(slower * T) + T_OFF) ** 2 <= low**2 * T / 2**l for T in (SESSIONS, 2**l))
            need(L < two(Fr("73.6")) and fits(E, 1) and fits(E - 3, 8), f"size of the simulation, {name}")


def main(path, recursions=None, kind=None, E=None):
    file = File(path)
    print("set", file.digest)
    run = Run(file)
    run.report()
    session = Session(file, run, recursions)
    session.implementation()
    if kind:
        session.circuits(kind, int(E))
    elif recursions:
        session.circuits("classical", 143)
        session.circuits("quantum", 128)
        session.machines("classical", 132, "273.19")
        session.machines("quantum", 128, "266.29")
    print("PASS")


if __name__ == "__main__":
    need(len(sys.argv) in (2, 3, 5), "usage")
    main(*sys.argv[1:])
