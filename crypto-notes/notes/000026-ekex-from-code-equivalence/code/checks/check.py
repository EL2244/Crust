"""Checks the numerical conditions in the security proof of eKEX.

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
from fractions import Fraction as Fr
from functools import cache
from itertools import groupby
from math import ceil, comb, factorial, floor, isqrt, log2, perm

p, BATCHES, SESSIONS, T_OFF, LONGEST = 37, 8, 2**32, 2**80, 10500
TWO, BITS = Fr(2), 160
comb = cache(comb)


def need(ok, what):
    if not ok:
        sys.exit(f"FAIL: {what}")


# ---- Arithmetic with directed rounding

def up(x):
    """x rounded up to about 80 significant bits."""
    x = Fr(x)
    scale = TWO ** (80 + x.denominator.bit_length() - x.numerator.bit_length())
    return ceil(x * scale) / scale


def fixed(x):
    """x in units of 2^-BITS, rounded up."""
    return ceil(x * 2**BITS)


def root(x):
    """An upper bound on the square root."""
    return Fr(isqrt(ceil(x * 2**160)) + 1, 2**80)


@cache
def exp(x):
    """A lower bound on e^x for x >= 0."""
    total, term, i, (a, b) = 0, 2**BITS, 0, x.as_integer_ratio()
    while term:
        total, term, i = total + term, term * a // (b * (i + 1)), i + 1
    return Fr(total, 2**BITS)


def two(x):
    """A lower bound on 2^x."""
    return TWO ** floor(x) * exp(x % 1 * Fr("0.693147"))


def psi(w):
    """A lower bound on psi_0(a) for a^2 = w, in units of 2^-64. The series for sinc is cut after a positive term."""
    w = int(w * 2**40)
    s = Fr(sum((-w) ** i * perm(21, 20 - 2 * i) << 400 - 40 * i for i in range(11)) + 2**300 >> 300, factorial(21) << 100) if 400 * w < 2601 << 40 else 0
    return int((min(Fr(952, 1000), 1 - s * s) - TWO**-31) * 2**64)


def binomial(n, chance):
    """Upper bounds on the terms of a binomial distribution."""
    law = [up((1 - chance) ** n)]
    for j in range(n):
        law.append(up(law[-1] * chance / (1 - chance) * (n - j) / (j + 1)))
    return law


def chernoff(m, c, x):
    """An upper bound on Pr[Bin(m,x) >= c]."""
    x = ceil(x * 2**24)
    need(0 < c < m and m * x < c << 24, "range of a binomial tail")
    return up(Fr((m * x) ** c * (m * (2**24 - x)) ** (m - c), c**c * (m - c) ** (m - c) << 24 * m))


def tails(weights, samples, threshold):
    """Lower bounds on Pr[sum <= threshold] and Pr[sum > threshold]. Each convolution is one exact product."""
    exact = decimal.Context(prec=decimal.MAX_PREC, Emax=decimal.MAX_EMAX, traps=[decimal.Inexact])

    def convolve(x, y):
        a, b = (decimal.Decimal("".join(f"{t:040}" for t in law)) for _, law in (x, y))
        digits = str(exact.multiply(a, b)).zfill(40 * (len(x[1]) + len(y[1]) - 1))
        law = [int(digits[i:i + 20]) for i in range(0, len(digits), 40)]
        support = [i for i, t in enumerate(law) if t]
        return x[0] + y[0] + support[0], law[support[0]:support[-1] + 1]

    total = single = 0, [w * 10**20 // sum(weights) for w in weights]
    for bit in bin(samples)[3:]:
        total = convolve(total, total)
        if bit == "1":
            total = convolve(total, single)
    cut = max(0, threshold + 1 - total[0])
    return Fr(sum(total[1][:cut]), 10**20), Fr(sum(total[1][cut:]), 10**20)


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


def show(x, digits=3):
    """x rounded up, for printing."""
    return f"{ceil(x * 10**digits) / 10**digits:.{digits}f}"


def lg(x, digits=3):
    return show(log2(x.numerator) - log2(x.denominator), digits)


seen = defaultdict(lambda: defaultdict(set))


def note(group, **values):
    """Records values, whose ranges are printed."""
    for name, x in values.items():
        seen[group][name].add(x)


# ---- The two ends of a run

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


# ---- The inverter

@cache
def one_pass(n, H, u, D, d, a1):
    """The requirements on pass parameters other than D >= 1, the range of the triple and the bound on beta. Returns C_1 and eps_pass."""
    c, k, A = n - u, d + d // p, 10
    L0 = isqrt(9 * c) + 2
    L1 = 5 * (c + L0) // 3 + 1
    eps = Fr("0.000046") + Fr(L1 + a1 * c, 11013**2)
    need(u >= 10 and 3500 <= c <= LONGEST and H - u >= 200 and D <= 10 and 2 * d <= c <= 12 * d and 0 <= a1 <= 600, f"range of the pass at {n, H, u}")
    need(H >= k + 2 and 105 * comb(c, d) << 130 <= 100 * comb(k, d) * p ** (H - k - 2), f"eta at {n, H, u}")
    need(1 / exp(Fr(2 * L0 * L0, L1)) + 4 * (L1 + a1 * c) / exp(2 * A) <= eps < 1, f"eps_pass at {n, H, u}")
    return (5 * c + Fr("7.5") * L0 + 18) * root(c) + 10800 + 2 * A * (L1 + a1 * c), eps


def inverter(n, H, P, u, D, d, a1, La, xi, varsigma, x):
    """Condition (Inverter) without the bound on y. Returns beta, y(T)/T and the condition on main parameters."""
    c, (C1, eps) = n - u, one_pass(n, H, u, D, d, a1)
    need(0 < varsigma < 1 and x > 0 and (0 < La <= 4000 and 0 < xi <= c if a1 else x <= Fr("1.57")), f"range of the inverter at {n, H, u}")
    if a1:
        K, q, success = La + 6, (1 - eps) * Fr(63, 64) * two(-La), Fr(psi(x * x), 2**64)
        large, small, xi_a = 2**BITS, 0, fixed(xi)  # the product of the 1 + xi_a with xi_a > 1 and the sum of the other xi_a, times 2^BITS
        for _ in range(a1):
            large, small = (large + (large * xi_a >> BITS) + 1, small) if xi_a > 2**BITS else (large, small + xi_a)
            xi_a = xi_a * (c - d) // c + 1
        need(large <= two(BITS + La - (small + K * xi_a * Fr(c, d)) / 2**BITS), f"bound on Lambda at {n, H, u}")
        note("inverter parameters with a_1 > 0", a_1=a1, Lambda=La)
    else:
        K, q, xi, success = 1, Fr(1), Fr(d, c), (1 - eps) * sum(Fr((-x * x) ** i * x, factorial(2 * i + 1)) for i in range(8)) ** 2
    beta, Kd = varsigma * xi / c, K * d * max(1, xi)
    need((1 - varsigma) * success >= Fr("0.502"), f"success probability of the inverter at {n, H, u}")
    need(D == 0 or beta * p**D <= 2**50 and 1000 * Kd * beta**2 * p ** (3 * D) <= 2**130, f"bounds on beta at {n, H, u}")

    def main(theta, omega, la, n_):
        z = 1 - omega - theta
        return omega + la / n_ <= Fr("0.97") * beta * z * z and 300 * Kd <= 2**130 * beta * (n_ * z) ** 2

    return beta, Fr("2.2") * C1 * (x * root(perm(n, u) / q) + 2000) / (Fr("0.99") * 2**P), main


# ---- The bound for one run

class Run:
    """Checks the reduction parameters and adds up tau and sigma. A weight is the multiplicity of a step times a sum of coefficients."""

    STEP_LINES = {"step", "distinguishers", "walk", "core", "main", "quantile", "truncation"}
    LINES = {"prime", "source", "size", "cell", "lock", "word", "samples", "batch", "pack", "hash"} | STEP_LINES

    def __init__(self, file):
        need({x[0] for x in file.lines} <= self.LINES and file.one("prime") == [p], "unknown line or another prime")
        self.triples, self.used = {(n, h): P for n, h, P in file.all("source")}, set()
        mantissa, exponent = file.one("size")
        self.Tstar, self.rounds = mantissa << exponent, file.all("cell")
        l1, l2, self.nu, theta = file.one("lock")
        need(2**128 <= self.Tstar <= 2**300 and 2 <= len(self.rounds) <= 200 and l1 % 2 == 0 and 1 <= self.nu <= 2**19, "range of the set")
        need(all(A + B >= 10 for _, A, B in self.rounds) and sum((n + 4) ** 2 // 4 for n, _, _ in self.rounds) < 2**32, "range of the rounds")
        need(l1 + l2 <= 1680 and self.rounds[-1][0] < 2**13, "size of a noise vector")
        self.tau, self.sigma, self.terms, self.boundaries = TWO**-22, TWO**-60, [], []
        steps = self.masking_steps()
        self.ends(file, l1, l2)
        self.masks(steps, file)
        need(len(self.used) == len(file.all("source")), "a triple is unused or repeated")
        self.threshold_test(l1, l2, theta)
        self.tau, self.sigma, self.zeta = (up(x / (1 - self.delta_m)) for x in (self.tau, self.sigma, self.delta_m))

    def threshold_test(self, l1, l2, theta):
        noise = [0] * (p // 2 + 1)
        for i in range(l1 + 1):
            for j in range(l2 + 1):
                half = i - l1 // 2 + 2 * j - l2
                noise[min(half % p, -half % p)] += comb(l1, i) * comb(l2, j)
        passes, self.delta_minus = tails(noise, self.nu, theta)
        self.delta_m, self.delta_f = 1 - passes, 1 - tails([1] + [2] * (p // 2), self.nu, theta)[1]
        need(self.delta_m < Fr(1, 50) and self.delta_m - self.delta_minus < TWO**-41, "range of delta_m")
        self.delta, self.kappa_c, self.kappa_e = 2 * self.delta_m, passes / 2, up((Fr(1, p * p) + self.delta_f) / 2)

    def masking_steps(self):
        """For each masking step: N, h, m, whether it is Bob's in a round t >= 1, the multiplicity, and q_t (0 if case (a) is not allowed)."""
        (n, A, B), (_, A0, B0), steps = self.rounds[0], self.rounds[-1], []
        need(A == B0 == 0 and B % 2 == 1 and min(B, A0) >= 400 and n + 4 >= 1460 and n + 4 - B >= 420, "first or last round")
        for (n, A, B), (n2, A2, B2) in zip(self.rounds, self.rounds[1:]):
            d, u, e, c = max(0, n - n2), max(0, n2 - n), B - B2, A2 - A
            g, odd = divmod(e + d - u - c, 2)
            need(n % 2 == n2 % 2 == (A2 + B2) % 2 == 1 and A2 * B2 == odd == A * g == 0 and min(e, c, g) >= 0, f"step to round {n2, A2, B2}")
            N2, h2 = n2 + 4, (n2 + 4 - A2 - B2) // 2
            steps += [(n + 4 + e, (n + 4 - A - B) // 2 + e, 4 + d + e, True, 1, 0 if A2 else (e - u) // 2), (N2, h2, 4, False, Fr(1, 2), 0)]
        return steps + [(N2, h2, 4, False, 1, 0)]

    @cache
    def listed(self, n, h, guessed, longest=LONGEST, largest=2000):
        """Checks that a triple is listed at (n,h) and lies in the range. Returns P."""
        need((n, h) in self.triples, f"no triple at {n, h}")
        P, u, w = self.triples[n, h], max(guessed, 50), n // 4 + 20
        need(1500 <= n <= longest and 2 * h <= n <= 6 * h and u <= 300 and 200 <= P <= largest, f"range of triple {n, h}")
        need(comb(n, u) << 101 <= p ** (h - u - 1) and comb(n, w) << 101 <= p ** (n - h - w - 1), f"first moments at {n, h}")
        self.used.add((n, h))
        return P

    def boundary(self, kappa, n, k, count, g, G, t, d, lam, l1, l2, *searches):
        """One set of boundary parameters; count is the number of vectors e. Returns v and Y."""
        N, h = n + 4, k + g - t + d
        mu, x = eligible(N + g, h, G, lam, l1, l2, *searches)
        Delta = Fr(p ** (k + g + d + kappa), lam ** min(g, G) * count << max(0, g - G))
        need(N - 2 * k - 2 * d >= 404 and t >= 4 and t + d <= 12 and 0 <= g <= 99 and G <= g + 4 and (kappa == 0 or G >= g) and d >= 0
             and l2 <= 200 and Delta >= 2**36 and comb(N + g, G) * p ** (t + kappa) >= 2**93, "range of the boundary parameters")
        P = self.listed(N + g, h, g + 4, 8704, 900)
        self.boundaries.append((N + g, h, P, show(mu, 1)))
        return Fr(1200 if d else 1080, searches[0]) * mu / p ** (t + d - 1), Fr("12.9") * x * root(Delta) * self.Tstar / 2**P

    def ends(self, file, l1, l2):
        (n, _, B), (g, t, G, lam, *searches) = self.rounds[0], file.one("word")
        v, Y = self.boundary(0, n, (n + 4 - B) // 2, 2**n, g, G, t, 0, lam, n + 4 + g - G, 0, *searches)
        eta = least_eta(v)
        self.tau += up(Fr("2.08") * v / (1 - eta) ** 2)
        self.sigma += up((1 + 2 * eta) * Y)

        def sample(r, g, t, d, lam, *searches):
            n, A, _ = self.rounds[-1]
            return self.boundary(2, n, (n + 4 - A) // 2, comb(n, l1) * comb(n - l1, l2) << l1 + l2, g, g + r, t, d, lam, l1, l2, *searches)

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
        for N, h, m, bob, times, q_t in steps:
            self.where, cases = f"at step {N, h, m}", set()
            need(self.take("step") == [N, h, m, "S" if bob else "independent"], "masking steps")
            need(1460 <= N <= LONGEST and h >= 210 and m <= 410 and (bob or N > 2 * h), f"ranges {self.where}")
            todo = [(m - 1 - i, 1) for i in range(4)] + [(m - 4, Fr(1, 2))] * 4 * bob  # j_0 and the coefficient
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
        """Inverter parameters. Returns beta, y at T* and the condition on main parameters."""
        need(kind == "inverter", f"kind of the parameters at {n, H, u}")
        beta, y, main = inverter(n, H, self.listed(n, H, u), u, D, *numbers)
        y = up(y * self.Tstar)
        need(y <= TWO**-7, f"bound on y at {n, H, u}")
        note("all parameters", u=u, c=n - u)
        return beta, y, main

    def truncation(self, N, h, j0, q, theta, g, s, j, D, *numbers):
        """One truncation with its number q, for j_0 marked coordinates on S(N,h). Returns y."""
        N2, h2 = N + 2 * g + s, h + g + s
        need(0 < theta < 1 and 0 <= g <= h - 200 and 0 <= s <= N - 2 * h and 1000 <= N2 <= LONGEST and j >= max(2, j0 + 2 * g + s) and D >= 1,
             f"range of a truncation {self.where}")
        beta, y, _ = self.parameters(N2 + 2 * D, h2 + D, j + 2 * D, D, *numbers)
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
        need(dict(a=s == 0 and 1 <= q <= q_t and j >= 2 * q + 2 and 0 < n <= 1, b=3 <= s <= B - 10 and 0 < n <= 1, c=s == B and n == 0).get(case),
             f"case ({case}) {self.where}")
        la = dict(a=Fr({2: 25, 3: 14}.get(j - 2 * q, 12), 10 * p**q), b=Fr("1.05") / p**s, c=Fr(0))[case]
        need(theta > 0 and omega >= TWO**-100 and 1 - omega - theta >= TWO**-10, f"range of theta and omega {self.where}")
        _, y, main = self.parameters(N + s, h + s, j + s, 0, *self.take("main"))
        need(main(theta, omega, la, n or 1), f"main parameters {self.where}")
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
        print(f"{M} rounds, {2 * M + 3} messages, {self.distinguishers} distinguishers")
        print(f"{len(self.triples)} triples: lengths {min(self.triples)[0]} to {max(self.triples)[0]}, P {min(P)} to {max(P)}")
        for group, values in sorted(seen.items()):
            print(f"{group}:", ", ".join(f"{name} {cut(min(x), 'ROUND_FLOOR')} to {cut(max(x), 'ROUND_CEILING')}" for name, x in values.items()))
        print("steps of Bob, from the first round on:", ", ".join(f"{len([*x])} with {case}" for case, x in groupby(self.cases)))
        print("(n_*, h, P, n-bar) at the ends:", self.boundaries)
        print(f"{len(self.terms)} truncations, lg of the sum of w <= {show(log2(sum(x[0] for x in self.terms)), 1)}, sigma-hat <= {show(self.sigma_hat, 6)},",
              f"lg U_max >= {floor(100 * log2(self.Tstar / (64 * self.y) - T_OFF)) / 100}")
        print(", ".join(f"{name} <= {show(getattr(self, name), 6)}" for name in ("delta_m", "delta_f", "kappa_e", "tau", "sigma")), end=", ")
        print(f"y_* <= {show(self.y, 6)}, lg(delta_m-delta_-) <= {lg(self.delta_m - self.delta_minus, 1)}")


# ---- Sessions

@cache
def tail(a, top):
    """The largest Pr[Bin(m,1/2) >= (m+a)/2] over m <= top. For a > 0 it does not decrease when m grows by two."""
    return max(Fr(sum(comb(m, i) for i in range(-(-(m + a) // 2), m + 1)), 2**m) for m in (top - 1, top)) if a > 0 else Fr(1)


class Session:
    STEPS = 360  # the recursions use at most this many runs

    def __init__(self, file, run, recursions):
        (W, K0, K1), (deviation, c_bar, D_f) = file.one("batch"), file.one("pack")
        V, c_f, D = W // 2, D_f - 1, W // 4 + deviation + c_bar
        need(W % 4 == 0 and W <= 696 and V < p * p and deviation > 0 and 0 < c_bar < c_f < D <= V and 5 <= K0 <= min(K1, self.STEPS) and K1 <= W, "range of the batch")
        need(file.one("hash") == [1, 256, 256, 512], "lengths of the salt, the tag and the seeds")
        need(sum(comb(K1, i) for i in range(5)) < 2**34, "number of evaluations of the tag")
        self.run, self.recursions, self.W, self.V, self.K0, self.c_bar, self.c_f, self.D, self.D_f = run, recursions, W, V, K0, c_bar, c_f, D, D_f
        self.d_bar, self.s_minus, self.s_plus = 2 * D - V, V * 49 // 100 - 2 * isqrt(V), V * 49 // 100 + 2 * isqrt(V)
        need(c_f < self.d_bar and self.s_minus > 2 * c_f, "range of c-bar_f")
        self.pi = Fr(sum(comb(V, i) for i in range(V // 2 - deviation, V // 2 + deviation + 1)), 2**V)
        self.agreeing = binomial(W, run.kappa_c)
        self.fail = up(sum(self.agreeing[:K0] + binomial(W, Fr(1, 2) + run.kappa_e)[K1 + 1:] + binomial(W, run.kappa_e)[5:]))
        need(self.fail**BATCHES + TWO**-70 < TWO**-64, "probability of an abort")
        need(K0 - 4 >= 265 and self.pi**2 * (1 - self.fail) > Fr(1, 4), "raw keys")
        print(f"W {W}, K0 {K0}, K1 {K1}, Delta_w {deviation}, c-bar {c_bar}, D {D}, D_f {D_f}; c-bar_f {c_f}, d-bar {self.d_bar}, s_- {self.s_minus}, s_+ {self.s_plus}")
        print(f"1/pi_w^2 <= {show(1 / self.pi**2, 4)}, lg f_p <= {lg(self.fail)}, lg(f_p^8+2^-70) <= {lg(self.fail**BATCHES + TWO**-70)}")

    def implementation(self):
        """Bytes, condition (Failures) and the probability of a message 'stop'."""
        W, rounds, nu, M = self.W, self.run.rounds, self.run.nu, len(self.run.rounds)
        bits, (n0, A0, _) = (p**8 - 1).bit_length(), rounds[-1]
        size = lambda l: -(-bits * -(-l // 8) // 8)
        body = lambda N, h: (h - 24) * (N - 2 * h + 24) + comb(h - 24, 2)
        header = lambda N, h: 6 + 24 * size(N - 2 * h + 24)
        alice = bob = largest = drawn = 0
        for i, (n, A, B) in enumerate(rounds):
            N, h = n + 4, (n + 4 - A - B) // 2
            length = body(N, h)
            alice += 2 * (self.D if i else self.D_f) * size(length + length % 2) + W * (1 + header(N, h) + size(N - h if A else h))
            largest = max(largest, self.V * size(length + length % 2))
            drawn += length + 1 + 16 * 64 * N + N
        cosets = W * (1 + header(N + 2, h + 2) + size(body(N + 2, h + 2)) + 2 * size(N - h))
        samples = W * sum(1 + (h + 4) * size(min(64, nu - i)) for i in range(0, nu, 64))
        drawn, eliminations = drawn + 16 * 18 * (A0 + 48), [(h + 2, n0, 6)]
        for (n, A, B), (n2, A2, B2) in zip(rounds, rounds[1:]):
            d, u, e, c = max(0, n - n2), max(0, n2 - n), B - B2, A2 - A
            g, (sent, odd) = (e + d - u - c) // 2, divmod(e + min(u + c, e), 2)
            need(not odd, "pairs of frame vectors")
            N, h = n2 + 4 + c, (n2 + 4 - A2 - B2) // 2 + c
            bob += W * (1 + sent * size(B + 24) + header(N, h) + size(body(N, h)) + (g + 1) * size(N - h if A2 else h))
            drawn += 16 * (e + 16) * (B + 48)
            eliminations += [(h + g, n - d, 4 + d + e), (h, n2, 4 + c)]
        total = alice + bob + cosets + samples
        self.mean_bytes = (total + 10**5) / (1 - self.fail)
        print(f"a batch: {total} bytes (Alice {alice}, Bob {bob}, cosets {cosets}, samples {samples}) and fewer than 10^5 more")
        print(f"mean of a session: at most {show(self.mean_bytes / 10**9)} GB")
        need(all(1000 * rows <= 528 * masked and rows >= 48 + 2 * marked and masked >= 1500 for rows, masked, marked in eliminations), "range of an elimination")
        print(f"largest ratio h/n of an elimination: {show(max(Fr(a, b) for a, b, _ in eliminations), 4)}")
        need(Fr(100, 72) ** ((p - 1) // 4) < 27, "bound for the cycles")
        runs, beta, pivots = BATCHES * W, Fr(101, 100 * (p - 1) * p**23), sum(x[0] - 24 for x in eliminations)
        stops = [
            ("exceptions and pivots of headers", runs * 5 * (M + 1) * beta, -102),
            ("elimination steps with j >= 24", runs * pivots * Fr(2, p**31), -126),
            ("elimination steps with j < 24", runs * 2 * M * Fr(2**48, p**32), -97.5),
            ("sampler for almost balanced strings", 2 * BATCHES * (1 - self.pi) ** 64, -98),
            ("other samplers", (runs * (drawn + 8 * M + 4 * nu) + 2**20) * Fr(256 % p, 256) ** 64 + runs * nu * n0 * Fr(2 * n0, 2**16) ** 65
             + runs * 2 * M * (Fr(comb(max(rounds)[0], 2), 2**48) ** 8 + TWO**-190), -105),
        ]
        for name, x, bound in stops + [
            ("stop in a session", sum(x for _, x, _ in stops), -96),
            ("number of elimination steps", Fr(runs * pivots), 34),
            ("exception in one run", (2 * M + 1) * beta, -101),
            ("field elements in a batch", Fr(64 * total, bits), 41),
            ("20th power of the number of bits of eight batches", Fr(64 * (total + 10**5)) ** 20, 918.2),
            ("sampler for noise vectors, one run", nu * n0 * Fr(2 * n0, 2**16) ** 65, -118),
            ("bits of the views of a batch", Fr(6 * 64 * (total + 10**5 + 2 * M * largest), bits), 44),  # with all bodies
            ("bits of the view of a run", Fr(6 * (2 * M * LONGEST + nu) * LONGEST), 40),
            ("noise vectors drawn to condition the runs", Fr(256 * W * nu), 36.7),
            ("size of the runs of a batch", Fr(W * (90 * M + 4500) << 50), 74),
        ]:
            print(f"{name}: 2^{lg(x, 2)} (claim: 2^{bound})")
            need(x**10 < TWO ** round(10 * bound), name)

    def call(self, args, *x):
        out = subprocess.run([self.recursions, *args], input=" ".join(repr(float(y)) for y in x), capture_output=True, text=True, check=True).stdout
        return [[fixed(Fr(float(y))) + 1 for y in line.split()] for line in out.splitlines()]

    def probability(self, kind, zeta, tau, k, start, cap, shifts, steps):
        """G(J,0,0) for J = 0..steps and each shift l; the initial values are at most 2^(start-l-j)."""
        return [[v[j] for j in shifts] for v in zip(*self.call([kind], zeta, tau, k, start, cap, self.c_bar, steps, max(shifts) + 1))]

    def classical(self, k, lgq, cap):
        """The mean of B_d(S); cap is Lambda_0, top is i_*, and k(u) is the number k for circuits of u times the size of Eve."""
        run, V, d_bar, lo, hi = self.run, self.V, self.d_bar, self.s_minus, self.s_plus
        chance = -up(-(1 - run.delta) / 2)  # (1-delta)/2, with delta rounded up
        scale, top, cuts = up((1 - run.delta / 2) / (2 * chance)), lgq + 32 + 14, range(4, d_bar + 1, 4)
        k_i = lambda i: up(scale * k(1 + (552 + Fr(3 * i, 2)) / 1024))
        rest = [x[0] for x in self.probability("c", 0, run.tau * scale, k_i(top), lgq, cap, [0], top)]
        ks, B = [k_i(i) for i in range(1, self.STEPS + 1)], []
        mass = [[0] * (V + 1) for _ in range(len(cuts) + 1)]  # the distribution of (d, s) for one half-batch; the last row is d = infinity
        for m, x in enumerate(binomial(V, chance)):
            for j in range(V - m + 1):
                gap = abs(2 * j - V + m)
                mass[max(0, gap - 1) // 4 if gap <= cuts[-1] and lo <= m <= hi else -1][m] += comb(V - m, j)
            for row in mass:
                row[m] = ceil(row[m] * x * 2 ** (1000 - V + m))
        for d in cuts:
            omega = [Fr(lo - c, lo - c + min(0, d_bar - d - c)) for c in range(self.c_f)]
            factors = [x for c, a in enumerate(omega) for x in (2 * a, up(a * root(2 * (tail(d_bar - d - c, hi) + tail(d_bar - c, hi)))))]
            B.append([x[0] for x in self.call([], run.tau * scale, lgq, cap, self.c_f, len(ks), *factors, *ks)])
        mean, below = 0, [0] * (V + 1)
        for row, b in zip(mass, B + [rest]):
            mean += sum(x * sum((u + 2 * d) * b[min(m + l, len(b) - 1)] for l, (u, d) in enumerate(zip(row, below))) for m, x in enumerate(row) if x)
            below = [a + b for a, b in zip(row, below)]
        return Fr(mean, 2 ** (2000 + BITS))

    def quantum(self, k, lgq, cap):
        """The weighted mean of Q(J) over J >= K0-4."""
        run, W, K0, I = self.run, self.W, self.K0, min(self.STEPS // 2, lgq + 32 + 10)
        shifts = [max(0, lgq - i, i - lgq - 2) for i in range(I + 1)]
        G = self.probability("q", run.zeta, run.tau, k(2 + Fr(8000, 1024)), 2 * lgq + 4, cap, shifts, self.STEPS)
        Q = [(380 * v[30] + 354 * sum(v)) // 1000 + 1 + fixed(TWO ** (lgq + 1 - I)) for v in G]
        weight = lambda J: sum(binomial(W - J, 2 * run.kappa_e)[K0 - J:]) if J < K0 else 1
        mean = sum(self.agreeing[J] * weight(J) * Q[min(J, self.STEPS)] for J in range(K0 - 4, W + 1))
        return up(((1 - run.delta_minus) / (1 - run.delta_m)) ** W) * mean / 2**BITS

    def ratio(self, kind, E, T_key, size):
        """A bound on advantage / (T/2^E), if size(u) bounds U + T_off for circuits of u times the size of Eve."""
        need(kind in ("classical", "quantum") and 118 <= E <= 300 and E + 36 <= self.STEPS, "range of a claim")

        def k(u):
            need(self.run.y * max(size(u) / self.run.Tstar, 2) <= TWO**-6, "condition on y")
            return up(self.run.sigma * size(u) / self.run.Tstar)

        mean = getattr(self, kind)(k, E - 10, Fr(2**E, T_key))
        return SESSIONS * mean / (self.pi**2 * (1 - self.fail)) + 2**E * (SESSIONS**2 * TWO**-246 + SESSIONS * TWO**-216 + TWO**-246)

    def circuits(self, kind, E):
        """Security level E against circuits, for 2^32 sessions and every query cost from 2^10 on."""
        T_key = 2**11 * SESSIONS
        r = self.ratio(kind, E, T_key, lambda u: max(u * 2**E + T_OFF, (u * T_key + T_OFF) * root(Fr(2**E, T_key))))
        print(f"{kind} circuits, level {E}: left-hand side <= {show(r)}")
        need(r < 1, f"security level {E}")

    def machines(self, kind, level, E, S):
        """A security level against machines with memory, and that level less 3 if a step of a program takes eight of the machine."""
        low, high = two(Fr(S)), up(1 / two(-Fr(S)))  # bounds on 2^S
        r = self.ratio(kind, E, SESSIONS, lambda u: high)
        print(f"{kind} machines, level {level}, programs {level - 3}: left-hand side <= {show(r)} for E = {E}, S = {S}")
        L = Fr("1.01") * SESSIONS * 8 * self.mean_bytes
        U = lambda T: (1 if kind == "classical" else 2) * (544 * T * T + Fr("1.1") * L * T + 2**44 * T)
        fits = lambda l, slower: all((U(slower * T) + T_OFF) ** 2 <= low**2 * T / 2**l for T in (SESSIONS, 2**l))
        need(r < Fr("0.96") and level <= E and fits(level, 1) and fits(level - 3, 8), f"security level {level} against machines")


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
        session.machines("classical", 67, 129, "144.1")
        session.machines("quantum", 62, 121, "137.4")
    print("PASS")


if __name__ == "__main__":
    need(len(sys.argv) in (2, 3, 5), "usage")
    main(*sys.argv[1:])
