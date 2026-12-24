# Checks the conditions on the parameters in choices.txt and evaluates the bounds again, from the paper's formulas.
# Each solver has its own unit.
# Prints one line for each block: PASS or FAIL, row, case, lo, hi, greatest ratio.
import sys
from functools import cache
from itertools import accumulate
from math import ceil, comb, exp, floor, inf, isqrt, log, log2, sqrt
from pathlib import Path

h, w, L, FACTORS = 2**17.2, 1088, 256, (1, 1.05, 1.1, 1.2, 1.3, 1.5)
binom, failed = cache(comb), set()
POWER = [[0, *accumulate(x ** (-e / 2) for x in range(1, 31000))] for e in range(7)]


def up(a, b):
    return -(-a // b)


def nu(i):
    return isqrt(2**i - 1) + 1


def y(v, n):
    return min(v, sqrt(v / n) / 2)


def need(**conditions):
    failed.update(name for name, ok in conditions.items() if not ok)


@cache
def merge(i, j):
    if i == 1 or j == 0:
        return j
    return merge(i // 2, up(j, 2)) + merge(i // 2, j // 2) + (i + j - 1) // 2


@cache
def grid(entries, c):  # (omega, index of the factor) -> (a_n, b_n)
    N = [
        (o * o - o + 4) * 2**o // 4 * (290 + 2 * w + 2 * c)
        + merge(2**o, entries) * (290 + 2 * w + 4 * c)
        + (2**o + entries) * (7 * w + 4 * c)
        + entries * (29 + w + c)
        for o in range(28)
    ]
    return {
        (o, x): (max(0, *(N[j] - b * (2**j // 2) for j in range(o + 1))), b)
        for o in range(8, 28)
        for x, f in enumerate(FACTORS)
        for b in [f * N[o] / 2**o]
    }


def product(A, x):  # m(A, x): the maximum is at an end or at the vertex of the parabola
    vertex = min(1, max(0, (1 / (1 - x) - 1 / (A - 1)) / 2))
    return max(max(1 / 4, 1 - t + x * t) * (1 + t * (A - 1)) for t in (0, vertex, 1))


@cache
def lookup(P, J):
    M = up(P * J, 8)
    mu = M / 2**8
    r = floor(mu) + 1
    while r * log(r / mu) - r + mu < 30:
        r += 1
    return 143 * w * M + (16 * r + 20) * 2**16


class Row:
    def __init__(s, x):
        s.back, s.label = x[1][0] in 'Rr', x[1][0] in 'fr'
        s.steps, s.a = map(int, (x[1][1:] or '0:999').split(':'))
        s.k, s.tA, s.tB, s.lA, s.lB, s.m = map(int, x[2:8])
        s.lam, s.beta = map(float, x[8:10])
        s.C, s.delta, s.F, s.Z, s.Y, s.d, s.d1, s.U, s.J, s.J1 = [2 ** float(z) for z in x[10:20]]
        s.delta = 1 / s.delta
        s.code = {
            True: (int(x[24]), int(x[25]), s.tB + 1, float(x[26])),
            False: (int(x[21]), int(x[22]), s.tA, float(x[23])),
        }
        s.slots, s.ups = (L - 1) * s.lB, s.U > 1


class Solver:  # the costs of one kind of run, and the selection; sigma = 0: no shared look-ups
    def __init__(s, R, large, slot, c, sigma, M1=0):
        k, l, u, z = R.k, R.lA * slot, R.ups, R.label
        n, r, t, X = R.code[slot]
        s.J = J = up(k + l, w)
        P = up(k + L * R.lB, 512)
        s.slot, s.c = slot, c
        s.entries, A1 = (512 * P * J + 8448, lookup(P + 1, J)) if slot else (k * J, lookup(up(k, 512), J))
        A1 = (5.9 + 2 * u if z else 3.5 + u) + A1 / h
        s.base = 5.7 + 2 * u if z else 3.4 + u
        Ls = 100 * z + 6 * (c + 11) + (14449 if slot else 14207 + (J + 34) * (c + 11) / 11)
        s.scale, s.fixed = (lambda A: A), None
        if not R.back:
            Pi = 4 ** R.beta if large else (3.111 + 0.49 * z + u) * R.C
            s.fixed = 1 / 124000 if large and sigma else None
            need(row=large or not sigma)
        elif large:
            Pi, x = 4 ** (R.beta + 1), (sigma + Ls + 194 if sigma else 602 + 96 * z + 194 * u) / h
            s.scale = lambda A: product(A, x)
            if sigma:
                s.fixed = 1.001 / sigma
                need(sigma=4000 <= sigma <= 124000 and x < 1)
        elif sigma:
            Pi = 4 * 1.001 * (1 + Ls / 194) * R.C
            s.fixed = 1.001 * R.C / (194 * 4**R.beta)
        else:
            Pi = (12.45 + 1.96 * z + 4 * u) * R.C
        s.unit, s.A1, s.B = Pi / 2**X, s.scale(A1), up(2 * k + M1, k // t)
        s.pc = binom(2 * k + M1, t) / binom(n, t)
        s.pi1 = binom(2 * k, t - slot) / binom(n, t)
        s.eps = 2.0 ** (-c if slot else 1 - c)
        s.lines = {
            b: [(0, s.A1), *(s.line(s.entries, b, q) for q in grid(s.entries, b) if s.fixed)] for b in (c, c + 11)
        }
        least = min(A for x in s.lines.values() for _, A in x)  # the values for a layout are larger
        need(
            instance=2 <= t <= 466 and n < 2**19 and r * r * n < 2**54 and k >= 170 * t,
            c=44 <= c <= 385 and (slot or c % 11 == 0),
            rows=r - k - l - c - 11 >= 0,
            columns=2 * k + M1 <= n,
            M=20 * M1 <= 9 * k and M1 <= R.slots,
            J=J <= 170 and up(J, c) <= 4 and k < 91 * 2**11,
            entries=s.entries < 2**27,
            Xi=X <= 500,
            least=least >= 1,
            classical=(
                (27.8 + 6.6 * u * z) * 2 ** (R.lam + 19) <= 0.85 * Pi * least
                if R.back
                else (4.2 + u * z) * 2 ** (R.lam + 23) <= 0.98 * Pi * least
            ),
        )

    def line(s, entries, c, q):
        a, b = grid(entries, c)[q]
        f1 = up(s.J, c) * (1346 * up(c, 6) + 2 * c) if s.slot else 2 * c * c + (s.J * w + 2**13) * c / 11 + 80 * s.J
        return a * s.fixed, s.scale(s.base + (f1 + b) / h)

    def cost(s, x, more=0):
        return min(F + A * x for F, A in s.lines[s.c + more])

    def rounds(s, i0, i1, d, i):  # A, c_0, S, sum of the chi_j, cost of the rounds before the last size
        c0 = s.cost(nu(i))
        A = c0 / nu(i)
        need(rounds=i0 >= -1 and d >= 1)
        if i0 < 0:
            return A, c0, 0, 0, 0
        runs, done, c0 = [nu(j) for j in range(i1, i, d)], nu(i0), s.cost(1)
        x = max(0, c0 - A)
        S, chi, K = x * sqrt(done - 1), x * (done - 1), done * c0 + sum(map(s.cost, runs))
        for a, b in zip([1] + runs, runs + [nu(i)]):
            x = max(0, s.cost(b) - A * a)
            S += x / (2 * sqrt(done))
            chi += x
            done += b
        return A, c0, S, chi, K


def event(R, large, slot, M0, c, sigma, *r):  # sums of th^, th^^2 and e over the steps a <= j < b
    M0, c, sigma, *r = map(int, (M0, c, sigma, *r))
    s = Solver(R, large, slot, c, sigma, M0 * slot)
    A, c0, S, chi, _ = s.rounds(*r)
    need(single=sigma or r[0] < 0 == r[3], key=slot or M0 == 1)
    Fs, As = min(s.lines[c + 11], key=lambda x: x[0] + x[1] * 2**36)
    La = 128 * A + 42 * s.B * log(1024 * s.B) * As
    eta = 2**-30 + 2**-21 * s.pc
    S1, X, A2 = (
        (1 + s.pc + 2**-14) * S,
        c0 + chi + s.B * (Fs + As) + A,
        (1 + 22.5 * s.pc + 2**-9.5) * A / 1.984 + eta * La,
    )

    def sums(gamma, a=0, b=0):
        kappa = s.unit * gamma
        u = kappa / s.pi1
        q = max(0.7 * u * A2, 2**41 * s.eps * M0)  # the values for M_j = 1
        need(kappa=kappa >= 2**-390, theta=q < 1, cost=kappa * (X + 2 * La * M0 / q) <= 2**-9)
        z = min(b, max(a, R.slots - M0))
        p = [(z - a) * M0 ** (-e / 2) + POWER[e][R.slots - z] - POWER[e][R.slots - b] if slot else 1 for e in range(7)]
        t = {1: sqrt(q), 2: 0.35 * u * (S1 + c0), 3: 0.35 * u * eta * sqrt(q) * X}
        return (
            sum(x * p[e] for e, x in t.items()),
            sum(x * v * p[e + f] for e, x in t.items() for f, v in t.items()),
            0.7 * u * c0 * p[2],
        )

    return sums


def layout(R, s, E0, G):
    Jf = R.k // w
    Dn = (R.code[False][0] - 2 * R.k) // w
    need(blocks=0 <= Dn <= 256 - s.J and R.k * (s.J + Dn) < 2**27, E0=E0 >= 0, shared=s.fixed)
    return (
        R.k * (s.J + Dn),
        1 + G * binom(Dn + E0, Dn) / binom(Jf + Dn, Dn),
        binom(Jf, E0 + 1) * binom(2 * R.k - (E0 + 1) * w, R.tA) / binom(2 * R.k, R.tA),
    )


def chain(R, large, *x):  # key steps with layouts, as in ../rewind/second.py
    c, omega, i, sigma, E0, lgG = map(int, x[:6])
    y1, y2, y3, y4 = map(float, x[6:])
    s, s1, G = Solver(R, large, False, c, sigma), Solver(R, large, False, c, 0), 2**lgG
    entries, f, outside = layout(R, s, E0, G)
    (F, A0), (Fd, Ad) = s.line(entries, c, (omega, i)), s.line(s.entries, c + 11, (omega, i))
    A, pi, B = (1 + y1) * A0, s.pc, s.B
    need(G=G <= 2**30)

    def counts(alpha, tau):
        x = (alpha + tau) / tau**2
        return ceil(128 * x), ceil(42 * log(1024 * B) * x)

    def bound(alpha, kappa, tau, A, c0, total, chi=(), rhoF=0, G=1, f=1):
        zeta, a = alpha + tau, alpha + 0.004 * tau
        need(
            tau=0 < tau < 1,
            kappa=kappa >= 2**-390,
            epsilon=s.eps * zeta <= 2**-40 * tau**2,
            cost=kappa * (rhoF + G * total) <= 2**-9,
        )
        flat = sum(x * min(y(a, n), 2 * zeta * exp(-0.492 * n * tau**2 / zeta) / (0.992 * n * tau)) for x, n in chi)
        return (
            0.7
            * kappa
            / pi
            * f
            * (
                c0
                + rhoF / G
                + A * (a + (22.5 * pi + 2**-9.5) * zeta) / (1.984 * tau)
                + flat
                + (pi + 2**-14) * sum(x * y(zeta, n) for x, n in chi)
                + (2**-30 + 2**-21 * pi) * tau * total
            )
        )

    def step(alpha, gamma):
        kappa = s.unit * gamma
        q = 0.7 * kappa / pi * f * A / 1.984
        tau = max(sqrt(q * alpha), q)
        zeta = alpha + tau
        nstar, nd = counts(alpha, tau)
        runs, done = [1], [1]
        while done[-1] < min(y3 * zeta / tau**2, nstar):
            runs.append(max(ceil(y2 * max(1, done[-1] * zeta) ** 0.75 / zeta), floor((1 + y1) * runs[-1])))
            done.append(done[-1] + runs[-1])
        if done[-1] < nstar:
            runs.append(nstar - done[-1])
            done.append(nstar)
        h2 = bound(
            alpha,
            kappa,
            tau,
            A,
            A0,
            A0 * done[-1] + B * (Fd + Ad * nd),
            [(max(0, A0 * b - A * a), n) for a, b, n in zip(runs, runs[1:], done)],
            len(runs) * F,
            G,
            f,
        )
        tau1, h1 = min(1, 2**y4 * zeta), 0
        if alpha + tau1 < 1:
            nstar, nd = counts(alpha, tau1)
            h1 = bound(alpha, s1.unit * gamma, tau1, s1.A1, s1.A1, s1.A1 * (nstar + B * nd))
        return alpha + tau + h2 + min(1, outside) * tau1 + h1

    return step


def signed(
    R, large, kind, c, lgtau, *x
):  # step bounds as in ../longer/second.py; tau grows with the root of gamma within a block
    s = Solver(R, large, False, int(c), large)
    pi = s.pc

    def Gamma(gamma, first):
        tau, kappa = 2 ** float(lgtau) * sqrt(gamma / first), s.unit * gamma
        nstar = ceil(128 / tau**2)
        K2 = s.B * s.cost(ceil(42 * log(1024 * s.B) / tau**2), 11)
        if kind == 'L':
            omega, i, E0, G = map(int, x[:4])
            y1, y2, nu0, y3 = map(float, x[4:])
            entries, f, outside = layout(R, s, E0, G)
            F, A0 = s.line(entries, s.c, (omega, i))
            A = (1 + y1) * A0
            runs, done = [int(nu0)], [int(nu0)]
            while done[-1] < y3 / tau**2:
                runs.append(max(ceil(y2 * done[-1] ** 0.75), floor((1 + y1) * runs[-1])))
                done.append(done[-1] + runs[-1])
            runs.append(nstar - done[-1])
            need(outside=outside <= 2**-17, G=1 <= G <= 2**21, f=f <= 2, rounds=min(runs) >= 1)
            chi = [(max(0, A0 * b - A * a), n) for a, b, n in zip(runs, runs[1:], done)]
            c0, K1, rhoF, S = A0 * runs[0], A0 * nstar, len(runs) * F, sum(a / (2 * sqrt(n)) for a, n in chi)
            flat, more, out = (
                lambda v: sum(a * min(sqrt(v / n) / 2, exp(-0.492 * n * tau**2) / (0.992 * n * tau)) for a, n in chi),
                2 * pi * (K1 + K2),
                2**-15.9,
            )
        else:
            A, c0, S, _, K1 = s.rounds(*map(int, x))
            K1 += (nstar + 2 * nu(int(x[3]))) * A
            G = f = 1
            rhoF = more = out = 0
            flat = lambda v: sqrt(v) * S
        need(
            tau=tau <= 1 / 4,
            epsilon=log2(s.eps) <= -40 + 2 * float(lgtau) and gamma >= first,
            kappa=kappa >= 2**-390,
            cost=kappa * (rhoF + G * K1 + K2) <= 2**-9,
        )
        return (
            lambda v, a: tau
            + out
            + 0.7
            * kappa
            / pi
            * f
            * (
                (1 - a) * (c0 + rhoF / G)
                + A * (v + 22.5 * pi + 2**-9) / (1.984 * tau)
                + flat(v)
                + (pi + 2**-14 + 2**-10 * tau) * S
                + (2**-30 + 2**-22 * pi) * tau * (K1 + K2)
                + more
            )
        )

    return Gamma


def Psi(a, b, y, z):
    return 2 * b + z + 4 * a * sqrt(y + 2 * b + z) + 4 * a * a


def value(R, large, i, gamma, first, slot, key, layouts, Gamma):
    N = floor(gamma * 2**R.lam / R.d)
    J, J1 = min(R.J, R.U * N), min(R.J1, N)
    JA = R.U if R.label else min(J, R.U * R.J1)
    g = gamma / 2 ** (64 * R.steps)
    F, Z, xi = R.F * g, R.Z * g, (R.Z + sqrt(J1) * R.Y) * g
    p = lambda i: (1 + 2**-28) * (binom(R.slots + R.lB, i + R.lB) / (binom(R.slots, i) << R.m))
    Q = (2**R.beta * sqrt(gamma) if large else R.C * gamma / 2**40) / h
    need(Q=Q > 2**20, index=0 <= i <= R.slots)
    (t0, q0, e0), (t1, q1, e1), aA, bA = slot(gamma, 0, i), slot(gamma, i, R.slots), 0, 0
    if R.ups:
        t, q, e = key(gamma)
        aA, bA = (
            sqrt(JA) * R.lA * t / 0.9,
            2**-60 * g + JA * (2 ** -{144: 190, 208: 253, 264: 318}[R.m] + 2**-279) + JA * R.lA * (3 * q + e) / 0.81,
        )
    aB, bB = sqrt(J) * t0, 2**-70 * g + 3 * J * q0
    a, b = aA + aB, bA + bB + J * e0
    a1, b1 = a + sqrt(J) * t1, b + J * (3 * q1 + e1)
    if R.label:
        chi = 1.01 * (sqrt(1 + b1) + a1) ** 2
    else:
        phi = lambda x: 1.001 * (
            xi * p(R.slots) * x
            + (sqrt(1 + b1) + a1) ** 2
            + (sqrt(1 + (Psi(a1, b1, J1 - 1, xi * p(R.slots) * x) if J1 > 1 else 0) + b1) + a1) ** 2
        )
        chi = 1
        while chi < phi(chi) and chi < 2 * J:
            chi = 1.01 * phi(chi)
        if chi < phi(chi):
            chi = inf
    chi = min(1.001 * J, 1.001 * (sqrt(chi + 3 * J * q1) + sqrt(J) * t1) ** 2)
    rest = (2.01 * R.delta * R.F + 2**-40) * g
    if R.back or R.label:
        P = (sqrt(F * p(i) * chi + bB) + aB) ** 2
        if not Gamma:
            alpha = P / JA
            if not layouts:
                t, q, e = key(gamma)
            for _ in range(R.lA):
                need(alpha=alpha < 1)
                alpha = layouts(alpha, gamma) if layouts else alpha + 2 * t * sqrt(alpha) + 2 * q + e
            P = 1.0103 * JA * alpha
        eta = 0
        if R.label:
            r = min(2**65, gamma * 2**R.lam / R.d)
            eta = J * min(J, r) * 2**-256 + r * 2 ** (1 - R.m) + J * (2**270 * g + J) * 2**-319
            P += 1.01 * 2**-R.m * F + 2**-80 * g
        if R.back:
            return eta + (1 + log(4 * Q) / 2) * P + rest
        M = eta + (log(Q) + 2.36) * sqrt(P) + 3.71 * P
    else:
        z = p(i) * min(J * Z, xi * chi)
        f = lambda M: Psi(a, b, (J1 - min(M, 1)) / 2, z)
        M = f(f(f(f(f(0)))))
        need(fixed=M >= f(M))
    need(one=bool(Gamma) != R.ups)
    if Gamma:
        G = Gamma(gamma, first)
        for _ in range(R.lA):
            x = min(M, 1)
            M += G(1 - x * x, x) + 0.0112 * G(1, -1)
    need(at_most_one=M <= 1)
    return M + rest + 2**-188


def main():
    rows, out = [], []
    for kind, *x in map(str.split, Path(__file__).with_name('choices.txt').read_text().splitlines()):
        if kind == 'FAILED':
            sys.exit('the first program found no parameters')
        if kind == 'C':
            rows.append((Row(x), []))
        elif kind == 'I':
            rows[-1][1].append((x, {}))
        else:
            rows[-1][1][-1][1][kind] = x
    if not rows or not all(x for _, x in rows):
        sys.exit('nothing to check')
    for number, (R, blocks) in enumerate(rows):
        reached = {0: 0, 1: 0}
        g0 = max((2**60 + (R.U - 1) * R.d1) / 2**R.lam, 2 ** (-R.a - 4))
        for x, z in blocks:
            failed.clear()
            large, lo, hi, s, i = map(int, x)
            ends = (
                [(lo, hi)]
                if hi == 0 == R.steps and not R.back
                else [(j / s, (j + 1) / s) for j in range(lo * s, hi * s)]
            )
            use = R.ups or R.back and 'B' not in z
            K = [k for k in 'KL' if k in z]
            parts = (
                event(R, large, True, *z['S']),
                use and event(R, large, False, *z['E']),
                'B' in z and chain(R, large, *z['B']),
                K and signed(R, large, K[0], *z[K[0]]),
            )
            v = max(
                value(R, large, i, 2**b, 2 ** ends[0][1], *parts)
                / (2**a * (a > -R.a - 4) + 2 ** -R.a if R.back or R.steps else min(1 / 2, 2 ** (a / 2)))
                for a, b in ends
            )
            need(
                ratio=v <= 1,
                adjacent=lo < hi == reached[large],
                kinds=bool(K) == (not R.back and not R.ups) and ('B' not in z or R.back and large),
            )
            reached[large] = lo
            if x is blocks[-1][0]:
                need(cover=2 ** reached[1] <= g0 and 2 ** reached[0] <= max(g0, 4 ** (R.beta + 40) / R.C**2))
            out.append(f"{'FAIL' if failed else 'PASS'} {number} {' '.join(x[:3])} {v:.4f}\n")
            if failed:
                print(out[-1].strip(), *sorted(failed), file=sys.stderr)
    print(''.join(out), end='')
    return any(x.startswith('FAIL') for x in out)


if __name__ == '__main__':
    sys.exit(int(main()))
