# Checks the conditions on the parameters in choices.txt and evaluates the bound again, from the paper's formulas.
# Prints one line for each block: PASS or FAIL, row, case, lo, hi, greatest ratio.
import sys
from functools import cache
from math import ceil, comb, exp, floor, fsum, log, sqrt
from pathlib import Path

h, w, L, FACTORS = 2**17.2, 1088, 256, (1, 1.05, 1.1, 1.2, 1.3, 1.5)
binom, failed = cache(comb), set()


def up(a, b):
    return -(-a // b)


def y(v, n):
    return min(v, sqrt(v / n) / 2)


def need(**conditions):
    failed.update(name for name, ok in conditions.items() if not ok)


@cache
def merge(i, j):
    if i == 1 or j == 0:
        return j
    return merge(i // 2, up(j, 2)) + merge(i // 2, j // 2) + (i + j - 1) // 2


def product(A, x):  # m(A, x): the maximum is at an end or at the vertex of the parabola
    need(product=A >= 1 and 0 < x <= 1)
    vertex = min(1, max(0, (1 / (1 - x) - 1 / (A - 1)) / 2))
    return max(max(1 / 4, 1 - t + x * t) * (1 + t * (A - 1)) for t in (0, vertex, 1))


def single(case, P, J):  # the cost of a single run, with the least r of the look-up circuit
    M = up(P * J, 8)
    mu = M / 2**8
    r = floor(mu) + 1
    while r * log(r / mu) - r + mu < 30:
        r += 1
    need(lookup=512 * P <= 2**20 and M <= 2**16 and r <= 2**9, J=J <= 170)
    A1 = 3.5 + (143 * w * M + (16 * r + 20) * 2**16) / h
    return product(A1, 602 / h) if case else A1


def shared(J, entries, c, omega, x, sigma, layers):  # F'_n and A'_0
    N = [
        (o * o - o + 4) * 2**o // 4 * (290 + 2 * w + 2 * c)
        + merge(2**o, entries) * (290 + 2 * w + 4 * c)
        + (2**o + entries) * (7 * w + 4 * c)
        + entries * (29 + w + c)
        for o in range(omega + 1)
    ]
    b = FACTORS[x] * N[omega] / 2**omega
    a = max(0, *(N[j] - b * (2**j // 2) for j in range(omega + 1)))
    need(entries=entries < 2**27, network=8 <= omega <= 27 and x >= 0 and c <= 352)
    f1 = 2 * c * c + (J * w + 2**13) * c / 11 + 80 * J
    return 1.001 * a / sigma, product(3.4 + (f1 + b) / h, (sigma + layers + 194) / h)


def selection(k, l, M1, n, r, t, c):  # B and pi_c for p = 0
    B = up(2 * k + M1, k // t)
    need(
        instance=2 <= t <= 466 and n < 2**19 and r * r * n < 2**54 and k >= 170 * t,
        unique=binom(n, t) << 300 < 1 << r,
        c=44 <= c <= 341,
        rows=r - k - l - c - 11 >= 0,
        columns=2 * k + M1 <= n,
        B=B <= 1165,
    )
    return B, binom(2 * k + M1, t) / binom(n, t)


def slot_steps(case, k, tB, lA, lB, n, r, i, M0):  # all slot steps together
    slots, J, P, c = (L - 1) * lB, up(k + lA, w), up(k + L * lB, 512), min(341, r - k - lA - 11)
    A = single(case, P + 1, J)
    B, pc = selection(k, lA, M0, n, r, tB + 1, c)
    Lambda = 128 + 42 * B * log(1024 * B)
    eta = 22.5 * pc + 2**-9.5 + 1.984 * (2**-30 + 2**-21 * pc) * Lambda
    need(
        index=0 <= i <= slots,
        M=1 <= M0 <= slots and 20 * M0 <= 9 * k,
        eta=eta <= 1 / 2,
        entries=512 * P * J + 8448 < 2**27,
    )
    unit = (1 + eta) * 0.7 * A / 1.984 * (binom(n, tB + 1) / binom(2 * k, tB))  # theta_j^2 = kappa unit / M_j
    terms = [unit / min(M0, slots - j) for j in range(i)]
    squares, roots = fsum(terms), fsum(map(sqrt, terms))

    def steps(alpha, kappa):
        first = kappa * unit / M0
        need(
            slot_kappa=kappa >= 2**-350,
            slot_epsilon=2 ** (41 - c) <= first,
            slot_cost=kappa * A * (1 + B + 2 * Lambda / first) <= 2**-9,
        )
        return (sqrt(alpha + 4 * kappa * squares) + sqrt(kappa) * roots) ** 2

    return A, steps


def key_step(case, k, tA, n, r, kind, c, *rest):  # one key step; here pi = pi_c
    c, J, Jf = int(c), up(k, w), k // w
    A1 = single(case, up(k, 512), J)
    B, pi = selection(k, 0, 0, n, r, tA, c)
    need(kind=kind == 'KB'[case], eleven=c % 11 == 0, entries=k * J < 2**27)

    def threshold(alpha, uA):
        square = 0.7 * uA / 1.984
        return max(sqrt(square * alpha), square)

    def counts(alpha, tau):
        x = (alpha + tau) / tau**2
        return ceil(128 * x), ceil(42 * log(1024 * B) * x)

    def bound(alpha, kappa, tau, A, c0, total, chi=(), rhoF=0, G=1, f=1):  # one hybrid step for an event, case (Up)
        zeta, a = alpha + tau, alpha + 0.004 * tau
        need(
            tau=0 < tau < 1,
            key_kappa=kappa >= 2**-350,
            key_epsilon=2 ** (1 - c) * zeta <= 2**-40 * tau**2,
            key_cost=kappa * (rhoF + G * total) <= 2**-9,
            A=A > 0 and c0 >= 1,
        )
        S = sum(x * y(zeta, s) for x, s in chi)
        flat = sum(x * min(y(a, s), 2 * zeta * exp(-0.492 * s * tau**2 / zeta) / (0.992 * s * tau)) for x, s in chi)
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
                + (pi + 2**-14) * S
                + (2**-30 + 2**-21 * pi) * tau * total
            )
        )

    def H1(alpha, kappa, tau):
        if alpha + tau >= 1:
            return 0
        nstar, nd = counts(alpha, tau)
        return bound(alpha, kappa, tau, A1, A1, A1 * (nstar + B * nd))

    def small(alpha, kappa):
        tau = threshold(alpha, kappa / pi * A1)
        return alpha + tau + H1(alpha, kappa, tau)

    if not case:
        return A1, small
    omega, x, sigma, E0, lgG = map(int, rest[:5])
    y1, y2, y3, y4 = map(float, rest[5:])
    Dn, G, layers = (n - 2 * k) // w, 2**lgG, 16122 + 2 * (c + 11) + (J + 34) * (c + 11) / 11
    F, A0 = shared(J, k * (J + Dn), c, omega, x, sigma, layers)
    Fd, Ad = shared(J, k * J, c + 11, omega, x, sigma, layers)
    A, f = (1 + y1) * A0, 1 + G * binom(Dn + E0, Dn) / binom(Jf + Dn, Dn)
    outside = binom(Jf, E0 + 1) * binom(2 * k - (E0 + 1) * w, tA) / binom(2 * k, tA)
    need(
        blocks=Dn >= 0 and J + Dn <= 256,
        G=1 <= G <= 2**30,
        sigma=4000 <= sigma <= 124000,
        k=k < 91 * 2**11,
        layers=layers < 26000 and sigma + layers < h - 194,
        E0=E0 >= 0,
        decoding=F >= 0 and Fd >= 0 and Ad >= 1,
    )

    def large(alpha, kappa):
        tau = threshold(alpha, kappa / pi * f * A)
        zeta = alpha + tau
        nstar, nd = counts(alpha, tau)
        runs, done = [1], [1]
        while done[-1] < min(y3 * zeta / tau**2, nstar):
            runs.append(max(ceil(y2 * max(1, done[-1] * zeta) ** 0.75 / zeta), floor((1 + y1) * runs[-1])))
            done.append(done[-1] + runs[-1])
        if done[-1] < nstar:
            runs.append(nstar - done[-1])
            done.append(nstar)
        need(rounds=min(runs) >= 1 and done[-2] < nstar <= done[-1])
        chi = [(max(0, A0 * b - A * a), s) for a, b, s in zip(runs, runs[1:], done)]
        H2 = bound(alpha, kappa, tau, A, A0, A0 * done[-1] + B * (Fd + Ad * nd), chi, len(runs) * F, G, f)
        tau1 = min(1, 2**y4 * zeta)
        return alpha + tau + H2 + outside * tau1 + H1(alpha, kappa, tau1)

    return A1, large


def ratios(row, case, lo, hi, s, i, M0, key):  # the left-hand side over the lower end, for each interval of a block
    k, tA, tB, lA, lB, m = map(int, row[:6])
    lam, beta, lgC, lgd, lgF, lgF1, nA, rA, XA, nB, rB, XB = map(float, row[6:])
    Pi, slots = 4 ** (beta + 1) if case else 12.45 * 2**lgC, (L - 1) * lB
    AB, slot = slot_steps(case, k, tB, lA, lB, int(nB), int(rB), i, M0)
    AA, step = key_step(case, k, tA, int(nA), int(rA), *key)
    need(classical=23.6 * 2 ** (lam + 18) <= Pi * (1 if case else min(AA, AB)) / 2)
    p = (1 + 2**-28) * (binom(slots + lB, i + lB) / (binom(slots, i) << m))
    for j in range(lo * s, hi * s):
        gamma = 2 ** ((j + 1) / s)
        alpha = slot(2**lgF1 * gamma * p, Pi * gamma / 2**XB) + 2**-352
        for _ in range(lA):
            need(alpha=alpha < 1)
            alpha = step(alpha, Pi * gamma / 2**XA)
        Q = (2**beta * sqrt(gamma) if case else 2 ** (lgC - 40) * gamma) / h
        yield (1.0103 * (1 + log(4 * max(Q, 1)) / 2) * alpha + (2.01 * 2 ** (lgF - lgd) + 2**-15) * gamma) / 2 ** (
            j / s
        )


def main():
    rows, out = [], []
    for kind, *x in map(str.split, Path(__file__).with_name('choices.txt').read_text().splitlines()):
        if kind == 'FAILED':
            sys.exit('the first program found no parameters')
        if kind == 'C':
            rows.append((x[1:], []))
        elif kind == 'I':
            rows[-1][1].append([x])
        elif kind != 'R':
            rows[-1][1][-1].append([kind, *x])
    if not rows or not all(x for _, x in rows):
        sys.exit('nothing to check')
    for number, (row, blocks) in enumerate(rows):
        reached = {0: 0, 1: 0}
        for x, key in blocks:
            failed.clear()
            case, lo, hi = map(int, x[:3])
            value = max(ratios(row, *map(int, x), key))
            need(ratio=value <= 1, adjacent=lo < hi == reached[case])
            reached[case] = lo
            if x is blocks[-1][0]:
                need(cover=max(reached.values()) <= 60 - float(row[6]))
            out.append(f"{'FAIL' if failed else 'PASS'} {number} {' '.join(x[:3])} {value:.4f}\n")
            if failed:
                print(out[-1].strip(), *sorted(failed), file=sys.stderr)
    print(''.join(out), end='')
    return any(x.startswith('FAIL') for x in out)


if __name__ == '__main__':
    sys.exit(int(main()))
