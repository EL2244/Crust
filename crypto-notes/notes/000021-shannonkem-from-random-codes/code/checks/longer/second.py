# Checks the conditions on the parameters in choices.txt and evaluates the bound again, from the paper's formulas.
# Prints one line for each interval: PASS or FAIL, row, case, lo, hi, ratio, least value of A_0 and A_1.
import sys
from fractions import Fraction
from functools import cache
from math import ceil, comb, exp, floor, isqrt, log, sqrt
from pathlib import Path

h, w, L, FACTORS = 2**17.2, 1088, 256, (1, 1.05, 1.1, 1.2, 1.3, 1.5)
binom, failed, used = cache(comb), [], []


def up(a, b):
    return -(-a // b)


def nu(i):
    return isqrt(2**i - 1) + 1


def need(**conditions):
    failed.extend(name for name, ok in conditions.items() if not ok)


@cache
def merge(i, j):
    if i == 1 or j == 0:
        return j
    return merge(i // 2, up(j, 2)) + merge(i // 2, j // 2) + (i + j - 1) // 2


@cache
def grid(slot, J, n1, c):  # (omega, index of the factor) -> (F_0, A_0)
    N = [
        (o * o - o + 4) * 2**o // 4 * (290 + 2 * w + 2 * c)
        + merge(2**o, n1) * (290 + 2 * w + 4 * c)
        + (2**o + n1) * (7 * w + 4 * c)
        + n1 * (29 + w + c)
        for o in range(28)
    ]
    f1 = up(J, c) * (1346 * up(c, 6) + 2 * c) if slot else 2 * c * c + (J * w + 2**13) * c / 11 + 80 * J
    return {
        (o, x): (max(0, *(N[j] - b * (2**j // 2) for j in range(o + 1))) / 124000, 3.4 + (f1 + b) / h)
        for o in range(8, 28)
        for x, y in enumerate(FACTORS)
        for b in [y * N[o] / 2**o]
    }


def single(P, J):  # A_1, with the least r of the look-up circuit
    M = up(P * J, 8)
    mu = M / 2**8
    r = floor(mu) + 1
    while r * log(r / mu) - r + mu < 30:
        r += 1
    need(lookup=512 * P <= 2**20 and J <= 2**9 and M <= 2**16 and r <= 2**9)
    return 3.5 + (143 * w * M + (16 * r + 20) * 2**16) / h


def step(row, case, hi, kind, M, c, p, lgtau, *rest):  # the step function Gamma(v, a)
    k, tA, tB, lA, lB = map(int, row[:5])
    slot = kind == 'S'
    M, c, p, tau = int(M), int(c), int(p), 2 ** float(lgtau)
    *instance, lgXi = row[16:20] if slot else row[12:16]
    n, r, t = map(int, instance)
    l, t1, t2, M1 = (lA, tB, t - tB - 1, M) if slot else (0, tA, t - tA, 0)
    kappa = (4 ** float(row[7]) if case else 3.111 * 2 ** float(row[8])) * 2 ** (hi - float(lgXi))
    J, P = up(k + l, w), up(k + L * lB, 512)
    n1, A1 = (512 * P * J + 8448, single(P + 1, J)) if slot else (k * J, single(up(k, 512), J))
    B = up(2 * k + M1, k // t)
    nstar, n2 = ceil(128 / tau**2), ceil(42 * log(1024 * B) / tau**2)
    need(
        instance=t <= 466 and n < 2**19 and k >= 170 * t,
        unique=binom(n, t) << 300 < 1 << r,
        c=44 <= c <= 341,
        eleven=slot or c % 11 == 0,
        p=0 <= p <= r - k - l - c - 11,
        M=1 <= M and 20 * M <= 9 * k,
        errors=0 <= t2 <= p,
        columns=2 * k + M1 + p <= n,
        tau=0 < tau <= 1 / 4,
        B=B <= 1165,
        epsilon=(-c if slot else 1 - c) <= -40 + 2 * Fraction(lgtau),
        kappa=kappa >= 2**-350,
        entries=n1 < 2**27,
        J=J <= 170 and up(J, c) <= 4,
        k=k < 91 * 2**11,
    )
    beta = binom(2 * k + M1 + p, t) / binom(n, t)
    pi = M * binom(2 * k, t1) * binom(p, t2) / binom(n, t)
    lines = {b: [(0, A1), *(grid(slot, J, n1, b).values() if case else ())] for b in (c, c + 11)}
    used.extend(min(A0 for _, A0 in x) for x in lines.values())

    def cost(x, b=c):
        return min(F0 + A0 * x for F0, A0 in lines[b])

    K2 = B * cost(n2, c + 11)
    if kind == 'B':
        omega, x, Dn, E0, G = map(int, rest[:5])
        y1, y2, nu0, y3 = map(float, rest[5:])
        Jf = k // w
        f = 1 + G * binom(Dn + E0, Dn) / binom(Jf + Dn, Dn)
        table = grid(False, J, k * (J + Dn), c)
        F, A0 = table[omega, x]
        A = (1 + y1) * A0
        used.append(min(a for _, a in table.values()))
        runs, done = [int(nu0)], [0, int(nu0)]
        while done[-1] < y3 / tau**2:
            runs.append(max(ceil(y2 * done[-1] ** 0.75), floor((1 + y1) * runs[-1])))
            done.append(done[-1] + runs[-1])
        runs.append(nstar - done[-1])
        need(
            shared=case == 1,
            Dn=0 <= Dn * w <= n - 2 * k - p,
            blocks=J + Dn <= 256,
            entries=k * (J + Dn) < 2**27,
            E0=E0 >= 0 and binom(Jf, E0 + 1) * binom(2 * k - (E0 + 1) * w, tA) << 17 <= binom(2 * k, tA),
            G=1 <= G <= 2**21,
            f=f <= 2,
            rounds=min(runs) >= 1 and nu0 == runs[0],
        )
        chi = [(max(0, A0 * b - A * a), s) for a, b, s in zip(runs, runs[1:], done[1:])]
        c0, K1, rhoF, S = A0 * runs[0], A0 * nstar, len(runs) * F, sum(x / (2 * sqrt(s)) for x, s in chi)

        def flat(v):
            return sum(x * min(sqrt(v / s) / 2, exp(-0.492 * s * tau**2) / (0.992 * s * tau)) for x, s in chi)

        passing, outside = 2 * beta * (K1 + K2), 2**-15.9
    else:
        i0, i1, d, i = map(int, rest)
        G = f = 1
        rhoF = S = passing = outside = 0
        c0 = cost(nu(i))
        A, K1 = c0 / nu(i), (nstar / nu(i) + 2) * c0
        need(rounds=i0 >= -1 and d >= 1)
        if i0 >= 0:
            runs, done, c0 = [nu(j) for j in range(i1, i, d) if nu(j) < nu(i)], nu(i0), cost(1)
            S = max(0, c0 - A) * sqrt(done - 1)
            K1 += done * c0 + sum(map(cost, runs))
            for a, b in zip([1] + runs, runs + [nu(i)]):
                S += max(0, cost(b) - A * a) / (2 * sqrt(done))
                done += b

        def flat(v):
            return sqrt(v) * S

    need(A=A > 0, cost=kappa * (rhoF + G * K1 + K2) <= 2**-9)

    def K(v, a):
        return (
            (1 - a) * (c0 + rhoF / G)
            + A * (v + 22.5 * beta + 2**-9) / (1.984 * tau)
            + flat(v)
            + (beta + 2**-14 + 2**-10 * tau) * S
            + (2**-30 + 2**-22 * beta) * tau * (K1 + K2)
        )

    return lambda v, a: tau + 0.7 * kappa / pi * f * (K(max(v, 0), a) + passing) + outside


def ratio(row, case, lo, hi, i, steps):  # the recursion over all hybrid steps
    lA, lB, m = map(int, row[3:6])
    lgd, lgF, lgZ = map(float, row[9:12])
    slots = lB * (L - 1)
    *groups, key = steps
    need(
        index=0 <= i <= slots,
        counts=sum(int(g[1]) for g in groups) == i,
        kinds=all(g[0] == 'S' and int(g[1]) > 0 for g in groups) and key[0] in ('K', 'B'),
    )
    total, j = 2 ** (lgZ + hi) * (1 + 2**-28) * (binom(slots + lB, i + lB) / (binom(slots, i) << m)), i
    for _, count, M, *rest in groups:
        need(free_slots=int(M) <= slots - (j - 1))  # the first step of a group has the greatest number
        Gamma, end = step(row, case, hi, 'S', M, *rest), j - int(count)
        while j > end:
            if (i - j) % 256 == 0:
                argument = total
            x = min(j - end, 256 - (i - j) % 256)
            total += x * Gamma(1 - argument**2, -1)
            j -= x
    Gamma = step(row, case, hi, key[0], 1, *key[1:])
    total += 2**-350
    for _ in range(lA):
        a = min(total, 1)
        total += Gamma(1 - a * a, a) + 0.0112 * Gamma(1, -1)
    need(at_most_one=total <= 1)  # the numbers increase, so the last is the greatest
    return (total + 2.01 * 2 ** (lgF - lgd + hi) + 2 ** (hi - 80) + 2**-188) / min(1 / 2, 2 ** (lo / 2))


def main():
    rows, out = [], []
    for kind, *x in map(str.split, Path(__file__).with_name('choices.txt').read_text().splitlines()):
        if kind == 'FAILED':
            sys.exit('the first program found no parameters')
        if kind == 'C':
            rows.append((x[1:], []))
        elif kind == 'I':
            rows[-1][1].append((x, []))
        elif kind != 'R':
            rows[-1][1][-1][1].append([kind, *x])
    if not rows or not all(x for _, x in rows):
        sys.exit('nothing to check')
    for number, (row, intervals) in enumerate(rows):
        reached = {0: 0, 1: 0}
        for x, steps in intervals:
            failed.clear()
            used.clear()
            case, lo, hi = int(x[0]), float(x[1]), float(x[2])
            value = ratio(row, case, lo, hi, int(x[3]), steps)
            need(ratio=value <= 1, adjacent=lo < hi == reached[case])
            reached[case] = lo
            if x is intervals[-1][0]:
                need(cover=max(reached.values()) <= 60 - float(row[6]))
            out.append(
                f"{'FAIL' if failed else 'PASS'} {number} {' '.join(x[:3])} {value:.4f} {floor(min(used) * 1e4) / 1e4:.4f}\n"
            )
            if failed:
                print(out[-1].strip(), *sorted(set(failed)), file=sys.stderr)
    print(''.join(out), end='')
    return any(x.startswith('FAIL') for x in out)


if __name__ == '__main__':
    sys.exit(int(main()))
