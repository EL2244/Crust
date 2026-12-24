"""Prints Table 1 of the paper: TBPE layers, n = 128, many users and p = q.

An entry is log2 of the largest q for which a bound on the advantage is at most
1/2, rounded down to one decimal. A further independent round never increases
the advantage, so the entry for r rounds is the best one for at most r rounds.
A bound is taken to be 1 where its hypotheses fail.
"""
from math import floor, sqrt

n = 128
N = 2.0**n


def tbpe(w):
    """Cogliati and Lee's two universality parameters. Our delta is the larger."""
    return w / (N - w), (w + 1) / (N - w)


def ours(r, w, q, p):
    """Theorem 1.1."""
    eps = w * (p + w * q) * max(tbpe(w))
    if (r + 1) ** 2 * w * eps > 1 / 4:
        return 1
    return 64 * r * q * (4 * eps) ** r


def two_rounds(r, w, q, p):
    """Cogliati and Lee, ePrint 2018/488, Theorem 1."""
    d, d1 = tbpe(w)
    if r != 2 or w * p + 3 * w * w * q >= N / 2:
        return 1
    return (w * w * q * (d1 * p + (d + d1) * w * q) * (3 * d1 * p + (3 * d + 5 * d1) * w * q)
            + q * q * 2.0 ** (-w * n)
            + q * ((2 * w * p + 8 * w * w * q) / N) ** 2)


def cut_in_the_middle(r, w, q, p):
    """Cogliati and Lee, Theorem 2."""
    d, d1 = tbpe(w)
    if r % 2:
        return 1
    return 4 * sqrt(q) * (2 * w * p * d1 + 2 * w * w * q * (d1 + d) + w * w * d) ** (r / 4)


def threshold(bound, r, w):
    low, high = 0, n
    for _ in range(50):
        middle = (low + high) / 2
        if bound(r, w, 2**middle, 2**middle) <= 1 / 2:
            low = middle
        else:
            high = middle
    return low


def best(bounds, rounds, w):
    return max(threshold(bound, r, w) for bound in bounds for r in range(1, rounds + 1))


if __name__ == "__main__":
    new, earlier = [ours], [two_rounds, cut_in_the_middle]
    columns = [2, 3, 4, 5, 6, 8, 10]
    print("rounds    " + "".join(f"{r:7}" for r in columns))
    for w in (4, 256):
        print(f"w = {w}")
        for label, bounds in [("ours", new), ("earlier", earlier)]:
            row = [floor(10 * best(bounds, r, w)) / 10 for r in columns]
            print(f"  {label:8}" + "".join(f"{x:7.1f}" for x in row))
        overtaken = next(r for r in range(3, 40) if best(earlier, r, w) > best(new, r, w))
        print(f"  the earlier bound is ahead again from {overtaken} rounds")
