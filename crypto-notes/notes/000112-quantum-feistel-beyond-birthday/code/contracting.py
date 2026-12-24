"""Evaluates the proof's bound on the advantage for the contracting networks of Table 1.

The bound is  m * Pr[a subnetwork lacks the peeling property] + Lambda_D.
All sizes and probabilities are held as logarithms to base 2.
"""
from math import ceil, e, inf, log2 as lg

G, C = 4.5, 1  # the parameters g and c of the theorem on contracting networks


def parameters(k):
    """Windows p, subnetworks m, and peeling rounds l in each subnetwork."""
    p = 2 + ceil((4 + C) / (G - 2))
    m = ceil((k + 1 + G + C) * (k - 1 + 2 * G) / G**2)
    return p, m, 2 * (k - 1) * p


def add(logs):
    top = max(logs)
    return top if top == inf else top + lg(sum(2 ** (x - top) for x in logs))


def series(rate, first, lg_last):
    """Bounds a sum over first <= t <= 2^lg_last, or gives inf if its terms do not decay.

    For 2^x <= t <= 2^y, the term for t must be at most 2^(t * rate(x, y)).
    Terms with t < 64 are added one by one. The rest of the range is halved
    until each piece is negligible.
    """
    def piece(x, y):
        if rate(y, y) >= 0:
            return inf
        r = rate(x, y)
        bound = y + r * 2 ** min(x, 100) if r < 0 else inf
        if bound < -2000 or y - x < 1e-6:
            return bound
        return add([piece(x, (x + y) / 2), piece((x + y) / 2, y)])

    return add([t * rate(lg(t), lg(t)) for t in range(first, 64)] + [piece(6, lg_last)])


def advantage(k, b):
    p, m, l = parameters(k)
    lg_N, lg_B, lg_D = k * b, (k - 1) * b, (k - 1 - G) * b

    def peeling_rate(x, y):
        # The bracket in the union bound of the peeling lemma, with lg v in [x, y].
        return lg(e * k) + lg_N + b - x + (p - 1) * (lg(44 * k**3) + y + 2 * b - lg_B)

    def degree_rate(x, y):
        # The bounds for large and small s in the lemma on one subnetwork, with
        # s = share * t. The first falls with s and the second rises, so the
        # smaller of the two is greatest where they cross, or at s = t/(k+1).
        def large(share):
            return share * (lg(e * (l + k) / share) + y - lg_B)

        def small(share):
            return 1 + (1 - share) * y - (1 - 2 * share) * lg_B

        assert lg((l + k) * (k + 1)) + y < lg_B  # so that large() does fall
        lo, hi = 1 / (k + 1), 1
        for _ in range(50):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if small(mid) < large(mid) else (lo, mid)
        values_of_s = y / 2 ** min(x, 100)
        squared_norm = lg(4 * k) + values_of_s + large(lo)
        return lg(e) + 2 * lg_N - x + m * squared_norm

    failure = lg(2 * p) + series(peeling_rate, 1, lg_D - 1)
    if failure > -1:
        return inf
    lambda_squared = 2 * m + series(degree_rate, 2, lg_D)
    return add([lg(m) + failure, lambda_squared / 2])


if __name__ == "__main__":
    print("words  word bits  block bits  rounds  lg queries  lg advantage  with one bit less")
    for k, b in [(9, 48), (11, 80), (22, 230)]:
        p, m, l = parameters(k)
        print(f"{k:5} {b:10} {k * b:11} {m * (l + k):7} {(k - 1 - G) * b - 1:11.0f}"
              f" {advantage(k, b):13.1f} {advantage(k, b - 1):18.1f}")
