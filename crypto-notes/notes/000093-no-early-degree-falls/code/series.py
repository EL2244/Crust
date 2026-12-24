"""The comparisons of Sections 1 and 8 and Appendix A: what the Hilbert series predicts, beside what is proved."""
from math import comb, log2


def up_to(n, d):
    """The number of monomials of degree at most d in n Boolean variables."""
    return sum(comb(n, i) for i in range(d + 1))


def quadratic_coefficient(n, M, d):
    """The coefficient of z^d in (1+z)^n / (1+z^2)^M."""
    return sum((-1) ** i * comb(M + i - 1, i) * comb(n, d - 2 * i) for i in range(d // 2 + 1))


def bilinear_coefficient(m, n, M, a, b):
    """The coefficient of x^a y^b in (1+x)^m (1+y)^n / (1+xy)^M."""
    return sum((-1) ** i * comb(M + i - 1, i) * comb(m, a - i) * comb(n, b - i) for i in range(min(a, b) + 1))


def predicted_falls(M, K, r):
    """For one kernel vector with w coordinates guessed: lg of the cost, w, and a bidegree where the series turns negative."""
    for w in range(r - 1):
        for a in range(1, 40):
            b = next((b for b in range(1, min(r - w, 40) + 1) if bilinear_coefficient(K, r - w, M, a, b) < 0), None)
            if b:
                yield w + 2 * log2(up_to(K, a) * up_to(r - w, b)), w, a, b
            if b == 1:
                break


def independent(m, n, M, a, b):
    """The number of independent monomials up to bidegree (a, b), if the forms are regular up to there."""
    return sum(bilinear_coefficient(m, n, M, i, j) for i in range(a + 1) for j in range(b + 1))


def example_size(m, n, a, b):
    """A number N - w of forms for which the construction from a curve is regular up to (a, b)."""
    best = 0
    for kx in range(3, n // a + 1, 2):
        balanced = kx * (m - a) // (n - b - kx * a + kx * b) if n - b - kx * a > 0 else 0
        for ky in range(max(3, (balanced - 2) | 1), balanced + 3, 2):
            N = min(kx * (m - a - ky * b), ky * (n - b - kx * a))
            w = -(-N // min(kx, ky)) + kx * a + ky * b
            best = max(best, N - w)
    return best


def proved_regular(n, M, D, bits=64):
    """Whether the proof shows that M random quadratic forms are regular up to D, except with probability 2^-bits."""
    half = n // 2
    spare = M + up_to(n, D).bit_length() + bits
    # Random bilinear forms fail in each of the D - 1 bidegrees with probability below 1/D, so one list passes them all.
    return all(example_size(half, half, a, D - a) >= spare + (D * up_to(half, a) * up_to(half, D - a)).bit_length()
               for a in range(1, D // 2 + 1))


def last(holds):
    D = 1
    while holds(D + 1):
        D += 1
    return D


if __name__ == "__main__":
    print("Quadratic systems: n, M, n^2/8M, last degree that the series allows, degree proved")
    for n, M in [(10**3, 10**4), (10**4, 3 * 10**5)]:
        print(n, M, round(n * n / (8 * M), 1),
              last(lambda D: quadratic_coefficient(n, M, D) >= 0), last(lambda D: proved_regular(n, M, D)))
    M, K, r = 9764, 1176, 284
    cost, w, a, b = min(predicted_falls(M, K, r))
    print("MinRank: the cheapest fall is predicted at cost 2^%.1f, with %d variables guessed, in bidegree (%d, %d)" % (cost, w, a, b))
    print("Up to bidegree (%d, %d), one monomial in %.0f is independent"
          % (a, b - 1, up_to(K, a) * up_to(r, b - 1) / independent(K, r, M, a, b - 1)))
    print("On a space where eight rows vanish: cost 2^%.1f, with %d variables guessed, in bidegree (%d, %d)"
          % min(predicted_falls(M - 8, K, r - 8)))
    M, K, r = 9, 13, 8
    print("The experiment of Appendix A: for one kernel vector, the series allows regularity up to total degree %d"
          % last(lambda D: all(bilinear_coefficient(K, r, M, a, D - a) >= 0 for a in range(D + 1))))
