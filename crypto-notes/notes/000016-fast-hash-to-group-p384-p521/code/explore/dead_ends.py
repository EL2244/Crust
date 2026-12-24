"""What does not work (writeup/design-space.md): facts on the curves, small tests."""
import math
import random
from collections import Counter

from curves import P384, P521, distance, is_prime, law, small_curves

for E in (P384, P521):
    p, disc = E.p, E.tau**2 - 4 * E.p
    print(E.name)
    print("  p mod 7, 9, 16, 24:", p % 7, p % 9, p % 16, p % 24, " tau mod 3:", E.tau % 3)
    primes = [l for l in range(3, 60) if is_prime(l)]
    print("  primes below 14 with unique roots:", [l for l in primes if l < 14 and (p - 1) % l])
    print("  rational isogenies below 60, two of degree:", [l for l in primes if pow(disc, (l - 1) // 2, l) == 1])
    single = [l for l in primes if disc % l == 0]
    assert all(disc % (l * l) for l in single)         # Frobenius is not a scalar on E[l]
    print("  one of degree:", single)
    # No curve of the isogeny class has an endomorphism ring of small discriminant.
    assert not any(disc % D == 0 and math.isqrt(disc // D) ** 2 == disc // D for D in range(-1, -1001, -1))
    print("  tau^2 - 4p is not D f^2 for |D| <= 1000")

print("x -> x^2 - 2, iterated n - 2 times, p = 2^n - 1")
for n in (7, 13, 17):
    p = 2**n - 1
    square = {x * x % p for x in range(1, p)}
    cases = Counter()
    for x in range(p):
        if x in (2, p - 2):
            continue
        y = x
        for _ in range(n - 2):
            y = (y * y - 2) % p
        plus, minus = (2 + x) % p in square, (2 - x) % p in square
        if plus != minus:
            assert (y * y - (2 + x if plus else 2 - x)) % p == 0
        else:
            assert y in ((2, p - 2) if plus else (0,))
        cases[plus + minus] += 1
    print(f"  n = {n}: a root for {cases[1]} of {p - 2} inputs")

print("total branch plus [k]G, 0 <= k < L: distance times sqrt(L)")
for E in small_curves([20011], random.Random(1)):
    logs, N = E.logs(), E.N
    counts = [0] * N
    for P, c in law(E.total, range(E.p)).items():
        counts[logs[P]] = c
    for L in (4, 16, 64, 256):
        window, sums = sum(counts[-k] for k in range(L)), {}
        for i in range(N):
            sums[i] = window
            window += counts[(i + 1) % N] - counts[(i + 1 - L) % N]
        scaled = distance(sums, N) * L**0.5
        assert 0.2 < scaled < 0.35
        print(f"  L = {L}: {scaled:.2f}")
