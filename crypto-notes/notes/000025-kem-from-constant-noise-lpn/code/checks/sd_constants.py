"""Constants of the reduction from syndrome decoding.

For every J, the parameter nu_J of the search lemma is found in double precision.
Its condition, varrho and the sequence c_J are then checked in decimal floating-point
arithmetic with 40 digits, and the probabilities and costs at the end in double precision.
"""
import math
from decimal import Decimal as Dec, getcontext
from math import comb, log2

getcontext().prec = 40
ROWS, GROUP, L, CELLS, PHI = 1368000, 321, 20736, 352, 272
THETA, WIN, MISS, GRID = "0.87", "0.965", "0.4985", 10000


def condition(nu, t, omega, eta, num, exp, ln):
    """Returns whether the hypothesis of the search lemma holds, and beta and C."""
    theta, win = num(THETA), num(WIN)
    F = 12 - 2 * ln(t)
    C = F + PHI + 1
    delta = exp(-(F + ln(theta)) / 2)
    beta = 2 * nu * (1 - nu)
    Gamma = exp(beta * C)
    a = 1 - (1 - win) * Gamma
    worst = max((1 - omega * t - t * a * (1 - z)) * exp(-nu * ln(z)) for z in (theta * eta - num("1e-9"), theta))
    return a > 0 and worst + (delta + omega * t) * Gamma <= 1 - t * num("1e-7"), beta, C


def sinhc(z):
    return (z.exp() - (-z).exp()) / (2 * z)


def step(J):
    """Returns t_J, omega_J, eta_J, nu_J / t_J, Lambda_J and varrho."""
    inside = ROWS - GROUP - J
    t = Dec(GROUP * J * comb(inside, 27)) / comb(ROWS, 29)
    zeta = Dec("26.5") / (inside - 26)
    omega = sinhc(GROUP * zeta) * sinhc(J * zeta) - 1
    eta = 1 - Dec("0.051") / Dec(J).sqrt()
    low, high = 0, GRID
    while high - low > 1:
        mid = (low + high) // 2
        if condition(mid * float(t) / GRID, float(t), float(omega), float(eta), float, math.exp, math.log)[0]:
            low = mid
        else:
            high = mid
    while True:
        assert low > 0
        holds, beta, C = condition(low * t / GRID, t, omega, eta, Dec, Dec.exp, Dec.ln)
        if holds:
            break
        low -= 1
    theta, win = Dec(THETA), Dec(WIN)
    delta = t * Dec(-6).exp() / theta.sqrt()
    varrho = (delta / t + omega + (1 - theta * eta + Dec("1e-9") + delta) * (1 - win)) / ((1 - theta) * win)
    return t, omega, eta, low / GRID, math.ceil(C - Dec(MISS).ln() / beta), varrho


steps = {J: step(J) for J in range(1, L + 1)}
shown = (1, 10, 100, 1000, 10000, L)
for J in shown:
    t, omega, eta, s, Lam, _ = steps[J]
    print(f"J {J}: 1/t {1 / t:.1f}, omega {omega:.6f}, eta {eta:.5f}, nu/t {s:.4f}, Lambda {Lam}")
varrho = max(v[5] for v in steps.values())
print(f"largest varrho {varrho:.4f}; eight attempts lost {(varrho / (1 + varrho)) ** 8:.2e};",
      f"least Lambda {min(v[4] for v in steps.values())};",
      f"sum of the roots of Lambda {sum(math.sqrt(v[4]) for v in steps.values()):.0f}")

# The thresholds c_J, from c_L = 0.2501 down to c_0.
runs, c, values = Dec("0.97") * 2 ** Dec("39.7"), Dec("0.2501"), []
for J in range(L, 0, -1):
    I = steps[J][4] / runs
    new = I.sqrt() + (c * c + I).sqrt()
    assert (1 - new * new) / (1 - c * c) >= steps[J][2], J
    c = new
    if J in shown:
        values.append(f"c_{J - 1} {c:.5f}")
print(", ".join(values))
assert c < Dec("0.966")

# The probability that an attempt succeeds.
least, most = ROWS - GROUP - L, ROWS - GROUP - 1
small, large = least // CELLS, -(-most // CELLS)
patterns = sum(comb(CELLS, 27 - 2 * i) for i in range(4))
pairs = math.prod(comb(27 - 2 * i, 2) for i in range(4)) / 24 * (least / CELLS / (least - 7)) ** 4
read = 2 ** (134 / 5) * math.exp(-PHI / 12)
pair = 340 * 339 / 170 ** 2 * (1 - 338 / (small - 2))
cover = 24 * log2(170 / large) + 3 * log2(3.63 / CELLS)
print(f"cells of {small} to {large} rows; patterns 2^{log2(patterns):.3f}")
print(f"four pairs {pairs:.5f}; reading {read:.5f}; factor for a pair {pair:.4f}; cover 2^{cover:.3f};",
      f"no cover {math.exp(-2 ** (131 - 128.2)):.5f}; quadruples 2^{log2(L * large ** 3):.2f}")

# The cost of the solver.
entries = L * large + large ** 2
iteration = 4200 ** 2 * 8500 + 33000 * 4200 * 240 + 2 ** 26.6 * 29 * 650
run = [32 * 4100 * ROWS, (30 * 2 ** 16 + 2 ** 9) * 8200, 2e9, 3e9, 4000 * ROWS]
print(f"list entries 2^{log2(entries):.2f}; one iteration 2^{log2(iteration):.2f};",
      "one input", [round(v / 1e9, 2) for v in run], f"= 2^{log2(sum(run)):.3f}")
heads = 1.01 * 0.966 ** 2 * 0.97 + 2 ** (24 - 39.7)
print(f"heads / 2^kappa {heads:.4f}; shares of 2^(143 + kappa): patterns {8 * 0.93 * 2 ** (133.81 - 143):.4f},",
      f"iterations {2 ** (3 + 131 + 41 - 182.7):.4f}; one instance {2 ** ((144.7 - 168) / 2):.5f}")
assert varrho < Dec("0.29") and log2(patterns) < 133.81 and pairs < 0.0152 and read < 0.0168
assert pair >= 3.63 and cover > -128.2 and heads < 0.93
assert log2(entries) < 26.6 and log2(iteration) < 41 and log2(sum(run)) < 37.6
