"""Verifies the parameter sets in data/ranges.json (Section 14 of the paper).

Every condition is tested in integer or rational arithmetic. Floating-point
numbers occur only in the printed summary.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import ceil, floor, gcd, isqrt, log2

from parameters import (Parameters, first_difference, interval, large_parameters, load, member,
                        message_bound, nodes, size_bound, transcript_bits)

PHI = Fraction(2, 3)
LG_E_ABOVE = Fraction("1.4427")
TWO = Fraction(2)
LENGTH_FACTOR = Fraction("1.0001")

# The constants c and Lambda of the monotone rules.
CONSTANTS = {rule["row"]: (Fraction(rule["c_millionths"], 10 ** 6), rule["Lambda"])
             for rule in load("../../monotone/constants.json")}

# The circuit lower bounds of Theorem 7.5: lg N_0 and C.
LOWER_BOUNDS = [(44, "4.7"), (48, "4.83"), (56, "4.94"), (65, "5"), (85, "5.06")]


def require(condition, name):
    if not condition:
        raise SystemExit("FAILED: " + name)


def round_up(x):
    return Fraction(ceil(x * 2 ** 120), 2 ** 120)


def round_down(x):
    return -round_up(-x)


def sqrt_above(x):
    return Fraction(isqrt(floor(x * 4 ** 120)) + 1, 2 ** 120)


@lru_cache(None)
def exp_below(x):
    """A lower bound for exp(x), where x >= 0."""
    total, term = 0, 2 ** 120
    for k in range(1, 100):
        total, term = total + term, term * x.numerator // (k * x.denominator)
    return Fraction(total, 2 ** 120)


@lru_cache(None)
def tail(sign, nu, x, theta):
    """An upper bound for tail^+ if sign = 1 and for tail^- if sign = -1."""
    scale = nu.denominator * x.denominator
    nu, x = int(nu * scale), int(x * scale)
    previous, current, norm, total = 0, 1, 1, 1  # current = scale^h Psi_h(x)
    for h in range(theta // 2):
        previous, current = current, (nu + h * scale - x) * current - h * nu * scale * previous
        if (-sign) ** (h + 1) * current <= 0:
            return 1
        norm *= (h + 1) * nu * scale
        total += current ** 2 // norm
    return round_up(Fraction(1, total))


@lru_cache(None)
def lg_M_above(r, lam, k0, chi):
    """An upper bound for lg M(k0, chi). Terms are scaled so that the first is 'one'."""
    power = isqrt(isqrt(isqrt(2 ** floor(8 * chi))))  # at most 2^chi
    positions, one = 2 ** r - k0, 2 ** 4096
    total, term, k = 0, one, 0
    # When the loop ends, each further term is at most half of the one before it.
    while (positions - k) * 2 ** (lam + 1) > (k + 1) * power:
        total += term
        growth = 2 ** lam if (k0 + k).bit_count() > 2 else 1
        term = term * (positions - k) * growth // ((k + 1) * power) + 1
        k += 1
    total += 2 * term
    lg_first_term = lam * sum(i.bit_count() > 2 for i in range(k0))
    return lg_first_term + LG_E_ABOVE * round_up(Fraction(total, one) - 1)


def windows(p, stage, groups):
    return ceil(Fraction(groups * stage.buckets_per_group, stage.mu * 2 ** p.kappa))


def is_complete_prefix_code(words):
    return (len(words) >= 2 and set("".join(words)) == {"0", "1"}
            and not any(x.startswith(y) for x, y in permutations(words, 2))
            and sum(TWO ** -len(y) for y in words) == 1)


def check_valid(p, groups):
    """Validity, apart from the base code and the fields (see check_algebra.py)."""
    require(is_complete_prefix_code(p.classes), "classes")
    require(all(len(x) >= len(y) for x, y in zip(p.classes, p.classes[1:])), "order of the classes")
    require(all(is_complete_prefix_code(p.labels[y]) for y in p.classes), "labels")
    require(0 <= p.g < p.r and min(p.c0, p.W, p.kappa, p.k1) >= 0 and p.d0 >= 1, "signs")
    require(p.theta >= 2 and p.theta % 2 == 0 and p.key_bits == 128, "theta and key length")
    require(2 ** p.e_max * groups <= 2 ** p.W, "number of buckets")
    for s in p.stages:
        d = ceil(Fraction(p.lam * 2 ** p.kappa * windows(p, s, groups), s.m))
        require(len(s.label) <= 2, "length of a label")
        require(min(s.mu, s.f, s.m, s.v, Fraction(s.chi), Fraction(s.nu)) > 0, "signs in a stage")
        require(s.w >= max(s.mask_bits, p.W - s.e), "field of the sampler")
        require(s.C >= 3 and d * gcd(2 * s.C // 3, s.m) <= 2 * s.C // 3, "condenser")
        require(s.v + s.output_bits <= s.f * s.m and 0 <= s.eta <= s.m, "hash function")


def advantage(p, groups):
    """An upper bound for eps + 2 eps^id."""
    total = TWO ** -45
    for s in p.stages:
        chi, nu = Fraction(s.chi), Fraction(s.nu)
        overflow = 0
        if s.mu > 1:
            mean = ceil(s.mu * TWO ** (p.kappa - s.e - len(s.label)))
            overflow = windows(p, s, groups) * tail(1, mean, 2 ** p.kappa + 1, p.theta)
        lg_iota = -45 if s is p.stages[-1] else -4
        T = s.f * s.m - s.v + (ceil(Fraction(s.output_bits, s.v)) - 1).bit_length() - 2 - lg_iota
        error = sum(TWO ** -k * tail(-1, nu, (T + k) / chi, p.theta) for k in range(1, 61))
        error += TWO ** -60  # the terms with k > 60
        error += overflow + s.C * (s.f - 1) * TWO ** -s.eta + TWO ** -59
        error += 84 * s.C * TWO ** (T + (s.f - 1) * s.eta - s.f * s.m)
        total += round_up(error + overflow + TWO ** -49)
    return Fraction(17, 16) * total + 2 * TWO ** (p.e_max - p.W - p.k1 - 1) * p.a * groups


def excluded(p, stage, groups):
    """delta_j and an upper bound for Delta_j."""
    mean = 2 ** stage.index // 2
    squares = (0, 1, 2, 12)[stage.index] * 4 ** stage.e * stage.buckets_per_group
    for s in p.stages:
        if s.word in stage.earlier_classes:
            shared = first_difference(s.word, stage.word)
            mean += TWO ** (2 * (shared - s.e) - len(s.label))
            squares += 4 ** shared * s.buckets_per_group
    return mean * TWO ** -p.a, 2 ** p.g * p.row_bits * sqrt_above(18 * squares * groups)


def entropies(p, groups):
    """Upper bounds for the least possible E_j / q."""
    q = groups * p.group_bits
    upsilon = Fraction(load("blocks.json")[str(p.r)].get("upsilon", 0))
    sampled = [(Fraction(groups * s.buckets_per_group, s.mu) + 2 ** p.kappa) * p.row_bits
               for s in p.stages]
    result = []
    for s, sampled_next in zip(p.stages, sampled[1:] + [0]):
        chi, nu = Fraction(s.chi), Fraction(s.nu)
        delta, Delta = excluded(p, s, groups)
        lg_M = lg_M_above(p.r, p.lam, min(2 ** p.r, 2 ** s.index // 2 * 2 ** p.g), chi)
        H = nu * chi * 2 ** (s.mask_bits - p.c0) + q // p.row_bits * lg_M
        H += upsilon * q / p.code.b + 120
        E = H + p.first_seed_bits + 52 + Delta + sampled_next + delta * q / 2
        result.append(round_up(E / q))
    return result


def check_criterion(p, data, groups, lg_S_above):
    """The security criterion (Theorem 13.4). All lengths and numbers of gates are divided by q."""
    q = groups * p.group_bits
    c, Lambda = CONSTANTS[data["row"]]
    Lambda = Fraction(Lambda, q)
    S0, S1 = Fraction(data["S0"]), Fraction(data["S1"])
    vartheta = [0] + [Fraction(x) for x in data["vartheta"]]
    alphas = [Fraction(1, x) for x in data["inverse_alpha"]]
    betas = [Fraction(x, 10) for x in data["ten_beta"]]
    deltas = [excluded(p, s, groups)[0] for s in p.stages]
    E = entropies(p, groups)
    K, Q = len(p.stages), len(vartheta) - 1
    require(Q >= 1 and all(x < y for x, y in zip(vartheta, vartheta[1:])), "vartheta")
    require(len(alphas) == len(betas) == K and min(betas) >= 0, "beta")
    require(c <= Fraction("0.13") and all(0 < alpha <= c / 6 for alpha in alphas), "c and alpha")
    require(max(deltas) <= Fraction(1, 20) and max(E) <= Fraction(1, 2), "delta and E")
    require(2 <= S0 <= 6 and p.first_seed_bits < q, "number of gates")
    require((E[-1] - deltas[-1] / 2) / (1 - 4 * deltas[-1]) <= S1 <= Fraction(1, 20), "S^+ - S")

    S_plus = S0 + S1 + Fraction(2, q)
    inputs = 1 + Fraction(p.first_seed_bits, q)
    variance = Lambda * (3 * S_plus + 17 * inputs + Fraction(3, q)) / 6
    factor = min(Fraction(1, 4), 2 / exp_below(1 + vartheta[Q] ** 2 / (2 * variance)))
    Theta_0 = variance / vartheta[Q] * factor
    Theta_0 = round_up(Theta_0 + max(deltas) / 2 * sqrt_above(6 * Lambda * inputs))
    Theta_0 += Q * sum(round_up(Lambda / alpha / exp_below(1 + beta))
                       for alpha, beta in zip(alphas, betas))
    Xi, y_0 = {}, []
    for k in range(1, Q + 1):
        y_next, y = 0, 0  # y_{j+1} and y_j
        for j in range(K, 0, -1):
            alpha, beta, E_j = alphas[j - 1], betas[j - 1], E[j - 1]
            gamma, phi = 4 * c / 3 - 15 * alpha / 4, PHI + 9 * alpha / 4
            Theta = Theta_0 + Lambda * beta / (2 * alpha) + Fraction(lg_S_above, q)
            Theta += vartheta[k] if (K - j) % 2 else -vartheta[k - 1]
            Xi[j, k] = 1 - 2 * c * (S_plus - 1) + gamma * S1 - Theta - Fraction(lg_S_above + 2, q)
            require(2 * E_j <= Xi[j, k] + gamma * min(y_next, S0), "empty interval")
            y_next, y = y, round_down(y + (Xi[j, k] + gamma * y - 2 * E_j) / phi)
            require(y >= y_next, "monotone y")
        y_0.append(y)
    needed = S0 + Fraction(1, q) + Fraction("0.26") * inputs
    require(min(y_0) >= needed, "y_0")
    return Theta_0, Xi[K, 1], min(y_0), needed


def check_range(p, data):
    low, high = interval(data)
    rho, S0 = Fraction(data["rho"]), Fraction(data["S0"])

    # Sizes. Quantities divided by q are largest at the fewest groups.
    intercept = size_bound(p, 0)
    fewest = floor((low - intercept) / (size_bound(p, 1) - intercept))
    most = high // (4 * p.group_bits)
    q = fewest * p.group_bits
    require(fewest >= 1 and 4 * transcript_bits(p, fewest) <= low, "smallest member")
    require(rho * size_bound(p, fewest + 1) <= S0 * q, "gap")
    require(transcript_bits(p, fewest + 1) <= LENGTH_FACTOR * q, "length of the transcript")

    # Validity and the advantage are hardest to satisfy at the most groups.
    check_valid(p, most)
    error = advantage(p, most)
    require(error <= TWO ** -40, "advantage")

    criterion = check_criterion(p, data, fewest, (2 * high).bit_length())
    size, length = size_bound(p, fewest + 1), transcript_bits(p, fewest + 1)
    print("%4d %4d  %.4f %2d %3d  %.5f  %.5f  %.6f  %.6f %8.3f  %.3f  %.3f  %.4f  %.4f" % (
        *data["lg_range"], rho, len(p.stages), message_bound(p), size / q, S0, *criterion,
        log2(error), length / size, rho * size / (size + length)))


def describe_member(log_n, rho):
    n = 2 ** log_n
    p, groups = member(n)
    q = groups * p.group_bits
    alice, bob = nodes(p, groups)
    K = len(p.stages)
    print("n = 2^%d: %d groups, q = %d, first seed %d bits, transcript %d bits, %d messages" % (
        log_n, groups, q, p.first_seed_bits, transcript_bits(p, groups), message_bound(p)))
    print("  Alice %d nodes (%.5f q), Bob %d nodes (%.5f q), K times Bob = %.3f n" % (
        alice, alice / q, bob, bob / q, K * bob / n))
    print("  %.2f terabytes; rho n is at least %.3f times the number of gates of either party" % (
        transcript_bits(p, groups) / 8e12, floor(1000 * rho * n / max(alice - q, bob)) / 1000))
    routed = sum(len(y) * TWO ** -len(y) for y in p.classes) + sum(TWO ** -s.e for s in p.stages)
    print("  main terms of the size %.5f q, longest seed %d bits" % (
        1 + 2 * (p.code.gates + 2 * routed) / p.code.b,
        max(p.first_seed_bits, *(s.output_bits for s in p.stages))))
    print("  E_j / q:", *("%.5f" % E for E in entropies(p, groups)))


def main():
    print("msg = messages; the last column is the gap if the transcript is added to the size")
    print("lg n from, to  rho  K msg  size/q   S0       Theta_0/q Xi_K1/q     y_0/q  needed"
          " lg adv  len/size gap")
    ranges = load("ranges.json")
    end, rho = 2 ** 43, 1
    for data in ranges:
        require(interval(data)[0] == end and Fraction(data["rho"]) >= rho, "consecutive ranges")
        end, rho = interval(data)[1], Fraction(data["rho"])
        check_range(Parameters(data), data)
        for log_start, constant in LOWER_BOUNDS:
            if end > 4 * 2 ** log_start:
                require(Fraction(constant) * LENGTH_FACTOR <= Fraction(data["S0"]), "lower bound")
    require(end == 2 ** 256 and rho <= Fraction("1.254"), "last range")

    print("Examples of the sizes from 2^256 on, which the paper treats by hand:")
    for log_n in (256, 257, 274, 1000):
        check_range(large_parameters(log_n),
                    {"lg_range": [log_n, log_n + 1], "rho": "1.254", "S0": "5.064",
                     "S1": "0.000002", "row": 5, "vartheta": ["0.000001"],
                     "inverse_alpha": [1000] * 64, "ten_beta": [0] * 64})
    for data in ranges:
        if data["lg_range"][0] in (43, 50):
            describe_member(data["lg_range"][0], Fraction(data["rho"]))
    print("All conditions hold.")


if __name__ == "__main__":
    main()
