"""Compute the coordinates of the paper's two plots and compare them with ../tex.

Both plots show curves in the (gamma, c) plane. A curve is the set where one
of the paper's conditions holds with equality. Each printed line is a list of
TikZ coordinates, and the program fails if the TeX source lacks that list.
"""

from math import cos, pi
from pathlib import Path

TEX = Path(__file__).resolve().parent.parent / "tex"


def root(f, lo, hi):
    """The root of f in [lo, hi] by bisection; f must change sign there."""
    assert f(lo) * f(hi) < 0
    for _ in range(100):
        mid = (lo + hi) / 2
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def steps(lo, hi, count):
    """count equally spaced values from lo to hi."""
    return [lo + (hi - lo) * i / (count - 1) for i in range(count)]


def goal(c):
    """The value of gamma that gives a contradiction."""
    return c - 1 / c


# The conditions, each as a polynomial in gamma that vanishes on its curve.

def step_by_step(gamma, c):
    return 1 - (c - 1) * gamma


def with_speedup(gamma, c):
    return gamma**2 - (2 * c - 1) * gamma + c


def p(gamma, c):
    return gamma**2 - (c**2 - 1) * gamma + c * (c - 1)


def p1(gamma, c):
    d = c - 1
    return gamma**2 + (1 - d) * gamma - c * d**2


def curve(condition, gammas):
    """The points (gamma, c) of a curve above the given values of gamma."""
    return [(g, root(lambda c: condition(g, c), 1.5, 2.5)) for g in gammas]


def meets_goal(condition):
    """The point (gamma, c) where a curve reaches the goal."""
    c = root(lambda c: condition(goal(c), c), 1.7, 2)
    return goal(c), c


# The exponents. c0 and c_speedup are where the first two curves reach the
# goal, c1 is where p first has a real root, and c_star is the root of chi*.
gamma0, c0 = meets_goal(step_by_step)
gamma_speedup, c_speedup = meets_goal(with_speedup)
c1 = root(lambda c: (c**2 - 1) ** 2 - 4 * c * (c - 1), 1.7, 2)
gamma1 = (c1**2 - 1) / 2
c_star = root(lambda c: c**2 * (c - 1) ** 3 - c * (c - 1) - 1, 1.7, 2)
gamma_star = 1 / (c_star - 1) ** 2

assert abs(c0 - 2 * cos(pi / 7)) < 1e-12
assert abs(p(gamma_star, c_star)) < 1e-12 and abs(p1(gamma_star, c_star)) < 1e-12


def iteration():
    """The figure in idea.tex: where each method is stopped."""
    def place(gamma, c):
        return 23 * (gamma - 1), 25 * (c - 1.76)

    return place, {
        "goal": [(goal(c), c) for c in steps(1.76, 2, 7)],
        "alternation trading": curve(step_by_step, steps(1, gamma0, 9)),
        "hidden input": curve(with_speedup, steps(1, gamma_speedup, 17)),
        "hidden input and batches": curve(p, steps(1, meets_goal(p)[0], 17)),
    }, {
        "1.8019": (gamma0, c0),
        "1.8667": (gamma_speedup, c_speedup),
        "1.9032": (gamma1, c1),
    }, ["1", "1.1", "1.2", "1.3", "1.4", "1.5"]


def two_conditions():
    """The figure in full-bound.tex: the curves p = 0 and p1 = 0."""
    def place(gamma, c):
        return 42 * (gamma - 1.13), 200 * (c - 1.9)

    top = 1.92
    left = root(lambda g: p(g, top), 1, gamma1)
    on_p1 = [(root(lambda g: p1(g, c), 1, 2), c) for c in steps(1.9, top, 5)]
    return place, {
        "shaded region": curve(p, steps(left, gamma_star, 9)) + on_p1[-1:],
        "p = 0": curve(p, steps(left, 1.355, 17)),
        "p1 = 0": on_p1,
    }, {
        "{c^*}": (gamma_star, c_star),
        "{c_1}": (gamma1, c1),
    }, ["1.15", "1.2", "1.25", "1.3", "1.35"]


def main():
    print(f"2 cos(pi/7) = {c0:.6f}, with the speedup {c_speedup:.6f}, "
          f"c1 = {c1:.6f}, c* = {c_star:.6f}")
    missing = []
    for name, figure in [("idea.tex", iteration), ("full-bound.tex", two_conditions)]:
        place, curves, dots, ticks = figure()
        lines = {
            label: " ".join("(%.3f,%.3f)" % place(*point) for point in points)
            for label, points in curves.items()
        }
        lines["dots"] = ",".join(
            "%.3f/%.3f/" % place(*point) + label for label, point in dots.items())
        lines["ticks"] = ",".join(
            "%.3f/" % place(float(t), 0)[0] + t for t in ticks)

        source = (TEX / name).read_text()
        print(name)
        for label, line in lines.items():
            print(f"  {label}: {line}")
            if "{" + line + "}" not in source:
                missing.append(f"{name}: {label}")
    if missing:
        raise SystemExit("differs from the TeX source: " + "; ".join(missing))
    print("all coordinates agree with the TeX source")


if __name__ == "__main__":
    main()
