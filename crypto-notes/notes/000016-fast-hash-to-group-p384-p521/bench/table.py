"""table.py: fills the tables of RESULTS.md, and the summary in ../README.md, from results/.  A table stands between the
lines <!-- table NAME --> and <!-- end -->.  --check compares instead of writing."""
import csv
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
read = lambda name: list(csv.DictReader(open(f"{HERE}/results/{name}.csv")))
MACHINES = read("machines")
NAME = {m["core"]: m["name"] for m in MACHINES}
ROWS = [r for core in NAME for r in read(core)]
CYCLES = {(r["core"], r["backend"], r["curve"], r["item"], r["form"]): float(r["cycles"]) for r in ROWS}
BACKENDS = {"portable": "portable C", "adx": "ADX", "ifma": "IFMA lanes", "a64": "A64"}

# A line of the short tables takes the fastest program for its function.
# The last programs of RFC and FOURTH have the inversion inside the power, and differ from the others on rare inputs.
DERIVE = ("derive_a", "derive_a_serial", "derive_b", "derive_c", "derive_ac", "derive_c_gcd")
RFC = ("sswu_hash", "sswu_hash_serial", "sswu_hash_forward", "sswu_hash_inverse_in_power")
FOURTH = ("fourth_root_written", "fourth_root_shared", "fourth_root_forward", "fourth_root_inverse_in_power")
LINES = [("one root", ("pow_p1d4",), "step"),
         ("DERIVE A, projective", DERIVE[:2], "projective"), ("DERIVE B, projective", ("derive_b",), "projective"),
         ("fourth-root map, projective", FOURTH, "projective"), ("RFC 9380, projective", RFC, "projective"),
         ("DERIVE AC, affine", ("derive_ac",), "affine"), ("DERIVE C, affine", ("derive_c",), "affine"),
         ("fourth-root map, affine", FOURTH[:3], "affine"),
         ("the same*", FOURTH[3:], "affine"), ("RFC 9380, affine", RFC[:3], "affine"),
         ("the same*", RFC[3:], "affine"), ("DERIVE D, x only", ("derive_d",), "x_only")]
SUMMARY = [("icx", "portable"), ("icx", "adx"), ("icx", "ifma"), ("zen5", "adx"), ("v2", "a64"), ("m4", "a64")]


def best(core, backend, curve, items, form):
    """An affine point is also a projective one, if it comes from the same function."""
    keys = [(i, form) for i in items] + [(i, "affine") for i in items if form == "projective" and "inverse" not in i]
    return min((CYCLES[k] for i, f in keys if (k := (core, backend, curve, i, f)) in CYCLES), default=None)


def show(x):
    return "" if x is None else f"{x / 1000:.1f}"


def both(f):
    return " / ".join(f(curve) for curve in ("384", "521"))


def table(head, rows):
    return "\n".join("| " + " | ".join(r) + " |" for r in [head, ["---"] * len(head)] + rows) + "\n"


def ratio(c, b, curve, form):
    return best(c, b, curve, RFC, form) / best(c, b, curve, DERIVE, form)


def summary():
    columns = [cb for cb in SUMMARY if cb[0] in NAME]
    rows = [[name] + [both(lambda n: show(best(c, b, n, items, form))) for c, b in columns] for name, items, form in LINES]
    rows += [[f"fastest RFC 9380 over fastest DERIVE, {form}"] + [both(lambda n: f"{ratio(c, b, n, form):.2f}") for c, b in columns]
             for form in ("projective", "affine")]
    return table([""] + [f"{NAME[c]}, {BACKENDS[b]}" for c, b in columns], rows)


def against_rfc():
    rows = []
    for b in BACKENDS:
        for c in NAME:
            if (c, b, "384", "derive_a", "affine") in CYCLES:
                cell = lambda items, form: both(lambda n: show(best(c, b, n, items, form)))
                rows.append([NAME[c], BACKENDS[b]] + [x for form in ("projective", "affine", "message") for x in (
                    cell(DERIVE, form), cell(FOURTH, form), cell(RFC, form), both(lambda n: f"{ratio(c, b, n, form):.2f}"))])
    return [table(["core", "backend", "DERIVE", "fourth-root map", "RFC 9380", "RFC 9380 over DERIVE"],
                  [r[:2] + r[i:i + 4] for r in rows]) for i in (2, 6, 10)]


def best_builds():
    """For each core, the fastest backend for DERIVE against the fastest for RFC 9380."""
    fastest = lambda c, n, items, form: min(x for b in BACKENDS if (x := best(c, b, n, items, form)))
    return table(["core", "projective", "affine"], [
        [NAME[c]] + [both(lambda n: f"{fastest(c, n, RFC, form) / fastest(c, n, DERIVE, form):.2f}") for form in ("projective", "affine")]
        for c in NAME])


def shares():
    """The least and greatest share of RFC 9380's time, for a point and for the abscissa alone, as the README quotes them."""
    cells = {k[:3] for k in CYCLES if k[3:] == ("derive_a", "affine")}
    point = [1 / ratio(*k, form) for k in cells for form in ("projective", "affine")]
    x = [best(*k, ("derive_d",), "x_only") / best(*k, RFC, "projective") for k in cells]
    return "takes {:.0f} to {:.0f}% of the time of RFC 9380's construction, and the $x$-coordinate alone {:.0f} to {:.0f}%.".format(
        *(n for v in (point, x) for n in (100 * min(v), math.ceil(100 * max(v)))))


def tables():
    spread, columns = sorted(float(r["spread"]) for r in ROWS), ("name", "processor", "compiler", "processes")
    out = dict(zip(("projective", "affine", "message"), against_rfc()), summary=summary(), builds=best_builds(),
               machines=table(["core", "processor", "compiler", "processes"], [[m[k] for k in columns] for m in MACHINES]),
               spread=f"Across processes the readings of an item differ by {spread[len(spread) // 2]}% (median over the items) "
                      f"and by at most {spread[len(spread) * 95 // 100]}% for 95% of the items.\n")
    return out


if __name__ == "__main__":
    filled, stale = tables(), []
    for path in (f"{HERE}/RESULTS.md", f"{HERE}/../README.md"):
        old = open(path).read()
        new = re.sub(r"(<!-- table (\w+) -->\n).*?(<!-- end -->)", lambda m: m[1] + filled[m[2]] + m[3], old, flags=re.S)
        new = re.sub(r"takes \S+ to \S+ of the time of RFC 9380's construction, [^.]*\.", lambda m: shares(), new)
        if new != old:
            stale.append(path)
            if "--check" not in sys.argv:
                open(path, "w").write(new)
    sys.exit(f"out of date: {stale}" if stale and "--check" in sys.argv else 0)
