"""Compares the margins that lattice.py gives the lattice VRF with those of the public lattice estimator, in three settings.

Each instance is built by the design's model.py from its params.json. The runs of the estimator are stored in estimator_runs.json;
estimator_runs.py makes them from the list that --list prints. A margin is a cost minus that of ML-KEM-512, -768 or -1024 in the
same setting. lattice.md reads the tables.
"""
import json
import sys
from math import inf, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "designs" / "d-lattice")]
import lattice as L
import model as design

KEM = {1: "ML-KEM-512", 3: "ML-KEM-768", 5: "ML-KEM-1024"}
MODELS = ("rough", "gates", "quantum")


# ---------------------------------------------------------------- the instances

def noting(f):
    """f, which also keeps its arguments on the estimate."""
    def g(*a, **k):
        e = f(*a, **k)
        e.call = a
        return e
    return g


L.lwe = noting(L.lwe)


def instances():
    """(set, instance, category, estimate)."""
    for s, P in design.load().items():
        yield from (("category " + s, k, P["cat"], v[3]) for k, v in design.instances(P).items())
        yield "category " + s, "k, Theorem 4", P["cat"], design.instances(dict(P, rho=P["rho"] - 12))["k"][3]
    yield "2^-128 a request", "k", 1, design.instances(dict(design.load()["1"], ranks=[3, 4, 9, 44], rho=220))["k"][3]


def key(e):
    """The instance as the estimator gets it: n, q, samples, secret, error. At moduli above 2^16, samples are cut to 8 n."""
    n, q, secret, error, m = e.call
    word = lambda x: f"{x.kind}:{x.weight or x.support // 2}"
    return f"{n} {q} {min(m, 8 * n) if q > 2 ** 16 else m} {word(secret)} {word(error)}"


def shape(e):
    n, q, secret, error, m = e.call
    word = lambda x: {"sparse": f"weight {x.weight}", "interval": f"±{x.support // 2}", "binomial": f"binomial {x.support // 2}"}[x.kind]
    return f"LWE {n}, {word(secret)}; q 2^{log2(q):.1f}, {word(error)}, m " + (str(m) if m < 10 ** 6 else f"2^{log2(m):.0f}")


# ---------------------------------------------------------------- the tables

def least(prices, names=None):
    """(bits, attack, block size)."""
    return min(((x, a, b) for a, (x, b) in prices.items() if not names or a in names), default=(inf, "", None), key=lambda y: y[0])


class Row:
    def __init__(self, name, what, cat, e):
        self.name, self.cat, self.e, self.prices = ", ".join(x for x in (name, what) if x), cat, e, RUNS[key(e)]

    def margin(self, m):
        return least(self.prices[m])[0] - least(YARD[self.cat].prices[m])[0]

    def parts(self, m):
        """The margin in model m minus ours, as a sum of named parts."""
        kem = YARD[self.cat]
        plain = lambda r: r.prices[m]["usvp"][0]
        gain = lambda r: plain(r) - least(r.prices[m])[0]  # what the best attack saves on the plain primal attack
        assert min(self.e.beta, kem.e.beta) >= 40  # where the stored table starts
        sieve = lambda b: RUNS["one block"][m][b - 40] if m != "rough" else L.C_SIEVE * b
        ours = self.e.classical - kem.e.classical
        out = {"slope": sieve(self.e.beta) - sieve(kem.e.beta) - ours}
        out["tours"] = plain(self) - plain(kem) - ours - out["slope"]
        out["yardstick" if self.e.binding(self.cat) == "primal" else "hybrid"] = ours - self.e.margin(self.cat) + gain(kem) - gain(self)
        assert abs(sum(out.values()) - self.margin(m) + self.e.margin(self.cat)) < 1e-6
        return out


def table(title, head, rows):
    print(f"\n{title}\n\n| " + " | ".join(head) + " |\n|" + "-|" * len(head))
    for r in rows:
        print("| " + " | ".join("–" if x is None or x == inf else f"{x + 0.0:.1f}" if isinstance(x, float) else str(x) for x in r) + " |")


def signed(x):
    return "–" if x == inf else f"{round(x, 1) + 0.0:+.1f}".replace("-", "−")


if __name__ == "__main__":
    found = list(instances())
    listed = [key(e) for e in [row[3] for row in found] + [L.reference(cat) for cat in KEM]]
    if "--list" in sys.argv:
        sys.exit(print("\n".join(listed)))
    RUNS = json.loads((HERE / "estimator_runs.json").read_text())
    assert set(RUNS) == {*listed, "one block"}
    YARD = {cat: Row(name, "", cat, L.reference(cat)) for cat, name in KEM.items()}
    ours = [Row(*row) for row in found]
    assert all(r.e.margin(r.cat) >= 10 for r in ours)
    rows = list(YARD.values()) + ours
    at = lambda y: f"{y[0]:.1f} ({y[1]}" + (f", {y[2]})" if y[2] else ")")

    table("1. The instances", ["Instance", "Category", "Problem"], [(r.name, r.cat, shape(r.e)) for r in rows])
    table("2. Margins by lattice.py, attack by attack", ["Instance", "Block size", *ours[0].e.margins()],
          [(r.name, r.e.beta, *map(signed, r.e.margins(r.cat).values())) for r in ours])
    table("3. Costs by the estimator. Rough, Gates and Quantum sieve give the least cost of the setting, its attack and its block size",
          ["Instance", "Block size", "Rough, primal", "Rough, primal hybrid", "Rough, dual hybrid", "Rough", "Gates", "Quantum sieve"],
          [(r.name, *reversed(r.prices["rough"]["usvp"]),
            least(r.prices["rough"], ("bdd_hybrid", "bdd_mitm_hybrid"))[0], least(r.prices["rough"], ("dual_hybrid",))[0],
            *(at(least(r.prices[m])) for m in MODELS)) for r in rows])
    head = ["lattice.py", "Rough", "Gates", "Quantum sieve"]
    table("4. Margins over ML-KEM at the category", ["Instance", "Category", "Set by"] + head,
          [(r.name, r.cat, r.e.binding(r.cat), signed(r.e.margin(r.cat)), *(signed(r.margin(m)) for m in MODELS)) for r in ours])
    show = lambda r, m: "" if abs(r.margin(m) - r.e.margin(r.cat)) <= 2 else \
        f"{signed(r.margin(m) - r.e.margin(r.cat))}: " + ", ".join(f"{k} {signed(x)}" for k, x in r.parts(m).items() if abs(x) >= 0.05)
    table("5. Differences of over 2 bits between margins, in parts", ["Instance"] + head[1:],
          [(r.name, *(show(r, m) for m in MODELS)) for r in ours if any(show(r, m) for m in MODELS)])
    groups = {cat: [r for r in ours if r.cat == cat] for cat in KEM}
    table("6. Least margin at each category", ["Category"] + head,
          [(cat, signed(min(r.e.margin(cat) for r in g)), *(signed(min(r.margin(m) for r in g)) for m in MODELS)) for cat, g in groups.items()])

    gap = lambda r, a, m, name: r.prices[m][name][0] - r.e.lattice[a]["bits"]
    span = lambda xs: f"{signed(min(xs))} to {signed(max(xs))}"
    print(f"\nBlock sizes of the primal attack agree on {sum(r.prices['rough']['usvp'][1] == r.e.beta for r in ours)} of {len(ours)} instances")
    print("The estimator's cost minus ours:")
    print("  primal hybrid, rough:", span([gap(r, "primal_hybrid", "rough", "bdd_hybrid") for r in ours]))
    print("  dual hybrid, rough:", span([gap(r, "dual_hybrid", "rough", "dual_hybrid") for r in ours]))
    print("Our dual hybrid without ring rotations, minus with them:",
          span([L.lwe(*r.e.call).lattice["dual_hybrid"]["bits"] - r.e.lattice["dual_hybrid"]["bits"] for r in ours]))
    print("Tours, in gates and with a quantum sieve:", span([r.parts(m)["tours"] for r in ours for m in MODELS[1:]]))
    print("What the best attack saves on the plain primal attack on ML-KEM, rough:",
          ", ".join(f"{y.prices['rough']['usvp'][0] - least(y.prices['rough'])[0]:.0f}" for y in YARD.values()))
    print("Runs of the estimator on the design and on ML-KEM:", *(sum(len(x) for r in g for x in r.prices.values()) for g in (ours, YARD.values())))
