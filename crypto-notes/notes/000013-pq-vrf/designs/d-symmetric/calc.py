#!/usr/bin/env python3
"""Prints the computed numbers of README.md and proofs.md, and writes params.json.
Measured times come from bench.json (bench.py makes any that are missing). binding_key.out holds one more pair of the runs of analysis/s-symmetric/cprover.py."""
import ast, json, math, os, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE+"/../../model"]
from onetree import *           # prices on FAEST's tree

def main():
    import bench, lean
    # An AES call takes about 7,700 products in K at degree 15. Each is charged 5 ns, twice lean.c's rate for Ascon.
    # The prover evaluates at d points.
    def circuit(calls, products, d): t = calls*products*5e-6; return d*t, t
    def row(name, bits, d, y, own): return dict(locals())
    ROWS = {
     "aes-sum": row("AES-sum VRF", 1856, 15, 16, circuit(4.3, 7700, 15)),
     "aes-mode": row("AES-mode VRF", 1152, 15, 16, circuit(3.2, 7700, 15)),
     "ascon": row("Ascon VRF", 832, 9, 40, (.25, .04)),         # the 128-bit form
     "floor": row("a bare 128-bit key", 128, 2, 16, (0, 0))}
    def best(i, budget, tree="aes"):
        r = ROWS[i]; own = r["own"]
        for p in sorted(lean.candidates(r["bits"], r["d"], tree), key=lambda p: (p["bytes"], p["prove"])):
            if p["prove"]+own[0] > budget: continue
            t, whole = p, tree == "aes" and i in bench.FLAGS
            if tree == "aes": t = bench.measure(i, r["bits"], r["d"], p["depths"], p["com"], p["prove"]+own[0]*whole); assert t["bytes"] == p["bytes"]+r["y"]
            out = dict(p, bytes=p["bytes"]+r["y"], prove=t["prove"]+own[0]*(not whole), verify=t["verify"]+own[1]*(not whole), whole=whole, t=t)
            if out["prove"] <= budget: return out
    table, two = {}, lambda x: float(f"{x:.2g}")
    for i, r in ROWS.items():
        print(r["name"])
        for budget, tree in [(b, "aes") for b in (.5, 1, 4, 30)]+[(4, "shake"), (40, "shake")]+[(1000, "aes")]*(i == "floor"):
            p = table[i, budget, tree] = best(i, budget, tree)
            if p: print(f"  {tree:5} within {budget:4} ms: {p['bytes']} B, {p['prove']:.2f} / {p['verify']:.2f} ms, tau={p['tau']} b={p['b']} com={p['com']},"
                        f" 2^{lg(p['trials']):.1f} trials, openings 2^{sum(lean.openings(n, p['com']) for n in p['depths']):.1f}, line check 2^{lean.line_error(p['depths'], p['com']):.1f}", p["parts"])
    lead = lambda i: table[i, 4 if i in bench.FLAGS else 30, "aes"]
    shape = lambda p: [p[k] for k in ("tau", "b", "com")]; bound = lambda *s: sum(lean.parts(840, 9, *s).values())+40
    params = {i: shape(lead(i))+[lead(i)["bytes"]] for i in lean.FUNCTIONS if i in ROWS}
    print("\nAscon VRF with the self-binding 136-bit key:", {k[1:]: bound(*shape(p)) for k, p in table.items() if k[0] == "ascon"},
          "| within 0.5 ms with 19-byte commitments:", bound(*shape(table["ascon", .5, "aes"])[:2], 19))
    # lean.c side by side with 128-bit and 136-bit keys: three pairs of runs at the 4 ms set and one at the 0.5 ms set. The prover takes the largest ratio, the verifier the median.
    runs = [ast.literal_eval(l[l.index("{"):]) for f in ("/binding_key.out", "/../../analysis/s-symmetric/cprover.out") for l in open(HERE+f) if "{" in l][:8]
    ratio = [[b[k]/a[k] for a, b in zip(runs[::2], runs[1::2])] for k in ("prove", "verify")]; slow = round(max(ratio[0][:3]), 3), round(sorted(ratio[1][:3])[1], 2); fast = round(ratio[0][3], 2), round(ratio[1][3], 2)
    scaled = {ms: (two(a*table["ascon", ms, "aes"]["prove"]), two(b*table["ascon", ms, "aes"]["verify"])) for ms, (a, b) in ((.5, fast), (4, slow), (30, slow))}
    print("  its times, scaled:", scaled, "by", fast, slow)
    tape = lambda i: math.ceil((8*17+ROWS[i]["bits"]-128+lean.masks(ROWS[i]["d"])*lead(i)["depths"][0])/128)
    print("A leaf, ns:", {i: round(6.5+1.82*(2+tape(i))) for i in ("ascon",)}, "| in the shared model:", [round(V.NS[128]["aes2"]+V.NS[128]["block"]*n) for n in (3, 8)])

    print("\nAt the leaves and hash trials of the shared presets: stock | residue masks on FAEST's tree | lean")
    by, shared = {d["id"]: d for d in DESIGNS}, {}
    for i, r in ROWS.items():
        for preset in ("small", "fast"):
            c = V._faest(preset, 128).counts; d = by[i]
            ps = [p["bytes"]+r["y"] for p in lean.candidates(r["bits"], r["d"]) if p["leaves"] <= c["leaves"] and p["trials"]/3 <= c["grinding_hashes"]]
            shared[i, preset] = [point(d, 0, preset)["bytes"], point(d, 1, preset)["bytes"], min(ps)]
        print(f"  {r['name']:22} small {shared[i, 'small']} fast {shared[i, 'fast']}")

    p = lead("ascon"); params["ascon-self-binding"] = shape(p)+[bound(*shape(p))]
    p = table["aes-sum", 40, "shake"]; params["aes-sum, 40 ms"] = shape(p)+[p["bytes"]]; json.dump(params, open(HERE+"/params.json", "w"))

    print("\nVariants")
    print("  with 32-byte leaf commitments: Ascon, AES-sum with hashed trees", *(p["bytes"]+15*p["tau"] for p in (lead("ascon"), table["aes-sum", 40, "shake"])))
    print("  AES bits a call by degree:", {d: aes(d)[0] for d in (3, 7, 9, 15)})
    # Store 2^20 pairs of inputs that share a cipher key, and hash until one pair gains j more. Each call then tests 2 + j secrets.
    lf = lambda s: math.lgamma(s+1)/math.log(2)
    cost, mu = min((128+lg((2**((lf(j)-20)/j) if j else 0)+1/(2+j)), 2+j) for j in range(20))
    print(f"  key search if the AES mode evaluated with AES-128: 2^{cost:.1f} calls, with 2^20 memory and {mu} inputs for one cipher key")

    print("\nQuantum queries (proofs.md, section 8); w is the work divided by 2^128")
    def root(f, lo, hi):
        for _ in range(200): mid = (lo+hi)/2; lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
        return lo
    sqrt, short = math.sqrt, lambda bound: round(-1-root(lambda x: bound(2**x)-.5, -30, 8), 1)      # bits of work by which a bound reaches 1/2 sooner than key search does
    # Part (b) of the selection lemma for J digests of 256 bits and the share eps/2^128 (Vrf.Select.chainBound, sharedBound).
    chain = lambda w, eps, J: (1+8*w*w)**J*w*(sqrt(eps)+J*sqrt(w))**2
    shared = lambda w, eps, J: (1+J*sum(r**J/math.factorial(r)*(4*w)**r*2.**(128*(2-r)) for r in range(2, J+1)))*w*(sqrt(eps)+J*sqrt(w))**2
    for name, bound in (("four digests on separate oracles, hashed trees", lambda w: w/2**6+chain(w, 1, 4)),
                        ("twelve digests on a shared oracle, AES trees", lambda w: w/2**11+shared(w, 1.00001, 12))):
        print(f"  soundness with {name}: bits short {short(bound)}, 1/2 at W = 2^{127-short(bound):.1f}")
    for name, hidden in (("AES-sum", lambda w: 2*sqrt(w)+3*w), ("Ascon, 128-bit key", lambda w: sqrt(w)+sqrt(16*w)+w**3), ("Ascon, 136-bit key, many owners", lambda w: sqrt(w)+sqrt(8.19*w))):
        print(f"  pseudorandomness under the three rules, {name}, with Lean's constants and the whole work in each term: bits short {short(lambda w: 2*hidden(w))}")
    print(f"  Ascon, 128-bit key, after 2^64 requests in sequence: the bound covers 2^{128-lg(16*20)-2-64:.1f} quantum queries, and key search takes 2^{(127-2)/2}")
    work = lambda q, D, c: (sqrt(c)+2*sqrt(q*D))**2
    for tau, b, com in ((14, 117, 152), (9, 112, 136), (7, 109, 136)):      # the crate's sets; v is Lean's nvHide
        n = [b//tau+(i < b % tau)-1 for i in range(tau)]; blocks = [(com+712+12*(k+1)+127)//128 for k in n]
        v = sum(2**(k+2)*(m+2)+k+m+1 for k, m in zip(n, blocks))+6*312+4*(128+712+8+904)+1280+16
        tester = lambda D, Q, z: 2*sqrt((4*D+1)*(492*work(D, max(D, Q+2), 1280+2*Q*v)/2**128+z))
        ends = [root(lambda x: tester(2**x, 2**Q, 2**-z)-1/2, 0, 64) for Q, z in ((64, 34), (32, 55))]
        print(f"  the crate at {tau} trees, queries in sequence: pseudorandomness reaches 1/2 at q = D = 2^{ends[0]:.1f} after 2^64 requests and 2^{ends[1]:.1f} after 2^32,",
              f"bits short {127-2-2*ends[0]:.1f} and {127-2-2*ends[1]:.1f}")

if __name__ == "__main__": main()
