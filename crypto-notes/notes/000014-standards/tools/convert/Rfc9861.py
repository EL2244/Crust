import gzip, json, re
from Fips202 import nist_sha3_example

COSE = {"TurboSHAKE128": -261, "TurboSHAKE256": -262, "KT128": -263, "KT256": -264}

def rfc9861(least, most):
    """Section 5 of RFC 9861, the vectors whose input has this many bytes. All run on sections 2 and 3, and those
    up to 100000 bytes also on Appendix A, on the defaults for D and C, and on the names and values of section 6."""
    def vectors(path):
        power = lambda s: (lambda a, b=1: a ** b)(*map(int, s.split("**")))
        hexa = lambda s: "x" + "".join(s.split()).lower()
        def string(s):
            n = re.fullmatch(r"ptn\((\S+) bytes\)", s)
            return (str(power(n[1])), power(n[1])) if n else ("x" if s == "`00`^0" else hexa(s.strip("`")), 0)
        text = open(path).read()
        for n, out in re.findall(r"ptn\((\S+)\) =\s+`(.*?)`", text, re.S):
            if least == 0:
                yield f"ptn {power(n)} => {hexa(out)}"
        for op, a, b, n, last, out in re.findall(
                r"(\w+\d)\((?:M=)?(.*?), [CD]=(.*?), (\d+)\)(?:, last (\d+) bytes)?:\s+`(.*?)`", text, re.S):
            (a, i), (b, j) = string(a), string(b)
            if least <= i + j < most:
                yield from (f"{p}{op} {a} {b} {n} {last} => {hexa(out)}" for p in ("", "A.")[:1 + (most <= 100000)])
                if least == 0:
                    yield f"registry {COSE[op]} {a} {b} {n} {last} => {hexa(out)}"
                if most <= 100000 and b in ("x", "x1f") and not last:
                    yield f"{op}-default {a} {n} => {hexa(out)}"
                    if (op, n) in (("KT128", "32"), ("KT256", "64")):
                        yield f"k12-{8 * int(n)} {a} 0 => {hexa(out)}"
    return vectors

def steps(path):
    """One of NIST's examples for SHA-3 with intermediate values, for the parts of a round in A.1."""
    for op, _, state, *rest in map(str.split, nist_sha3_example(path)):
        if op == "rho":
            before = state
        elif op in ("theta", "pi", "chi"):
            yield f"A.rhoPi {before} => {rest[1]}" if op == "pi" else f"A.{op} {state} => {rest[1]}"

def noble(path, prefix=""):
    for t in json.load(gzip.open(path))["v"]:
        if t["fn_name"] == "k12":
            yield from (f"{prefix}{p}KT128 x{t['data']} x{t['personalization']} {len(t['exp']) // 2} => x{t['exp']}" for p in ("", "A."))

def vdaf(path, prefix=""):
    """XofTurboShake128 reads TurboSHAKE128 with D = 1 on the tag, the seed and the binder, the first two after their lengths."""
    t = json.load(open(path))
    M = f"{len(t['dst']) // 2:02x}00{t['dst']}{len(t['seed']) // 2:02x}{t['seed']}{t['binder']}"
    for out in t["derived_seed"], t["expanded_vec_field128"]:
        yield from (f"{prefix}{p}TurboSHAKE128 x{M} x01 {len(out) // 2} => x{out}" for p in ("", "A."))

FORMATS = {"noble-k12": noble, "vdaf-xof": vdaf,
           "rfc9861-short": rfc9861(0, 20000), "rfc9861-long": rfc9861(20000, 100000),
           "rfc9861-fast": rfc9861(100000, 10**8), "rfc9861-steps": steps}
