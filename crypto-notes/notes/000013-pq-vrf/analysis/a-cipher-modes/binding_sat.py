"""Two keys with one value, on full-width Ascon with few rounds, for an owner who picks all 320 input bits.
usage: binding_sat.py MODE ROUNDS SECONDS. MODE is plain (d-symmetric) or wide (all of lane 2 free, which covers d-ring)."""
import itertools, subprocess, sys
mode, rounds, limit = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); mode in ("plain", "wide") or sys.exit(print(__doc__, file=sys.stderr) or 2); ROT = ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41))
SB = [4, 11, 31, 20, 26, 21, 9, 2, 27, 5, 8, 18, 29, 3, 6, 28, 30, 19, 7, 14, 0, 13, 17, 24, 16, 12, 1, 25, 22, 10, 15, 23]
def cover(good):
    "A short list of (mask, value) patterns that covers the other 10-bit strings."
    bad, out = set(range(1024))-good, []; cand = []
    for m in range(1024):
        seen, groups = {g & m for g in good}, {}
        for b in bad:
            if b & m not in seen: groups.setdefault(b & m, set()).add(b)
        cand += [(m, v, s) for v, s in groups.items()]
    while bad: m, v, s = max(cand, key=lambda c: (len(c[2] & bad), len(c[2]))); bad -= s; out.append((m, v))
    return out
VALUE, DIFF = cover({x << 5 | SB[x] for x in range(32)}), cover({(x ^ z) << 5 | SB[x] ^ SB[z] for x in range(32) for z in range(32)})
count, cnf = itertools.count(1), []; state = lambda: [[next(count) for _ in range(64)] for _ in range(5)]
def even(*v): cnf.extend([a*b for a, b in zip(v, s)] for s in itertools.product((1, -1), repeat=len(v)) if s.count(-1) % 2)
def three():
    s = state(), state(), state()
    for i in range(5):
        for j in range(64): even(*(t[i][j] for t in s))
    return s
start = x = three()
for r in range(rounds):
    y = three()
    for t in range(3):
        for j in range(64):
            v = [x[t][i][j] for i in range(5)]+[y[t][i][j] for i in range(5)]
            if t < 2 and (0xf0-15*r) >> j & 1: v[2] *= -1
            cnf += [[-v[9-b] if val >> b & 1 else v[9-b] for b in range(10) if m >> b & 1] for m, val in (VALUE if t < 2 else DIFF)]
    if r == rounds-1: break
    x = three()
    for t, i, j in itertools.product(range(3), range(5), range(64)): even(x[t][i][j], y[t][i][j], *(y[t][i][(j+a) % 64] for a in ROT[i]))
keyed, fixed = ((1, 2), (0, 3, 4)) if mode == "plain" else ((0, 4), (1, 3))
for j in range(64):
    cnf += [[-start[2][i][j]] for i in fixed]+[[-y[2][i][j]] for i in range(3)]
    for a, b in zip(keyed, (3, 4)): even(start[2][a][j], y[2][b][j])
cnf.append(y[2][3]+y[2][4])
job = subprocess.run(["cadical", "-q", "-t", str(limit)], text=True, capture_output=True, input=f"p cnf {next(count)} {len(cnf)}\n"+"".join(" ".join(map(str, c))+" 0\n" for c in cnf))
assert job.returncode in (0, 10, 20), job.stderr; out = job.stdout      # out of time, satisfiable, unsatisfiable
true = {int(v) for l in out.splitlines() if l[0] == "v" for v in l.split()[1:]}; result = "none exists" if "UNSAT" in out else f"not found in {limit} s"
if true:
    def F(s):
        k = [s[i] for i in keyed]
        for r in range(rounds):
            if r: s = [[l[j] ^ l[(j+a) % 64] ^ l[(j+b) % 64] for j in range(64)] for l, (a, b) in zip(s, ROT)]
            c = [SB[sum(s[i][j] << 4-i for i in range(5)) ^ ((0xf0-15*r) >> j & 1) << 2] for j in range(64)]; s = [[v >> 4-i & 1 for v in c] for i in range(5)]
        return s[:3]+[[a ^ b for a, b in zip(l, m)] for l, m in zip(s[3:], k)]
    a, b = ([[int(v in true) for v in l] for l in s] for s in start[:2]); assert a != b and F(a) == F(b) and all(a[i] == b[i] for i in fixed); result = "collision, checked"
print(f"{mode}, {rounds} rounds: {result}")
