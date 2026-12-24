"""SPEC.md at category 1, transcribed literally into plain integers, as a check on its text. It shares no code with ref.py, and takes a minute."""
import os, re, json, hashlib
from decimal import Decimal as Dec, getcontext
getcontext().prec = 70; HERE = os.path.dirname(os.path.abspath(__file__))
T, n, q, DELTA, Q, m, beta, G, J = 128, [3, 4, 9, 9, 9, 9, 36], 2**48 - 5*2**27 + 1, 2**25, 2**200, 4, 34, 2**13, 45045
var, kappa, Z, mu, BODY, p = Dec(1450), 230, 190, 1 + Dec(2)**-7, 852, (q - 1)//DELTA
qs, B, ell, lam, delta, radix = {1: 2**15, 2: 2**20, **dict.fromkeys(range(3, 8), q)}, {1: 4, 2: 16}, {1: 6, 2: 4}, {1: 5, 2: 10}, {1: 24, 2: 48}, {3: 4, 4: 4, 5: 4, 6: 2}
rows = {**{i: k*n[i] for i, k in {**ell, **radix}.items()}, 7: 8}
HINT = [{0: 2**16 - int(f), 1: int(f)} for f in re.search(r"^> (\d+(, \d+){31})$", open(HERE + "/SPEC.md").read(), re.M)[1].split(",")]
LE = lambda k, a: a.to_bytes(k, "little"); num = lambda b: int.from_bytes(b, "little"); Pack = lambda L, a: LE(len(a)*L//8, sum(y << L*i for i, y in enumerate(a)))
vec = lambda k, draw: [[draw() for _ in range(256)] for _ in range(k)]; each = lambda f, *vs: [[f(*y) for y in zip(*e)] for e in zip(*vs)]; flat = lambda v: [y for e in v for y in e]
shift = lambda f, j: [-y for y in f[256-j:]] + f[:256-j]; const = lambda y: [y] + [0]*255; blocks = lambda v, k: [v[i:i+k] for i in range(0, len(v), k)]
def XOF(tag, data):
    s = iter(hashlib.shake_128(b"FanOutVRF" + LE(1, 1) + LE(1, tag) + data).digest(1 << 20)); return lambda k: bytes(next(s) for _ in range(k))
H = lambda tag, data: XOF(3, pk + LE(8, len(x)) + x + LE(1, tag) + data)
def Uniform(read, M):
    L = (M - 1).bit_length()
    while (u := num(read(-(-L//8))) % 2**L) >= M: pass
    return u
big = lambda f: sum(y << 88*i for i, y in enumerate(f)); BIAS = big([2**87]*512)
def times(A, z):
    z = [big(f) for f in z]; out = []
    for row in A: b = LE(11*512, BIAS + sum(a*f for a, f in zip(row, z))); out.append([num(b[11*i:11*i+11]) - num(b[11*i+2816:11*i+2827]) for i in range(256)])
    return out
part = lambda a, f, tau, r: [f[k + a*tau] if k//tau % r == 0 else 0 for k in range(256)]

vectors = json.load(open(HERE + "/vectors.json"))["1"]; seed = bytes.fromhex(vectors["seed"]); case = next(v for v in vectors["proofs"] if v["refused"] in ([], ["guard"])); x = bytes.fromhex(case["x"])
read, w, s0 = XOF(1, seed), 512, []
for i in range(768, 0, -1): u = num(read(24)); s0.append((-1)**(u % 2) if u//2*i//2**191 < w else 0); w -= abs(s0[-1])
Ternary = lambda: Uniform(read, 255) % 3 - 1; s = [blocks(s0, 256)] + [vec(k, Ternary) for k in n[1:]]; e = {i: vec(rows[i], Ternary) for i in range(1, 8)}; pk, tA = b"", {}
for i in range(1, 8):
    read = XOF(0, LE(1, i)) if i < 7 else XOF(2, pk); A = [[big(f) for f in vec(n[i-1], lambda: Uniform(read, qs[i]))] for _ in range(rows[i])]
    M = [[qs[i]//B[i]**d*y for y in f] for d in range(1, ell[i]+1) for f in s[i]] if i < 3 else [[DELTA*y for y in part(a, f, 4**(i-3), radix[i])] for a in range(radix[i]) for f in s[i]] if i < 7 else vec(8, int)
    t = each(lambda M, e, As: (M + e - As) % qs[i], M, e[i], times(A, s[i-1])); pk += b"".join(Pack((qs[i] - 1).bit_length(), f) for f in t); tA[i] = [[big(f)] + row for f, row in zip(t, A)]
assert hashlib.sha256(pk).hexdigest() == vectors["pk_sha256"]

read = H(0, b""); b = vec(36, lambda: Uniform(read, Q)); Dot = lambda z: [sum(f[k]*(g[i-k] if k <= i else -g[i-k]) for f, g in zip(b, z) for k in range(256)) % Q for i in range(m)]
Out = lambda w: H(2, Pack(beta, [2**beta*(J*y % Q)//Q for y in w]))(32); w = Dot(s[6]); assert Out(w).hex() == case["output"]
for size in range(1, 100):
    P = 8*size//m; U = Q//2**P; claim = Pack(P, [y//U for y in w]); v = [y//U*U + U//2 for y in w]
    if all(2**beta*J*(y - G*U)//Q == 2**beta*J*(y + G*U)//Q for y in v): break
def Stretch(c, z, Cut):
    for i in 1, 2:
        y = vec(n[i], int)
        for d, phi in enumerate(blocks(times(tA[i], [c] + z), n[i]), 1): y = each(lambda y, phi: y + B[i]**(d-1)*(Cut(i, (phi - qs[i]//B[i]**d*y) % qs[i], qs[i]//B[i]) % B[i]), y, phi)
        z = each(lambda y: y - B[i]**ell[i]*Cut(i, y, B[i]**ell[i]), y)
    return z
def challenge(c, z):
    zs, ok = {0: z}, []; h = lambda j, tau: sum(y % 2 for y in c[j::tau]); keeps = lambda ys, h, W: ok.append(all(h <= y < W - h for y in ys))
    for i, r in radix.items():
        tau, new = 4**(i-3), {}
        for j in range(tau):
            phi = each(lambda y: y % q, times(tA[i], [[0 if k % tau else c[j+k] for k in range(256)]] + zs[j])); keeps([y % DELTA for y in flat(phi)], h(j, tau), DELTA); zeta = blocks(each(lambda y: y//DELTA, phi), n[i])
            for d in range(r): new[j + d*tau] = each(lambda *y: sum(y), *[[shift(part(d, f, tau, r), a*tau) for f in zeta[a]] for a in range(r)]); keeps(flat(new[j + d*tau]), h(j + d*tau, r*tau), p)
        zs = new
    phi = [[y % q for y in flat(times(tA[7], [const(c[j])] + zs[j]))] for j in range(T)]; psi = [[(a - c[j]*y) % Q for a, y in zip(Dot(zs[j]), v)] for j in range(T)]
    for j in range(T): keeps([y % DELTA for y in phi[j]], c[j] % 2, DELTA); keeps([y % (G*U) for y in psi[j]], c[j] % 2*U//2, G*U)
    out = H(1, LE(2, size) + claim + b"".join(LE(3, y//DELTA) for y in flat(phi)) + b"".join(LE(25, y - y % (G*U)) for y in flat(psi)))(T//8)
    return [out[j//8] >> j % 8 & 1 for j in range(T)], all(ok)
def table(nu, C): g = {s: (-s*s/(2*nu)).exp() for s in range(-C, C+1)}; f = {s: 1 + int((2**16 - 2*C - 1)*y/sum(g.values())) for s, y in g.items()}; f[0] += 2**16 - sum(f.values()); return f
def Gauss(nu):
    g = [(-y*y/(2*nu)).exp() for y in range(700)]; theta = [int(2**128*sum(g[i:])/(2*sum(g) - 1)) for i in range(1, 700)]
    return lambda: (lambda u: (-1)**(u % 2)*sum(u//2 < t for t in theta))(num(read(16)))
def masks(y): left = {i: iter(flat(y[1+i])) for i in (1, 2)}; return lambda i, u, W: (u - next(left[i]))//W
V = [[const(1)], s[0], e[1] + s[1], e[2] + s[2]]; L1, L2 = 1 + lam[1]**2, 1 + lam[2]**2; S = var*L1*L2; Gc, Gz = Gauss(var/(4*kappa)), Gauss(var)
inner = lambda a, b: sum(k*sum(map(int.__mul__, flat(f), flat(g))) for k, f, g in zip((kappa*L1*L2, L1*L2, L2, L1), a, b)); N = inner(V, V)
for a in range(len(case["refused"]) + 1):
    read = H(3, seed + bytes.fromhex(case["rnd"]) + LE(2, a)); y = [[[2*Gc() for _ in range(T)] + [0]*128], vec(3, Gz)] + [vec(n[i]*(ell[i] + 1), lambda: Gz() + lam[i]*Gz()) for i in (1, 2)]
    for j, bit in enumerate(bits := challenge(y[0][0], Stretch(y[0][0], y[1], masks(y)))[0]):
        u = num(read(16))*mu/2**128
        if bit:
            move = [[shift(f, j) for f in part_] for part_ in V]; I = inner(y, move); g = lambda k: (-(k*k*N + 2*k*abs(I))/(2*S)).exp(); away = sum(g(k) - g(k+1) for k in range(1, 24, 2))
            back = sum(g(-k) - g(-k-1) for k in range(1, 24, 2)) if -N <= I < N else 1 - away; assert u < away + back
            step = (1 if I >= 0 else -1)*(1 if u < away else -1); y = [each(lambda f, g: f + step*g, f, g) for f, g in zip(y, move)]
    z2 = Stretch(y[0][0], y[1], masks(y)); again, safe = challenge(y[0][0], z2); assert safe == (a == len(case["refused"]))

proof = bytes.fromhex(case["proof"]); M = num(proof[:BODY]); assert proof[BODY:] == claim
def symbol(f):
    global M; F = 0
    for s in sorted(f):
        if F <= M % 2**16 < F + f[s]: M = M//2**16*f[s] + M % 2**16 - F; return s
        F += f[s]
def hinted(i, u, W): rho = u % W; bucket = min(rho, W - 1 - rho)//delta[i]; hint = symbol(HINT[bucket]) if bucket < 32 else 0; return u//W + (-hint if rho < W//2 else hint)
fc, fz = table(var/kappa, 8), table(var, Z); c = [symbol(fc) for _ in range(T)] + [0]*128; z = vec(3, lambda: symbol(fz))
assert [[c], z] == y[:2] and Stretch(c, z, hinted) == z2 and M == 0 and again == bits == [k % 2 for k in c[:T]] and Out(v).hex() == case["output"]
print(f"a literal reading of SPEC.md gives the key, output and proof of vector {len(x)}, in {a + 1} attempts")
