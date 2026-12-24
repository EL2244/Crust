"""Reference implementation of the lattice VRF. It follows SPEC.md section by section, and is not constant time."""
import os, json, hashlib, bisect, itertools, numpy as np, mpmath as mp
mp.mp.prec = 256
J, C = 45045, 8
def le(b): return int.from_bytes(b, "little")
def pack(a, bits): return np.packbits((a.reshape(-1, 1) >> np.arange(bits) & 1).astype(np.uint8), bitorder="little").tobytes()
def unpack(b, bits): return np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, bits) @ (1 << np.arange(bits))
def rot(f, j): return np.concatenate([-f[..., 256-j:], f[..., :256-j]], -1)            # X^j times f
TWIST = np.exp(1j*np.pi*np.arange(128)/256)
def spectrum(a):
    """Transforms of the 12-bit limbs of a matrix over R. Sums of products stay below 2^42, so doubles round to the exact integers."""
    n = int(abs(a).max()).bit_length()//12 + 1; limbs = [a >> 12*i & (4095 if i < n-1 else -1) for i in range(n)]
    return [np.fft.fft((x[..., :128] + 1j*x[..., 128:])*TWIST).transpose(2, 0, 1).copy() for x in limbs]
def product(A, zs, q):
    """A.z modulo q for each z in zs, where A is a spectrum."""
    Z = spectrum(zs.transpose(1, 0, 2)); out = 0
    for d in reversed(range(len(A) + len(Z) - 1)):
        x = np.fft.ifft(sum(A[d-i] @ z for i, z in enumerate(Z) if 0 <= d-i < len(A)).transpose(2, 1, 0))/TWIST
        out = ((out*64 % q)*64 + np.rint(np.concatenate([x.real, x.imag], -1)).astype(np.int64)) % q
    return out

class Stream:
    def __init__(s, h): s.h, s.buf, s.at = h, b"", 0
    def read(s, n):
        s.at += n
        if s.at > len(s.buf): s.buf = s.h.digest(2*s.at)
        return s.buf[s.at-n:s.at]
    def uniform(s, q, *shape):
        bits = (q-1).bit_length(); size = (bits+7)//8; n = 256*int(np.prod(shape)); out = np.zeros(0, np.int64)
        while len(out) < n:
            x = np.frombuffer(s.read(size*(n - len(out))), np.uint8).reshape(-1, size) @ (1 << 8*np.arange(size)) % 2**bits; out = np.r_[out, x[x < q]]
        return out.reshape(*shape, 256)
    def ternary(s, n): return s.uniform(255, n) % 3 - 1
    def weight(s, n, w):
        out = []
        for left in range(256*n, 0, -1):
            r = le(s.read(24)); take = (r >> 1)*left >> 191 < w; w -= take; out.append(take*(1 - 2*(r & 1)))
        return np.array(out).reshape(n, 256)
    def gauss(s, table, n, coin=16):
        up = table[::-1]; rs = [le(s.read(coin)) for _ in range(n)]
        return np.array([(len(up) - bisect.bisect_right(up, r >> 1))*(1 - 2*(r & 1)) for r in rs])

def tails(var, coin=16):
    t = list(itertools.accumulate(2*mp.exp(-x*x/(2*var)) for x in range(1000, 0, -1)))
    return [y for y in (int(2**(8*coin - 1)*x/(1 + t[-1])) for x in t[::-1]) if y]
def cumulative(var, bound):
    r = [mp.exp(-x*x/(2*var)) for x in range(-bound, bound+1)]; total = sum(r); f = [1 + int((65536 - len(r))*x/total) for x in r]; f[bound] += 65536 - sum(f)
    return [0, *itertools.accumulate(f)]
HINT = [[0, 65536 - int(mp.nint(65536*mp.ncdf(-mp.mpf(2*i + 1)/16))), 65536] for i in range(32)]
TIGHT = dict(ranks=[3, 4, 9, 44], places=224, coin=20)                                 # what the set of proofs.md, section 9, changes at category 1

class VRF:
    start = 0                                                                          # the coder's first integer; only tests.py changes it
    coin = 16                                                                          # bytes that Gauss and a step of the walk read; 20 in TIGHT
    def __init__(p, name="1", **change):
        vars(p).update(json.load(open(os.path.dirname(os.path.abspath(__file__)) + "/params.json"))[name], **change); v = mp.mpf(p.v)
        p.Q, p.D, p.nmax = 2**p.places, 2**p.delta, (p.places - 2)*p.m//8; p.rank = p.ranks[:2] + [p.ranks[2]]*4 + p.ranks[3:]
        p.mod = [2**x[0] for x in p.layers] + [p.q]*5; p.rows = [n*r for n, r in zip(p.rank[1:], [x[2] for x in p.layers] + p.radices)] + [p.bind]
        p.A = [p.xof(0, bytes([i+1])).uniform(p.mod[i], p.rows[i], p.rank[i]) for i in range(6)]
        p.Gc, p.Gz, p.Fc, p.Fz = tails(v/4/p.kappa, p.coin), tails(v, p.coin), cumulative(v/p.kappa, C), cumulative(v, p.Z)
        K1, K2 = (1 + x[3]**2 for x in p.layers); p.w, p.S = [p.kappa*K1*K2, K1*K2, K2, K1], p.v*K1*K2; p.cache = {}
    def xof(p, tag, data): return Stream((hashlib.shake_128 if p.cat == 1 else hashlib.shake_256)(b"FanOutVRF" + bytes([p.cat, tag]) + data))
    def H(p, pk, x, tag, data=b""): return p.xof(3, pk + len(x).to_bytes(8, "little") + x + bytes([tag]) + data)
    def binding(p, head): return p.xof(2, head).uniform(p.q, p.bind, p.rank[6])

    # Section 3: keys
    def keygen(p, seed):
        r = p.xof(1, seed); s = [r.weight(p.rank[0], p.weight)] + [r.ternary(n) for n in p.rank[1:]]; e = [r.ternary(n) for n in p.rows]; pk = b""
        for i, q in enumerate(p.mod):
            if i < 2: _, b, l, _, _ = p.layers[i]; M = np.concatenate([(q >> b*d)*s[i+1] for d in range(1, l+1)])
            elif i < 6: t, rad = 4**(i-2), p.radices[i-2]; M = np.concatenate([p.D*np.roll(s[i+1], -a*t, -1)*(np.arange(256)//t % rad == 0) for a in range(rad)])
            else: M = 0
            pk += pack((M + e[i] - product(spectrum(p.A[i] if i < 6 else p.binding(pk)), s[i][None], q)[0]) % q, (q-1).bit_length())
        return dict(seed=seed, pk=pk, k=s[6], V=[np.eye(1, 256, dtype=np.int64), s[0], np.r_[e[0], s[1]], np.r_[e[1], s[2]]], s=s, e=e), pk
    def parse(p, pk):
        """The seven matrices [t | A], or None."""
        if pk not in p.cache:
            bits = [(q-1).bit_length() for q in p.mod]; at = [0, *itertools.accumulate(32*n*b for n, b in zip(p.rows, bits))]
            if len(pk) != at[7]: return None
            t = [unpack(pk[at[i]:at[i+1]], bits[i]).reshape(-1, 1, 256) for i in range(7)]
            if any(x.max() >= q for x, q in zip(t, p.mod)): return None
            p.cache = {pk: [spectrum(np.concatenate(x, 1)) for x in zip(t, p.A + [p.binding(pk[:at[6]])])]}
        return p.cache[pk]

    # Section 4: the function and the claim
    def input(p, pk, x): return np.frombuffer(p.H(pk, x, 0).read(32*p.rank[6]*p.places), np.uint8).reshape(-1, p.places//8).astype(float)
    def dot(p, b, zs):
        """The first m coefficients of <b, z> modulo Q, for each z. The sums are exact in doubles."""
        w = [-rot(zs[..., ::-1], i+1).reshape(len(zs), -1).astype(float) @ b for i in range(p.m)]
        return [[sum(int(y) << 8*d for d, y in enumerate(w[i][j])) % p.Q for i in range(p.m)] for j in range(len(zs))]
    def centres(p, claim):
        P = 8*len(claim)//p.m; U = p.Q >> P
        return [(le(claim) >> P*i) % 2**P*U + U//2 for i in range(p.m)], U
    def clear(p, claim):
        v, U = p.centres(claim)
        return all(J*(y - (U << p.g)) >> p.places - p.bits == J*(y + (U << p.g)) >> p.places - p.bits for y in v)
    def prefix(p, w, n): P = 8*n//p.m; return sum(y >> p.places - P << P*i for i, y in enumerate(w)).to_bytes(n, "little")
    def claim(p, w): return next((v for v in (p.prefix(w, n) for n in range(1, p.nmax+1)) if p.clear(v)), None)
    def output(p, pk, x, w): return p.H(pk, x, 2, sum(J*y % p.Q >> p.places - p.bits << p.bits*i for i, y in enumerate(w)).to_bytes(p.m*p.bits//8, "little")).read(32)
    def evaluate(p, sk, x): return p.output(sk["pk"], x, p.dot(p.input(sk["pk"], x), sk["k"][None])[0])

    # Section 5: expansion
    def stretch(p, key, c, z, floor):
        """Layers 1 and 2. floor(layer, block, y, W) stands for the floor of y/W, moved by a mask or a hint."""
        for i, (e, b, l, _, _) in enumerate(p.layers):
            phase = product(key[i], np.r_[c, z][None], 2**e).reshape(l, -1, 256); y = 0
            for d in range(l): y = y + (floor(i, d, (phase[d] - (y << e - b*(d+1))) % 2**e, 2**(e-b)) % 2**b << b*d)
            z = y - (floor(i, l, y, 2**(b*l)) << b*l)
        return z
    def fan(p, key, c, z):
        """Layers 3 to 6: the responses z_j, and whether every floor kept clear of its guard band."""
        zs, safe = z[None], True; odd = lambda t: (c & 1).reshape(-1, t).sum(0)
        for i, r in enumerate(p.radices):
            t = 4**i; cs = np.zeros((t, 1, 256), np.int64); cs[:, 0, ::t] = c.reshape(-1, t).T
            high, low = np.divmod(product(key[2+i], np.concatenate([cs, zs], 1), p.q), p.D)
            zs = high.reshape(t, r, -1, r, t).transpose(3, 0, 2, 1, 4).reshape(r*t, -1, 256)
            h, k = odd(t)[:, None, None], odd(r*t)[:, None, None]
            safe &= bool(((h <= low) & (low < p.D - h)).all() and ((k <= zs) & (zs < p.q//p.D - k)).all())
        return zs[:p.T], safe
    def message(p, key, b, claim, c, z):
        """The first message of the 128 tests, from the output z of stretch."""
        zs, safe = p.fan(key, c, z); c = c[0, :p.T]; cs = np.zeros((p.T, 1, 256), np.int64); cs[:, 0, 0] = c; h = (c & 1)[:, None, None]
        high, low = np.divmod(product(key[6], np.concatenate([cs, zs], 1), p.q), p.D); safe &= bool(((h <= low) & (low < p.D - h)).all())
        size = ((p.q >> p.delta).bit_length() + 7)//8; v, U = p.centres(claim)
        out = [len(claim).to_bytes(2, "little"), claim, high.astype("<u4", order="C").view(np.uint8).reshape(-1, 4)[:, :size].tobytes()]
        for cj, ws in zip(c.tolist(), p.dot(b, zs)):
            for w, y in zip(ws, v):
                phase = (w - cj*y) % p.Q; low = phase % (U << p.g); safe &= cj % 2 == 0 or U//2 <= low < (U << p.g) - U//2
                out.append((phase - low).to_bytes(p.places//8, "little"))
        return b"".join(out), safe
    def challenge(p, pk, x, message): return unpack(p.H(pk, x, 1, message).read(p.T//8), 1)

    # Section 6: the body and verification
    def near(p, i, y, W):
        """Which floors have a hint, the hint's table, and its direction."""
        r = y % W; bucket = np.minimum(r, W - 1 - r)//p.layers[i][4]; at = bucket < 32
        return at, bucket[at].tolist(), np.where(r < W//2, -1, 1)
    def masked(p, state): return lambda i, d, y, W: (y - state[2+i][d*len(y):(d+1)*len(y)])//W
    def encode(p, key, state):
        c, z = state[:2]; symbols = [(p.Fc, y + C) for y in c[0, :p.T].tolist()] + [(p.Fz, y + p.Z) for y in z.ravel().tolist()]; ok = []
        def floor(i, d, y, W):
            true = p.masked(state)(i, d, y, W); at, buckets, way = p.near(i, y, W); bit = (true - y//W)*way
            ok.append(((bit == 0) | (bit == 1) & at).all()); symbols.extend((HINT[k], s) for k, s in zip(buckets, bit[at].tolist())); return true
        p.stretch(key, c, z, floor); N = p.start
        if not all(ok): return None
        for F, s in reversed(symbols): a, r = divmod(N, F[s+1] - F[s]); N = (a << 16) + F[s] + r
        p.last_bits = N.bit_length()
        return N.to_bytes(p.body, "little") if N < 256**p.body else None
    def decode(p, key, body):
        N = le(body)
        def read(F):
            nonlocal N; r = N & 65535; s = bisect.bisect_right(F, r) - 1; N = (N >> 16)*(F[s+1] - F[s]) + r - F[s]; return s
        def floor(i, d, y, W):
            at, buckets, way = p.near(i, y, W); bit = np.zeros_like(y); bit[at] = [read(HINT[k]) for k in buckets]; return y//W + bit*way
        c = np.array([[read(p.Fc) - C for _ in range(p.T)] + [0]*(256 - p.T)]); z = np.array([read(p.Fz) - p.Z for _ in range(256*p.rank[0])]).reshape(-1, 256)
        z2 = p.stretch(key, c, z, floor)
        return None if N else (c, z, z2)
    def verify(p, pk, x, proof):
        key, claim = p.parse(pk), proof[p.body:]
        if key is None or not 1 <= len(claim) <= p.nmax or not p.clear(claim): return None
        got = p.decode(key, proof[:p.body])
        if got is None: return None
        c, _, z = got; message, _ = p.message(key, p.input(pk, x), claim, c, z)
        return p.output(pk, x, p.centres(claim)[0]) if (p.challenge(pk, x, message) == c[0, :p.T] % 2).all() else None

    # Section 7: proving
    def draw(p, coins):
        state = [np.r_[2*coins.gauss(p.Gc, p.T, p.coin), np.zeros(256 - p.T, np.int64)], coins.gauss(p.Gz, 256*p.rank[0], p.coin)]
        for n, (_, _, l, k, _) in zip(p.rank[1:], p.layers): state.append(coins.gauss(p.Gz, 512*n*(l+1), p.coin).reshape(-1, 2) @ [1, k])
        return [y.reshape(-1, 256) for y in state]
    def inner(p, a, b): return sum(w*int((x*y).sum()) for w, x, y in zip(p.w, a, b))
    def odds(p, I, N):
        """The chances of stepping away from the centre of the line, and towards it."""
        g = lambda n: mp.exp(-mp.mpf(n*n*N + 2*n*abs(I))/(2*p.S)); side = lambda s: sum((-1)**(n+1)*g(s*n) for n in range(1, 25)); mu = 1 + mp.mpf(2)**-p.mu
        away = side(1)
        return away/mu, (side(-1) if -N <= I < N else 1 - away)/mu
    def walk(p, V, state, bits, coins):
        for j in range(p.T):
            u = mp.mpf(le(coins.read(p.coin)))/256**p.coin
            if bits[j]:
                move = [rot(y, j) for y in V]; I = p.inner(state, move); away, back = p.odds(I, p.inner(V, V))
                if u >= away + back: return None
                step = (1 if I >= 0 else -1)*(1 if u < away else -1); state = [y + step*d for y, d in zip(state, move)]
        return state
    def prove(p, sk, x, rnd=bytes(32), claim=None, limit=4096):
        pk = sk["pk"]; key, b = p.parse(pk), p.input(pk, x); claim = claim or p.claim(p.dot(b, sk["k"][None])[0]); p.log = []
        first = lambda state: p.message(key, b, claim, state[0], p.stretch(key, state[0], state[1], p.masked(state)))
        for attempt in range(limit if claim else 0):
            coins = p.H(pk, x, 3, sk["seed"] + rnd + attempt.to_bytes(2, "little")); state = p.draw(coins)
            state = p.walk(sk["V"], state, p.challenge(pk, x, first(state)[0]), coins)
            if state is None: p.log.append("walk")
            elif abs(state[0]).max() > C or abs(state[1]).max() > p.Z: p.log.append("bound")
            elif not first(state)[1]: p.log.append("guard")
            elif (body := p.encode(key, state)) is None: p.log.append("code")
            else: return body + claim
