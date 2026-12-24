"""d-sys-transparency's reference code, patched in memory to the 136-bit Ascon keys of analysis/a-cipher-modes. The key enters as (k1, 0, k3, 0, k2), with one byte k3."""
import os; ROOT = os.path.dirname(os.path.abspath(__file__))+"/../.."
import random, sys, types; sys.dont_write_bytecode = True; DIR = ROOT+"/designs/d-sys-transparency/"
def load(name, file, subs, until=None):
    s = open(DIR+file).read(); s = s[:s.index(until)] if until else s
    for a, b in subs: assert a in s, a; s = s.replace(a, b)
    m = sys.modules[name] = types.ModuleType(name); m.__file__ = DIR+file; exec(s, m.__dict__); return m
load("circuits", "circuits.py", [("128", "136"), ("256", "272"), ("x[1], x[2] = add(x[1], k), add(x[2], k[64:])", "x[0], x[4], x[2][:8] = add(x[0], k), add(x[4], k[64:]), add(x[2], k[128:])")], "# ---- AES")
K = load("kt", "ref.py", [("np.ascontiguousarray(k)", "np.ascontiguousarray(np.pad(k, ((0, 0), (0, 24-k.shape[1]))))"), ("x[1:3] ^= k", "x[[0, 4, 2]] ^= k"), ("x[3:] ^= k", "x[3:] ^= k[:2]"),
    ("[:, :16]", "[:, :17]"), ("= 512, 9, 40, R.Ascon()", "= 520, 9, 40, None"), ("Padded(512", "Padded(520"), ("w[192:512]", "w[200:520]"), ("return w[:128]", "return w[:128] + w[192:200]"),
    ("s.k, seed = rand(), rand() & ~1", "s.k, seed = le(os.urandom(17)), rand() & ~1"),
    ("s.k | (s.k & s.k >> 64) << 128 | mid << 192, arr([s.k], 16)", "s.k % 2**128 | (s.k & s.k >> 64) % 2**64 << 128 | s.k >> 128 << 192 | mid << 200, arr([s.k], 17)")])
R, cut, join, add, X = K.R, K.cut, K.join, K.add, K.X
class Mode:
    def F(s, k, h):
        k1, k2, k3 = cut(k, 64, 3); mid = R.fwd(cut(h ^ join((k1, 0, k3, 0, k2), 64), 1, 320), range(6))
        return join(add(R.fwd(mid, range(6, 12)), R.lin(R.LAM, cut(k % 2**128 << 192, 1, 320))), 1), join(mid, 1)
    def call(s, w, mid, h, y):
        first, p, last = [0]*320, cut(h ^ R.RC[0], 1, 320), add(R.keyed_layer(R.SBI, R.lin(R.LAMI, cut(y, 1, 320)), 3, w), R.RC[11])
        for j in range(64):
            a = R.anf([R.SB[join(p[j::64], 1) ^ (k & 5 | (k & 2) << 3)] for k in range(8)]); assert not any(a[5:])
            first[j::64] = [X(m for m, c in zip([1]+w[j:200:64], a) if c >> i & 1) for i in range(5)]
        return add(R.fwd(R.lin(R.LAM, first), (1, 2, 3)), R.back(mid, (5, 4))) + add(R.fwd(mid, (6, 7, 8)), R.back(last, (10, 9)))
K.Ascon.S = Mode(); os.urandom = random.Random(1).randbytes
print("three labels, even and odd:", [K.lookup(K.Ascon(odd), range(3)) for odd in (0, 1)], "; a false label:", K.lookup(K.Ascon(), [0], 1), flush=True)
C, rows, keys = K.instance("ascon", 18); print("rotation of 2^18 labels:", K.list_proof(C, rows, keys), "with", sum(map(len, C.ands)), "AND gates", flush=True); del C, rows
K.directory()
