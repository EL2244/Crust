"""Prints tables.h for vrf.c."""
from ref import *
p = VRF("1"); q = p.q; (E1, B1, L1, K1, STEP1), (E2, B2, L2, K2, STEP2) = p.layers; W0, W1, W2, W3 = p.w
PRIME, BODY, WEIGHT, ZMAX, MU, SS, PK = q, p.body, p.weight, p.Z, p.mu, p.S, sum(32*n*(m-1).bit_length() for n, m in zip(p.rows, p.mod))
for k in "E1 B1 L1 K1 STEP1 E2 B2 L2 K2 STEP2 W0 W1 W2 W3 PRIME BODY WEIGHT ZMAX MU SS PK".split(): print("#define", k, globals()[k])
def put(name, x): print("static const", name, "=", str(x).translate(str.maketrans("[]", "{}", "'")) + ";")
QINV = pow(q, -1, 2**52); print("#define QINV", hex(QINV))
def ifma(w): w = w*2**52 % q; return [hex(w), hex(w*QINV % 2**52)]
def plain(w): return [f(w*2**k % q, 2**27) for k in (27, 59) for f in (int.__mod__, int.__floordiv__)]
def words(t): return [[hex(x % 2**64), hex(x >> 64)] for x in t]
psi = next(r for r in (pow(g, (q-1)//512, q) for g in range(2, 99)) if pow(r, 256, q) == q-1)
for line, kind, n, form, bits in ("#ifdef __AVX512IFMA__", "u64", 2, ifma, 52), ("#else", "unsigned", 4, plain, 54):    # a sum of products is divided by 2^bits
    print(line); put(f"{kind} SCALE[{n}]", form(2**bits*pow(256, -1, q)))
    put(f"{kind} ROOTS[2][256][{n}]", [[form(pow(psi, s*int(f"{i:08b}"[::-1], 2), q)) for i in range(256)] for s in (1, -1)])
print("#endif")
put("u64 GC[][2]", words(2*x for x in p.Gc)); put("u64 GZ[][2]", words(2*x for x in p.Gz)); put("u64 DECAY[][2]", words(int(2**128*mp.exp(-mp.mpf(2)**i/2/p.S)) for i in range(34)))
put("int FC[]", p.Fc); put("int FZ[]", p.Fz); put("int HINT[][3]", HINT)
