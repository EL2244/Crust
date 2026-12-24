#!/usr/bin/env python3
"""ref.py and the C prototype verify each other's proofs.     crosscheck.py [variant ...]
Only ref.py's one hash function is replaced, by 'oracle' below, which is thus the specification of the C code's hashing."""
import ctypes, ctypes.util, hashlib, math, random, struct, sys
sys.dont_write_bytecode = True
import numpy as np, run, calc, ref
TAG = {t: bytes([i]) for i, t in enumerate([0, 1, 2, 3, 4, "key", "input", "output", "ring", "node", "coms", "label", "R", "chi"])}
SSL = ctypes.CDLL(ctypes.util.find_library("crypto")); Ptr = ctypes.c_void_p
for f in (SSL.EVP_CIPHER_CTX_new, SSL.EVP_aes_128_ecb, SSL.EVP_aes_256_ecb): f.restype = Ptr
CTX = Ptr(SSL.EVP_CIPHER_CTX_new())

def b(x, n=32): return int(x).to_bytes(n, "little")
def each(xs, n=16): return b"".join(b(x, n) for x in xs)
def shake(n, tag, *parts): return hashlib.shake_128(TAG[tag]+b"".join(parts)).digest(n)
def indexed(n, tag, i, h, data=b""): return shake(n, tag, b(i, 7), b(h), data)
def eight(n, tag, h, data=b""):
    words = np.frombuffer(data, np.uint64)
    return np.array([np.frombuffer(indexed(-(-n//64)*8, tag, a, h, words[a::8].tobytes()), np.uint64) for a in range(8)]).T.tobytes()[:n]
def aes(n, key, start):
    x = np.tile(ref.K([start]), (-(-n//16), 1)); x[:, 0] ^= np.arange(len(x), dtype=np.uint64); at = Ptr(x.ctypes.data)
    assert SSL.EVP_EncryptInit_ex(CTX, Ptr(SSL.EVP_aes_128_ecb() if len(key) == 16 else SSL.EVP_aes_256_ecb()), None, key, None)
    assert SSL.EVP_EncryptUpdate(CTX, at, ctypes.byref(ctypes.c_int()), at, 16*len(x)); return x.tobytes()[:n]

def oracle(P, hashed, n, tag, *a):
    stream = lambda n: eight(n, tag, a[0]) if hashed else aes(n, b(a[0]), TAG[tag][0] << 56)
    if tag in ("key", "input"): return shake(n, tag, *a)
    if tag in ("tree", "leaf"): h, p, seed = a; return indexed(n, "node", p, h, b(seed, 16)) if hashed else aes(n, b(seed, 16), h % 2**128 ^ p << 64)
    if tag == "label": return indexed(n, tag, a[1], a[0], b(a[2], -(-P.l//64)*8))
    if tag in ("R", "chi"): return stream(n)
    if tag == 0:
        _, (ring, x, m, v), salt = a
        return shake(n, 0, struct.pack("8I", 1024, 0, hashed, P.d, len(P.depths), P.b, P.grind, P.T), ring, b(v, 40), b(salt, 16), b(len(x), 8), x, m)
    if tag == 1:
        h, coms, fix, garb = a
        return shake(n, 1, b(h), eight(256, "coms", h, each(coms.values(), 32)), b(ref.join(fix, P.l), -(-P.fixbits//8)), b(ref.join(garb, P.n), 39*P.n))
    if tag == 2: return shake(n, 2, b(a[0]), each(a[1]+a[2]))
    if tag == 3: return shake(n, 3, b(a[0]), each(a[1]))
    return indexed(n, 4, a[1], a[0])

random.seed(1)
for variant in sys.argv[1:] or run.VARIANTS:
    C, p = ctypes.CDLL(run.build(variant, "ringvrf.so", "ringvrf.c", run.SEEDED+"-shared -fPIC")), run.parameters(variant); C.vrf_init()
    P, F, sizes = ref.Proof(p), ref.Ascon(), calc.selector(1024, p["d"])
    P.fixbits = len(P.depths)*P.l; cut, gap = 128+P.fixbits, -P.fixbits % 8       # C pads after the corrections, and ref.py at the end
    ref.xof = lambda *a: oracle(P, "shake" in variant, *a)
    pk, sk, out, proof, loaded = map(ctypes.create_string_buffer, (40, 20, 32, p["bytes"], 48*1025)); C.vrf_keygen(pk, sk)
    i, k, x, m = random.randrange(1024), ref.le(sk.raw), random.randbytes(200), random.randbytes(7); keys = [pk.raw if j == i else random.randbytes(40) for j in range(1024)]
    C.ring_load(loaded, b"".join(keys)); address = lambda s: ctypes.cast(s, Ptr).value
    S = struct.pack("5Q", address(loaded), address(x), len(x), address(m), len(m))
    key, v = F.run(k, x); assert b(key, 40) == pk.raw
    ring, stmt = np.array([ref.words(ref.le(s), 320) for s in keys]), (shake(32, "ring", *keys), x, m, v)
    circuit = lambda k, digits: lambda W: ref.in_table(ring, sizes, digits)(W, F.circuit(W, x, v, k))

    assert C.vrf_prove(proof, sk, S) and proof.raw[:40] == b(v, 40); t = ref.le(proof.raw[40:]); t = t % 2**cut | t >> cut+gap << cut
    assert P.verify(stmt, circuit(None, None), b(t, p["bytes"]-40)) and not P.verify(stmt, circuit(None, None), b(t ^ 1 << 200, p["bytes"]-40))
    t = ref.le(P.prove(stmt, circuit(k, [1 << i//math.prod(sizes[:a]) % n for a, n in enumerate(sizes)])))
    assert C.vrf_verify(out, S, b(v, 40)+b(t % 2**cut | t >> cut << cut+gap, p["bytes"]-40), ctypes.c_size_t(p["bytes"])) and out.raw == shake(32, "output", b(v, 40), x)
    print(f"crosscheck {variant}: ref.py accepts a C proof, and C accepts a proof from ref.py ({p['bytes']} B)", flush=True)
