#!/usr/bin/env python3
"""Usage: ./code.py rfc8032.txt ERRATA 8032 12 > code.vec, where ERRATA is the RFC Editor's page of errata as text
The numbers are a seed and a count. Runs the code of section 6 and Appendix A, read from the text of RFC 8032, on
edge cases, on random inputs and on the signatures of erratum 7031. Appendix A gives the results of section 5, its
classes give the plain equation and section 3, and section 6 gives the operations that begin with 6."""
import random, re, sys
text = re.sub(r"\nJosefsson & Liusvaara.*\n\s*(RFC 8032 +)?EdDSA: .*\n", "\n", open(sys.argv[1]).read())
S, A = {}, {}
exec(text[text.index("## First, some"):text.index("\n7.  Test Vectors")], S)
exec(text[text.index("import hashlib;"):text.index("\nAppendix B.  Library")], A)
rng = random.Random(int(sys.argv[3]))  # the Mersenne Twister
x = lambda s: "x" + bytes(s).hex()
le = lambda s: int.from_bytes(s, "little")
val = lambda f: le(f.tobytes(512))
affine = lambda P: [val(P.x / P.z), val(P.y / P.z)] if P is not None else ["fail"]
CURVES = {"Ed25519": (A["Edwards25519Point"], 2**255 - 19, ["Ed25519", "Ed25519ctx", "Ed25519ph"]),
          "Ed448": (A["Edwards448Point"], 2**448 - 2**224 - 1, ["Ed448", None, "Ed448ph"])}

def attempt(f, *args):
    try:
        return f(*args)
    except ValueError:
        return None

def scheme(name, v):
    X = A[CURVES[name][2][v]]
    return X, X._EdDSA__pure, X._EdDSA__prehash, X._EdDSA__pflag

def verify(name, v, C, pk, M, sig):
    X, pure, PH, flag = scheme(name, v)
    n, library = pure.b // 8, attempt(X.verify, pk, M, sig, C)
    whole = len(pk) == n and len(sig) == 2 * n
    R, P, s = pure.B.decode(sig[:n]), pure.B.decode(pk), le(sig[n:])
    plain = whole and library is not None and R is not None and P is not None and s < pure.l and \
        pure.B * s == R + P * le(pure.H(sig[:n] + pk + PH(M, C), C, flag))
    print(f"{name}-verify {v} {x(C)} {x(pk)} {x(M)} {x(sig)} =>", *("1" if r else "fail" for r in (library, plain)))
    if name == "Ed25519" and v == 0 and not C and whole:
        print(f"6-verify {x(pk)} {x(M)} {x(sig)} =>", "1" if S["verify"](pk, M, sig) else "fail")

def decode(name, s):
    P = CURVES[name][0].stdbase().decode(s)
    print(f"{name}-decode {x(s)} =>", *affine(P))
    if name == "Ed25519" and len(s) == 32:
        print(f"6-decode {x(s)} =>", *[c % S["p"] for c in (S["point_decompress"](s) or [])[:2]] or ["fail"])
    return P

def scaled(K, P, z):
    Q = K(P.x / P.z, P.y / P.z)
    Q.x, Q.y, Q.z, Q.t = Q.x * z, Q.y * z, z, Q.x * Q.y * z
    return Q

def generic(name, v, C, k, bits):
    _, pure, PH, flag = scheme(name, v)
    n, M = pure.b // 8, sum(b << i for i, b in enumerate(bits)).to_bytes(-(-len(bits) // 8), "little")
    def sign(h):
        s = le(pure._PureEdDSA__clamp(h[:n]))
        pk, r = (pure.B * s).encode(), le(pure.H(h[n:] + PH(M, C), C, flag))
        R = (pure.B * r).encode()
        return pk, R + ((r + le(pure.H(R + pk + PH(M, C), C, flag)) * s) % pure.l).to_bytes(n, "little")
    h = pure.H(k, None, None)
    print(f"{name}-generic {v} {x(C)} {x(k)} {x(h)} b{''.join(map(str, bits))} =>",
          *map(x, sign(pure.H(k, C, flag))), x(sign(h)[1]))

def curve(name):
    K, p, names = CURVES[name]
    B, make = K.stdbase(), K.base_field.make
    n, l, v = B.b() // 8, B.l(), rng.choice([i for i in range(3) if names[i]])
    P, Q = (next(P for _ in range(99) if (P := decode(name, rng.randbytes(n - 1) + bytes([rng.choice([0, 128])]))) is not None)
            for _ in range(2))
    z, w, a, k = rng.randrange(1, p), rng.randrange(1, p), rng.randrange(p), rng.getrandbits(rng.randrange(16 * n))
    print(f"{name}-encode", *affine(P), "=>", x(P.encode()))
    root = make(a).sqrt()
    print(f"{name}-sqrt {a} =>", val(root) if root is not None else "fail")
    print(f"{name}-mul {k}", *affine(P), "=>", *affine(P * k))
    sums = scaled(K, P, make(z)) + scaled(K, Q, make(w)), scaled(K, Q, make(w)).double()
    print(f"{name}-formulas", *affine(P), z, *affine(Q), w, "=>",
          *(c for R in sums for c in affine(R) + ([val(R.t / R.z)] if n == 32 else [])))
    X, pure, PH, flag = scheme(name, v)
    sk, M, C = rng.randbytes(n), rng.randbytes(rng.randrange(200)), rng.randbytes(rng.choice([0, 0, 1, 9, 255, 256]))
    h = pure.H(sk, None, None)
    s = le(pure._PureEdDSA__clamp(h[:n]))
    print(f"{name}-scalar {x(sk)} => {s}")
    pk = X.keygen(sk)[1]
    sig = attempt(X.sign, sk, pk, M, C)
    print(f"{name}-sign {v} {x(C)} {x(sk)} {x(M)} =>", x(sig) if sig else "fail")
    assert v or C or n > 32 or (S["secret_to_public"](sk), S["sign"](sk, M)) == (pk, sig)
    verify(name, v, C, pk, M, sig or pk + bytes(n))
    verify(name, v, C, pk, M, bytes([255] * 2 * n))
    decode(name, pk[:-1]), decode(name, pk + b"\0")
    if sig:
        for key, signature in ((pk[:-1], sig), (pk + b"\0", sig), (pk, sig[:-1]), (pk, sig + b"\0")):
            verify(name, v, C, key, M, signature)
        # Points of small order are added to A and to R.
        for _ in range(3):
            T, U = (P * (l * rng.randrange(2**B.c())) for _ in range(2))
            r = rng.randrange(l)
            pk, R = bytes((B * s + T).encode()), bytes((B * r + U).encode())
            verify(name, v, C, pk, M, R + ((r + le(pure.H(R + pk + PH(M, C), C, flag)) * s) % l).to_bytes(n, "little"))
    m, o_p = rng.randbytes(rng.randrange(60)), rng.randrange(256)
    print(f"dom {x([o_p])} {x(m)} =>", x(b"SigEd25519 no Ed25519 collisions" + bytes([o_p, len(m)]) + m),
          x(b"SigEd448" + bytes([o_p, len(m)]) + m))

for name, (K, p, names) in CURVES.items():
    B = K.stdbase()
    n = B.b() // 8
    print(f"{name}-public fail => fail")
    for y in [0, 1, 2, 3, 4, p - 2, p - 1, p, p + 1, p + 3, p + 4, 2**(8 * n - 2), 2**(8 * n - 1) - 1]:
        for sign in (0, 1):
            decode(name, (y + (sign << 8 * n - 1)).to_bytes(n, "little"))
    for a in range(9):
        root = K.base_field.make(a).sqrt()
        print(f"{name}-sqrt {a} =>", val(root) if root is not None else "fail")
    # Each check of verification fails alone: the equation, the range of S, and the decoding of A and of R.
    sk, M, neutral = rng.randbytes(n), b"M", bytes(B.zero_elem().encode())
    pk = bytes(A[name].keygen(sk)[1])
    sig, bad = bytes(A[name].sign(sk, pk, M)), (2).to_bytes(n, "little")
    for key, signature in [(pk, pk + sig[n:]), (pk, sig[:-1] + bytes([sig[-1] ^ 128])), (bad, sig), (pk, bad + sig[n:]),
                           *((neutral, neutral + s.to_bytes(n, "little")) for s in (0, B.l() - 1, B.l())),
                           (neutral, bytes((B * (B.l() - 1)).encode()) + (B.l() - 1).to_bytes(n, "little"))]:
        verify(name, 0, b"", key, M, signature)
    for v in range(3):
        if names[v]:
            generic(name, v, rng.randbytes(3) if (n, v) != (32, 0) else b"", rng.randbytes(n), [rng.randrange(2) for _ in range(11 + v)])
for M, pk, sig in re.findall(r"Test 1\d\d\s+ALGORITHM:\s+Ed25519\s+MESSAGE:\s+(\w+)\s+PUBLIC KEY:\s+(\w+)\s+SIGNATURE:\s+(\w+)",
                             open(sys.argv[2]).read()):
    verify("Ed25519", 0, b"", *map(bytes.fromhex, (pk, M, sig)))
for i in range(int(sys.argv[4])):
    curve(list(CURVES)[i % 2])
