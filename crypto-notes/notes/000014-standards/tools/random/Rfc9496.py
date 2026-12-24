#!/usr/bin/env python3
"""Rfc9496.py SEED COUNT: the scalars, the operations of section 2 and the four cases of SQRT_RATIO_M1 on random
inputs, and the representations of the generators, from Python's integers. The group operations are compared with two Rust crates in vectors/Rfc9496."""
import random, sys
rng = random.Random(int(sys.argv[1]))
x = lambda v, n: "x" + v.to_bytes(n, "little").hex()
p, q = 2**255 - 19, 2**448 - 2**224 - 1
i = pow(2, (p - 1) // 4, p)
groups = (("ristretto255", 32, p, i, 2**252 + 0x14def9dea2f79cd65812631a5cf5d3ed),
          ("decaf448", 56, q, -1, 2**446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d))
# A point that represents each generator, and the points that differ from it by one of order two or four.
gx, gy = 15112221349535400772501151409588531511454012693041857206046113283949847762202, 4 * pow(5, -1, p) % p
bx = 0x4f1970c66bed0ded221d15a622bf36da9e146570470f1767ea6de324a3d3a46412ae1af72ab66511433b80e18b00938e2626a82bc70cc05e
by = 0x693f46716eb6bc248876203756c9c7624bea73736ca3984087789c1e05a0c2d73ad3ff1ce67c39c4fdbd132c4ed7c8ad9808795bf230fa14
hx, hy = 2 * bx * by * pow(bx**2 + by**2, -1, q), (by**2 - bx**2) * pow(2 - bx**2 - by**2, -1, q)
cosets = (("ristretto255", p, [(gx, gy), (-gx, -gy), (i * gy, i * gx), (-i * gy, -i * gx)],
           "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76"),
          ("decaf448", q, [(hx, hy), (-hx, -hy)], "66" * 28 + "33" * 28))
print(f"ristretto255-decode {x(min(i, p - i), 32)} => fail\nristretto255-equals-internal 0 0 0 0 0 0 0 0 => b1")
for _ in range(int(sys.argv[2])):
    for name, r, coset, encoding in cosets:
        scaled = lambda P, z: " ".join(str(c * z % r) for c in (P[0], P[1], 1, P[0] * P[1]))
        P, Q, z, w = rng.choice(coset), rng.choice(coset), rng.randrange(1, r), rng.randrange(1, r)
        print(f"{name}-encode-internal {scaled(P, z)} => x{encoding}")
        print(f"{name}-equals-internal {scaled(P, z)} {scaled(Q, w)} => b1")
        print(f"{name}-equals-internal {scaled(P, z)} {scaled((-Q[0], Q[1]), w)} => b0")
    for name, n, r, nonsquare, l in groups:
        s, w = rng.choice([l - 1, l, rng.randrange(l), rng.randrange(256**n)]), rng.getrandbits(512)
        print(f"{name}-scalar {x(s, n)} => {x(s, n) if s < l else 'fail'}")
        print(f"{name}-scalar-uniform {x(w, 64)} => {x(w % l, n)}")
        root, v = 2 * rng.randrange(1, r // 2), rng.randrange(1, r)
        print(f"{name}-sqrt {x(root * root * v % r, n)} {x(v, n)} => b1 {x(root, n)}")
        print(f"{name}-sqrt {x(root * root * v * pow(nonsquare, -1, r) % r, n)} {x(v, n)} => b0 {x(root, n)}")
        print(f"{name}-sqrt {x(0, n)} {x(v, n)} => b1 {x(0, n)}\n{name}-sqrt {x(v, n)} {x(0, n)} => b0 {x(0, n)}")
        print(f"{name}-decode {x(0, n + rng.choice([-1, 1]))} => fail")
    a, b = rng.randrange(7), rng.randrange(7)
    print(f"ct 7 {a} {b} => b{a % 2}{int(a == b)} {7 - a if a % 2 else a} {a} {b}")
    print(f"slice {x(w, 64)} {a} {a + b} => x{w.to_bytes(64, 'little')[a:a + b].hex()}")
