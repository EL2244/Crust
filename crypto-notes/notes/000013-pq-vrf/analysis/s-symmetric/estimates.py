"""Key search against our AES mode, if its hashed cipher key has only 128 bits."""
from math import log2, lgamma, log
lf = lambda s: lgamma(s+1)/log(2)
print("AES mode: store 2^mem colliding pairs, hash T inputs against them, then search 2^128/mu keys (in AES calls).")
for cost in (1, 6):
    for mem in (0, 20, 40, 60):
        c, mu = min((128+log2(cost*(2**((lf(j)-mem)/j) if j else 0)+1/(2+j)), 2+j) for j in range(20))
        print(f"  hash = {cost} AES, memory 2^{mem}: 2^{c:.1f} at mu = {mu}")
