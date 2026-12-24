#!/usr/bin/env python3
"""Usage: pip install gmpy2==2.3.2 && ./lowest.py e|pi BITS X, such as e 2048 560316 (pi is for RFC 3526)
RFC 7919, Appendix A: lists every x in 1 .. X for which the formula can give a safe prime. It should list X alone.
A candidate is dropped only if p or q = (p - 1) / 2 has a small factor or fails Fermat's test to base 2."""
import sys
from multiprocessing import Pool
import gmpy2

name, b, X = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
gmpy2.get_context().precision = b + 64
c = {'e': gmpy2.exp(1), 'pi': gmpy2.const_pi()}[name]
p0 = 2**b - 2**(b - 64) + int(gmpy2.floor(c * 2**(b - 130))) * 2**64 - 1  # p = p0 + x 2^64

def passes(x):
    p = p0 + x * 2**64
    return gmpy2.powmod(2, p - 1, p) == 1 and gmpy2.powmod(2, p // 2 - 1, p // 2) == 1

if __name__ == '__main__':
    left, l = bytearray([1]) * (X + 1), 3
    while l < 2 * 10**7:
        for r in (0, 1):  # l divides p, or l divides q
            x = int((r - p0) * gmpy2.invert(2**64, l) % l)
            left[x::l] = bytes(len(range(x, X + 1, l)))
        l = int(gmpy2.next_prime(l))
    xs = [x for x in range(1, X + 1) if left[x]]
    with Pool() as pool:
        print(name, b, len(xs), 'after the sieve:', [x for x, ok in zip(xs, pool.map(passes, xs, 16)) if ok])
