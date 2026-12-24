"""Checks the rounded constants of the proof at the extreme values sigma = 1/128, n = 32 and mu = 2,
and evaluates the bounds for n = 128."""
from math import sqrt, log, log2, exp, lgamma
s = 1 / 128; r = sqrt(s); delta = 2.0 ** -22; count = 0
def le(where, a, b):
    global count
    assert a <= b, (where, a, b)
    count += 1
# The simulator
pZ = lambda x: .4 * (1 + 2.5*s*x) * (2 + 10*s*x + 25*s*x*x)
pV = lambda x: .2 * (1 + 5*s*x) * (1 + (1 + 5*s*x) * (1 + 2.5*x + 2.5*s*x))
le("estimator", pZ(1), .93); le("estimator", pV(1), .97)
le("estimator", pZ(2) - pZ(1), .3); le("estimator", pV(2) - pV(1), .66); le("estimator", 2**.25 * 5/3, 2)
le("trial", 1.04**2, 1.1); le("trial", 2/3, min(1 - 2*s, (1 - 3*s) * (1 - s)) * .96**2 / 1.1)
# The weights of the real world
le("W", 1 / (1 - s), 1.01); le("cover", 1 / (1 - 2*s), 1.02)
le("influence (a)", 1 + 3*1.03/126, 1.03); le("influence (b)", (3*2.2 + 1.02)/126 + 2.04, 2.2)
le("b^2", 1 + 1.02**2 * s, 1.01); le("beta", 1.02*s, .008); le("g", 1 / (1 - 3.01*s), 1.025)
le("edge", 7*126/125 + 13*delta, 7.1); le("edge", 14.2 / (1 - delta), 14.3); le("edge", 14.3*1.1, 16)
le("one query", 5.13 / (1 - 2*s), 5.3)
# The real and the simulated weights are close
le("histogram", 1 + 2.0**-31 + 11.61*s, 1.1); le("histogram", 1 + log(4 * 2.0**32), .77*32)
le("histogram", 2 * 1.1**2 * .77, 1.87); le("histogram", 1.87, 1.4**2)
le("stability", sqrt(4 + 6.02**2 * s), 2.1); le("stability", 1.02*1.025*8.02, 9); le("stability", 1.02*1.025*2.1*r, .2)
le("stability", 3.52 + 1.008*9.2, 13)
g0 = 1.016; le("g0", 1 / (1 - 2*s), g0); le("step 1", 1 / (1 - delta) + 1.008/32, 1.04)
le("step 2", 1.01*g0*g0 / (1 - 1.01*s*g0), 1.1); le("step 2", g0*sqrt(1.01) + 1.1*r*1.008, 1.12)
le("step 3", 1.04*1.008, 1.05); le("step 3", 1.04**2, 1.09); le("step 3", 1.05*13*s, .11)
le("step 3", 1.05*1.12/.89, 1.4); le("step 3", 1.09/.89, 1.3)
# The divergence of the two worlds
le("lambda", 1.008*1.04*1.02, 1.07); le("ratio", exp(1.07/64), 1.02)
le("ratio", 1.02 / (1 - 1.01*s), 1.03); le("ratio", .97, .98 / (1 + 1.01*s))
le("rates", .95, (1 - delta) * .992**2 * .975); le("rates", .9, .96*.98 / (1.008*1.025*(1 + delta)))
le("rates", 1.008**2 * 1.025, 1.05); le("rates", 1.008 * (1.02 + 1.008*9*s) * sqrt(2), 1.6)
le("forward", .9, (.96/1.008)**2 / (1 + delta)); le("forward", 1.025*1.04, 1.07)
le("forward", 2.14/sqrt(.95), 2.2); le("forward", 2.2, 1.7*sqrt(2))
le("inverse", 5/6, .9*.97); le("inverse", 1.6/sqrt(.95), 1.7); le("inverse", 1.07/sqrt(.95), 1.1)
le("time", 2.07 * 1.07**2 / 4, .6); le("time", 1.1 + 1/32, 1.2)
le("J", 5.3*sqrt(2) / (1 - 1.01*s), 7.6); le("J", 5.3 / (1 - 1.01*s), 5.4); le("J", .51 * 5.4**2, 15); le("J", 5.4 / (1 - s), 6)
le("H", 1.05 + 21/32, 2); le("B", 7.5 + 12.5*s, 7.6); le("B", 1.008*sqrt(1 + 7.6**2 * s), 1.3); le("B", 7.6**2 + 1.3**2, 64)
le("sum", 4/sqrt(32) + s*(1.6 + 2/1.3), .75); le("sum", 1.03*sqrt(1 + 1.01*s), 1.04)
k = 1.7 + 1.1/sqrt(2)
le("total", 2*k, 5); le("total", 16 * (1.3*k + 1.2/sqrt(2)), 66); le("total", 5*sqrt(.3), 3); le("total", 66*sqrt(.3), 37)
# From matchings to sums of permutations
le("corollary", 2/7 + 1/32, .32); le("corollary", 3*sqrt(.32), 1.7); le("corollary", 40 * 8**1.5, 906)
le("corollary", 40 * (.32*32)**1.5 / 2**8, .2*32); le("one permutation", 3 * 2**1.5, 9)

n = 128; N = 2.0**n
def ours(q):
    return min(3*sqrt(m*n)*(q/N)**1.5 + 40*m**1.5*sqrt(q)/N + exp(log(N) + m*log(1.01*q/N) - lgamma(m + 1))
               for m in range(2, n + 1))
def kim(q):  # ePrint 2026/2092, Theorem 3
    return 11*(n*q/N)**1.5 + 11*sqrt(n)*q**2.5/N**2
def gunsing(q):  # ePrint 2023/840, Corollary 1
    return sqrt(9*n*q**3)/N + 2*q/N + 59*q**3/N**2
def last(holds):
    return max(k / 10 for k in range(400, 1211) if holds(2 ** (k / 10)))

if __name__ == "__main__":
    print(count, "inequalities hold")
    for name, bound in ("Gunsing et al.", gunsing), ("Kim", kim), ("this note", ours):
        print(f"n = 128, {name}: below 0.1 up to 2^{last(lambda q: bound(q) < .1)} queries")
    print(f"our bound at 2^121 queries: {ours(2.0**121):.4f}")
    print(f"Kim's bound is the smaller one up to 2^{last(lambda q: kim(q) < ours(q))} queries")
