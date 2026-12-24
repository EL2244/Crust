"Bytes and soundness of six parameter sets, from the README's algorithms and exact Poisson tails."
from math import ceil, log2, lgamma, log, exp
state = lambda committed, hinted: 128*committed+64*hinted
SHAPE = {"aes-sum": (128+320+4*state(2, 1)+128, 15, 16), "aes-mode": (128+2*state(2, 1)+state(3, 0), 15, 16),
         "ascon": (192+2*320, 9, 40)}
SETS = [("aes-sum", 9, 115, 4962), ("aes-sum", 7, 110, 4415), ("aes-mode", 7, 110, 3799),      # trees, challenge bits, the design's bytes
        ("ascon", 14, 117, 4061), ("ascon", 9, 112, 3455), ("ascon", 7, 109, 3197)]
def excess(mu, lg): return next(x for x in range(ceil(mu)+1, 10**6) if (x*log(mu)-mu-lgamma(x+1)-log(1-mu/(x+1)))/log(2) <= lg)
for name, tau, b, listed in SETS:
    l, d, clear = SHAPE[name]
    masks = 4+(d-1)*(d > 2); size = ceil((128*b+tau*(136+l-128)+masks*(312+128)+b+32)/8)+clear
    B = sum(log2(2**n+2*excess(2**(n-9), -269-n)) for i in range(tau) for n in [(b+i)//tau]); trials = d*2**(128-b)
    print(f"{name:8} {size} (design {listed}); openings 2^{B:.1f}, room to 2^{(384+log2(6))/3:.1f}; no valid counter 2^-{2**32/trials/log(2):.0f}")
print("Theorem 2's constant:", 1+1.01/2**6+32/2**12, " Theorem 4's:", 2+exp(2))
