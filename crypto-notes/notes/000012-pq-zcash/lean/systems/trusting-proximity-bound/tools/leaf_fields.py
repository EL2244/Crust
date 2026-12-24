# The concrete fields of the leaf meet the abstract premises.
def mul(a,b,m,n):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>n&1: a^=m
    return r
def frob(a,k,m,n):
    for _ in range(k): a=mul(a,a,m,n)
    return a
def gcd(a,b):
    while b:
        while a.bit_length()>=b.bit_length(): a^=b<<a.bit_length()-b.bit_length()
        a,b=b,a
    return a
def irr(m,n): return frob(2,n,m,n)==2 and gcd(m,frob(2,n//2,m,n)^2)==1   # n a power of two
def rank(v):
    b=[]
    for x in v:
        for y in b: x=min(x,x^y)
        if x: b.append(x)
    return len(b)
M=1<<128|0x87; th=0xda7b3ea2b391b4698187d87b4f75eff8
P=[1]
for i in range(64): P.append(mul(P[-1],th,M,128))
print('F modulus irreducible',irr(M,128),'; K modulus irreducible',irr(1<<64|0x1b,64),'; theta root',P[64]==P[4]^P[3]^P[1]^1,
 '; rank of 64 powers',rank(P[:64]),'; theta in K',frob(th,64,M,128)==th,'; x not in K',frob(2,64,M,128)!=2)
