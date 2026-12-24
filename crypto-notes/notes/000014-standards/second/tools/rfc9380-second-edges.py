#!/usr/bin/env python3
"""rfc9380-second-edges.py rfc9497.txt > ../vectors/Rfc9380Second/text.vec: the isogenies are read from the Lean
file, and random points come from Python's Mersenne Twister."""
import os, random, re, sys
src=open(os.path.dirname(os.path.abspath(__file__))+'/../lean/Standards/Rfc9380Second.lean').read()
def iso(name):
    s=src[src.index('def '+name):]; s=s[:s.index('/--')]
    return [[int(v,0) for v in re.findall(r'0x[0-9a-f]+|\b\d+\b',b)] for b in re.findall(r':= \[(.*?)\]',s,re.S)]
x=lambda s:'x'+s.encode().hex()
print('second.substr',x('ABCDEFG'),2,3,'=>',x('CDE'))
print('second.lengths',2**255-19,128,'=> 255 48 128')
print('second.XMD:SHA-512.ids =>',x('ristretto255_XMD:SHA-512_R255MAP_RO_'),x('decaf448_XMD:SHA-512_D448MAP_RO_'))
print('second.XOF:SHAKE256.ids =>',x('ristretto255_XOF:SHAKE256_R255MAP_RO_'),x('decaf448_XOF:SHAKE256_D448MAP_RO_'))
for f,ok in ((('P256','XOF:SHAKE128','SVDW','RO:V02:FOO01:BAR17'),1),(('P256','XMD:SHA3-256','SSWU','NU'),1),(('P_256','XMD:S','SSWU','RO'),0),(('a'*64,'XMD:S','SSWU','RO'),1),(('a'*65,'XMD:S','SSWU','RO'),0),
  (('P 256','XMD:S','SSWU','RO'),0),(('!~','XMD:S','SSWU','RO'),1),(('\x7f','XMD:S','SSWU','RO'),0),(('P','XMD','SSWU','RO'),0),(('P','XMD:S','SSWU','R'),0),(('P','XMD:S','SSWU','OR'),0),(('P','XMD:S','SSWU','xNU'),0)):
    print('second.id',*map(x,f),'=>',x('_'.join(f)+'_'),'b%d'%ok)
sq=lambda a,p: pow(a,(p-1)//2,p)!=p-1
p=2**255-19; assert not sq(-486662,p)
print('second.curve25519.map 0 => 0 0 b11\nsecond.edwards25519.map 0 => 0 1 b1')
p=2**448-2**224-1; assert not sq(-156326,p)
for u in (0,1,p-1): print(f'second.curve448.map {u} => 0 0 b11\nsecond.edwards448.map {u} => 0 1 b1')
def root(a,p,s):
    r=pow(a,(p+1)//4,p); assert (r*r-a)%p==0; return r if r%2==s else -r%p
for n,p,B,Z in (('P256',2**256-2**224+2**192+2**96-1,0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,-10),('P384',2**384-2**128-2**96+2**32-1,0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef,-12),('P521',2**521-1,0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00,-4)):
    X=B*pow(-3*Z,-1,p)%p; w=root(-pow(Z,-1,p),p,0)
    for u in (0,w,p-w): print(f'second.{n}.map {u} => {X} {root(X**3-3*X+B,p,u%2)} b11')
p=2**256-2**32-977; k=iso('isogenySecp256k1'); print('second.secp256k1.iso',-k[1][1]*pow(2,-1,p)%p,'1 => fail')
p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
k=iso('isogenyG2'); print('second.BLS12381G2.iso',-k[1][2]*pow(2,-1,p)%p,-k[1][3]*pow(2,-1,p)%p,'1 0 => fail')
print('second.identity => fail fail')
# G1 kernel
k=iso('isogenyG1'); A=0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d;B=0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    if P[0]==Q[0] and (P[1]+Q[1])%p==0: return None
    l=((3*P[0]**2+A)*pow(2*P[1],-1,p) if P==Q else (Q[1]-P[1])*pow(Q[0]-P[0],-1,p))%p
    X=(l*l-P[0]-Q[0])%p; return X,(l*(P[0]-X)-P[1])%p
def mul(n,P):
    R=None
    for b in bin(n)[2:]:
        R=add(R,R)
        if b=='1': R=add(R,P)
    return R
z=-0xd201000000010000; n=p+1-(z+1); ev=lambda c,X: sum(a*pow(X,i,p) for i,a in enumerate(c))%p
random.seed(1); found=set()
for _ in range(40):
    X=random.randrange(p)
    if not sq(X**3+A*X+B,p): continue
    P=(X,root(X**3+A*X+B,p,0)); assert mul(n,P) is None
    for e in (121,11):
        T=mul(n//e,P)
        for j in range(1,11):
            U=mul(j,T) if T else None
            if U and ev(k[1],U[0])==0: found.add(U[0])
Z=11
for X in sorted(found):
    print('second.BLS12381G1.iso',X,root(X**3+A*X+B,p,0),'=> fail')
    # x1 = -B/A (1+1/(t^2+t)); x2 = t x1 = -B/A (t^2+t+1)/(t+1)
    c=(-A*X*pow(B,-1,p))%p
    for a,b,d in ((c-1,c-1,-1),(1,1-c,1-c)):
        D=(b*b-4*a*d)%p
        if sq(D,p):
            for s in (0,1):
                t=(-b+root(D,p,s))*pow(2*a,-1,p)%p
                if sq(t*pow(Z,-1,p),p): print('second.BLS12381G1.map',root(t*pow(Z,-1,p),p,0),'=> fail b11')
# psi
mu=lambda a,b:((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def pw(a,e):
    r=(1,0)
    for b in bin(e)[2:]:
        r=mu(r,r)
        if b=='1': r=mu(r,a)
    return r
inv=lambda a: pw(a,p*p-2)
R=[(random.randrange(p),random.randrange(p)) for _ in range(4)]
psi=lambda R:[mu(inv(pw((1,1),(p-1)//3)),pw(R[0],p)),pw(R[1],p),mu(inv(pw((1,1),(p-1)//2)),pw(R[2],p)),pw(R[3],p)]
fl=lambda R:' '.join(str(c) for e in R for c in e)
print('second.psi',fl(R),'=>',fl(psi(R)),fl(psi(psi(R))),fl(psi(psi(R))))
# F.2 on a point of order two
print('# F.2 with F.2.1.1 where g(x1) = 0, which differs from 6.6.2')
done=0
for p in (11,13):
  for A in range(1,p):
    for B in range(1,p):
      for Z in range(2,p-1):
        g=lambda X:(X**3+A*X+B)%p
        if (4*A**3+27*B*B)%p and not sq(Z,p) and all(g(e)!=Z for e in range(p)) and sq(g(B*pow(Z*A,-1,p)),p):
          for u in range(1,p):
            t=Z*u*u%p
            if (t*t+t)%p and done<2+2*(p==13):
              X=-B*pow(A,-1,p)*(1+pow(t*t+t,-1,p))%p
              if g(X)==0:
                done+=1; print(f'second.sswu {p} 0 {Z} {A} {B} {u} => {X} 0\nsecond.sswuStraight {p} 0 {Z} {A} {B} {u} => {t*X%p} 0')
t=open(sys.argv[1]).read()
print('# RFC 9497, A.1.1 and A.2.1: BlindedElement is Blind times the hash of Input')
for a,b,op,g,i in (('A.1.1.','A.1.2.','XMD:SHA-512','ristretto255','ristretto255-SHA512'),('A.2.1.','A.2.2.','XOF:SHAKE256','decaf448','decaf448-SHAKE256')):
    s=t[t.rindex('\n'+a+' '):t.rindex('\n'+b+' ')]
    for I,Bl,E in re.findall(r'Input = (\w+)\s+Blind = ([\w\s]+?)BlindedElement = ([0-9a-f\s]+?)Eval',s):
        c=lambda v:re.sub(r'\s','',v)
        print(f'second.{op}.{g} x{I}',x('HashToGroup-OPRFV1-\0-'+i),f'x{c(Bl)} => x{c(E)}')
