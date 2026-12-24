#!/usr/bin/env python3
# staggered_hints.py n k a L tp t e0 mu ep lb
# Prints the untrusted tables and scalars of one certificate for the staggered test with one sample of degree t; the Lean kernel checks them.
# n points, dimension k, agreement a, field of 2^L elements, modulus degree tp; logarithms are integers in units of 1/4096 bit.
import sys, numpy as np
from fractions import Fraction as Fr
from math import comb, log2
sys.set_int_max_str_digits(0); B=4096
cl=lambda x:(-(-x.numerator//x.denominator)-1).bit_length()
class H:
  def __init__(S,n,k,a,L,tp,t,e0,mu,ep,lb):   # e0, mu, ep in hundredths of bits, beta = 2^-lb
    S.__dict__.update(locals()); d=S.d=k-1; m=S.m=a-d; q=1<<L; l0=-(-e0//100); lmu=-(-mu//100); le_=-(-ep//100)
    F=[0]
    for i in range(1,a+1): F.append(F[-1]+(i**B).bit_length()-1)
    S.F=np.array(F); S.ln=cl(Fr(n)**B); x=Fr(n,64*q); S.en=int((1+x+x*x)**64*2**20)+1; S.le=cl(Fr(S.en,2**20)**B); S.la=max(0,cl(Fr(q*a*a,n*n)))
    S.t0=t0=next(r for r in range(1,m+1) if comb(n,d+r)<<lb+3<=comb(a-r,d)<<(2*L*r))
    S.kt=le_+8+(t0*t0).bit_length(); S.r1=1+max(r for r in range(t0) if S.ln*r+B*S.kt>F[r]+B*L*r)
    s,u=np.meshgrid(np.arange(t0),np.arange(t0),indexing='ij'); ok=s+u<t0; s=np.where(ok,s,0); u=np.where(ok,u,0); lc=(t0*t0).bit_length()
    hb=(2*L*t-2-log2(2*d+3*t0+1)-3*lb-e0/100-3.7)/3; S.h1=max(0,int(hb)-40); S.h2=lb+1+lc; S.h3=max(lmu+6,le_+7+t0.bit_length())
    j=np.maximum(0,d+2*s+1-t); fe=j<=a-u; j=np.where(fe,j,0); wl=lambda e:S.le+S.ln*u-S.F[u]-B*L*e*(s+u)
    z2=S.z(2,0,s,u); lo0=ok&(~fe|(S.rp(j,a-u)-S.F[a-u]+wl(2)>-B*S.h2)|(wl(1)>-B*S.h3))
    for c in range(0,80):
      low=lo0|ok&(z2>B*(hb-c/4)); S.LU=[int(np.nonzero(r)[0].max())+1 if r.any() else 0 for r in low]; hi=ok&(u>=np.array(S.LU)[s]); S.HS=[sum(2<<int(max(0,x-B*S.h1)//B) for x in z2[i][hi[i]]) for i in range(t0)]
      if sum(S.HS)<=2**(hb-S.h1): break
    S.nl=sum(S.LU); S.a0=max(i for i in range(t0) if S.LU[i])+1
    S.s=np.array([i for i in range(t0) for _ in range(S.LU[i])]); S.u=np.array([x for i in range(t0) for x in range(S.LU[i])]); S.W=int((S.s+S.u).max())+1
    S.om=d+2*S.a0; S.ml=max(S.LU); S.tn=L*t-l0-le_-2*lmu-3-(6*S.om*S.nl*4).bit_length(); S.tf=L*t-l0-le_-lmu-60; S.ws=t-1; S.cap=int(.82*2**(60+l0+le_+lmu-(e0+mu+ep)/100))
  def rp(S,y,M): r=np.maximum(M-y,0); return S.ln*y+S.F[r]+r
  def z(S,e,k,s,u):
    m=np.minimum(2*s+1,S.m-u); M=np.maximum(S.a-u-k,0)
    return np.maximum(0,S.rp(np.maximum(S.d+m-k,0),M)+B*S.L*(2*s+1-m)+1+S.le+S.ln*u-S.F[M]-S.F[u]-B*S.L*e*(s+u))
  def o(S,x):
    on=x<=S.d+S.s; z=S.z(1,x,S.s,S.u); p=np.zeros(S.W,int); np.maximum.at(p,(S.s+S.u)[on],(z+B*S.u)[on]); r=B*np.arange(S.W); p=np.maximum.accumulate(p-r)+r
    return np.where(on,np.maximum(0,S.ln*x+z+p[S.s+S.u]-S.F[min(x,S.a)]-B*S.tn)//(B*S.L)+1,0),p
  def far(S,x,hi):
    o,p=S.o(x); lo=np.minimum(hi,o); l=np.maximum(S.s,lo); ac=l<hi
    if (S.a+2<x+2*hi+S.u)[ac].any(): return None
    M=(S.a+1-x-S.s-S.u)[ac]; h=hi[ac]; w=h-l[ac]; e=np.maximum(0,S.z0[ac]+S.rp(2*h-1-S.s[ac],M)+B*S.la*w-S.F[M]-B*S.L*(h-1)-B*S.tf)//B+1
    if len(e) and e.max()>150: return None
    return sum(int(a)<<int(b) for a,b in zip(w,e)),lo,p
  def grid(S,cap):
    S.z0=S.z(1,0,S.s,S.u); hi,p=S.o(0)
    if hi.max()>=S.ws: return None
    xs=[0];pm=[p];A=0;end=S.d+S.a0
    while (hi>S.s).any():
        st=1;best=None
        while xs[-1]+st<=end:
            r=S.far(xs[-1]+st,hi)
            if r is None or r[0]>cap: break
            best=(st,r); st=st+max(1,st//3) if xs[-1]+st+max(1,st//3)<=end or xs[-1]+st==end else end-xs[-1]
        if best is None: return None
        xs.append(xs[-1]+best[0]); A+=best[1][0]; hi=best[1][1]; pm.append(best[1][2])
    return xs,pm,A
  def solve(S):   # 3*A <= cap
    for c in range(6,40):
        r=S.grid(int(S.cap*2**(-c/3)))
        if r is None: return None
        if 3*r[2]<=S.cap and len(r[0])<64: return r
n,k,a,L,tp,t,e0,mu,ep,lb=map(int,sys.argv[1:]); S=H(n,k,a,L,tp,t,e0,mu,ep,lb); r=S.solve()
if not r: sys.exit('no grid')
xs,pm,A=r; d=k-1; t0=S.t0; F=[int(x) for x in S.F]; m=a-d; up=lambda x:-(-max(x,0)//B)
r2=lambda y1,M,y:max(0,S.ln*y1+F[y]+F[M-y]+M-F[y1]-F[M])
k0=max(up(r2(d+p,a-p,d)) for p in range(min(S.r1,t0))); k1=max(up(2*r2(d+p+2,a-p-2,d)-B*L*p) for p in range(S.r1,min(t0,m-1)))
ka=up(S.ln*a-F[a]); kz=up(r2(d+t0,a-t0,d)); oB=min(t0,max(m-tp,-(-(ka+lb+1)//L)-m))
pk=lambda T:hex(sum(int(x)<<(32*i) for i,x in enumerate(T)))
# per-row sums
g=8; nb=-(-t0//g); s_,u_,z_=S.s,S.u,S.z0; os=[S.o(x)[0] for x in xs]; RB=[0]*nb; hi=os[0]
for x,o in zip(xs[1:],os[1:]):
    lo=np.minimum(hi,o); l=np.maximum(s_,lo)
    for i in np.nonzero(l<hi)[0]:
        M=a+1-x-s_[i]-u_[i]; h=hi[i]; w=h-l[i]; RB[s_[i]//g]+=int(w)<<int(max(0,z_[i]+S.rp(2*h-1-s_[i],M)+B*S.la*w-F[M]-B*L*(h-1)-B*S.tf)//B+1)
    hi=lo
assert sum(RB)==A
print(f'row {L}, {n}, {d}, {a}, {t0}, {S.ln}, {S.le}, {S.la}, {S.ws}, {len(xs)}, {S.W}, {S.tn}, {S.tf}, {S.en}')
print(f'scalars {S.r1} {S.h1} {S.h2} {S.h3} {k0} {k1} {S.kt} {ka} {kz} {S.a0} {oB}')
print('rb',RB); print('rh',[sum(S.HS[g*i:g*i+g]) for i in range(nb)])
for x,T in zip(['FT','LU','XS','PM'],[F,S.LU,xs,np.concatenate(pm)]): print(x,pk(T))
