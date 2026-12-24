#!/usr/bin/env python3
# sample_hints.py n k a L D eta w l0 l1 t0 p [mode=iid|trace|classes|single] [tiled=1]
# Prints the untrusted tables and scalars of one certificate for the sample and combination rounds; the Lean kernel checks them.
# n points, dimension k, agreement a, field of 2^L elements, samples of degree D, eta rows, width w,
# errors 2^-l0 and 2^-l1, norm bound t0, p samples.
# mode: iid (uniform samples outside the half-degree subfield), trace (one trace bit fixed), classes (samples drawn by class), single (one uniform sample).
# tiled=1 bounds small terms by rectangles, for large a.
import sys
from math import log
sys.set_int_max_str_digits(0)
v=[x for x in sys.argv[1:] if '=' not in x]; o=dict(x.split('=') for x in sys.argv[1:] if '=' in x)
n,k,a,L,D,eta,wp,l0,l1,t0,p=map(int,v); mode=o.get('mode','iid'); tiled=int(o.get('tiled',0))
d=k-1; lmu=l1+1; lal=l1+3; lt=lmu if eta>1 else 0; kap=L*D
def fl(x,upw):   # mantissa and exponent, rounded up or down
    e=max(0,x.bit_length()-62); m=(-(-x>>e)) if upw else x>>e
    return (m,e)
val=lambda t:t[0]<<t[1]
FU=[(1,0)];FL=[(1,0)];CN=[(1,0)];NU=[(1,0)]   # i! from above and below, C(n,i) and n^i/i! from above
for i in range(a):
    FU.append(fl(val(FU[-1])*(i+1),1)); FL.append(fl(val(FL[-1])*(i+1),0))
    CN.append(fl(-(-val(CN[-1])*max(n-i,0)//(i+1)),1)); NU.append(fl(-(-val(NU[-1])*n//(i+1)),1))
up=lambda x,y,P,q:(x<<max(P-q,0))//(y<<min(max(q-P,0),400))+1
def rt(y1,x,y,z,mx,P,q): return up(CN[y1][0]*FU[y][0]*FU[z][0]*mx,FL[x][0],CN[y1][1]+FU[y][1]+FU[z][1]+P,FL[x][1]+q)
def term(s,u,S):
    m=min(2*s+1,a-d-u); y=d+m; x=a-u; z=x-y; P=L*(2*s+1-m)
    return min(rt(y,x,y,z,1,P,lt+S),rt(y,x,y,z,NU[u][0],P+NU[u][1],L*eta*(s+u)+S))
top=max(term(s,u,0).bit_length() for s in range(t0) for u in range(0,t0-s,max(1,(t0-s)//8)))
S=max(0,top-2*p-100)
g=max(1,t0//40); nb=-(-t0//g)
def low(th,s,s1,u,u1):
    y=d+min(2*s1+1,max(0,a-d-u)); P=CN[y][1]+FU[y][1]+FU[max(0,a-d-u-2*s-1)][1]+L*max(0,2*s1+1-max(0,a-d-u1)); Q=FL[a-u1][1]+S+th
    return P+192<=Q+lt or P+NU[u1][1]+256<=Q+L*eta*(s+u)
def tile(th,s,h,u,w):
    if t0<=s+u: return 0
    if low(th,s,s+h-1,u,u+w-1): return h*w<<th
    if h*w<=1: return term(s,u,S)
    return tile(th,s,h,u,w//2)+tile(th,s,h,u+w//2,w-w//2) if h<=w else tile(th,s,h//2,u,w)+tile(th,s+h//2,h-h//2,u,w)
def rh(b):   # bound on the sum of block b
    if not tiled: return fl(sum(term(s,u,S) for s in range(g*b,g*b+g) for u in range(max(0,t0-s))),1)
    e=fl(max(term(s,u,S) for s in range(g*b,min(t0,g*b+g)) for u in range(0,t0-s,max(1,(t0-s)//8))),1)[1]
    while 1:
        x=tile(e+16*(e>0),g*b,g,0,t0)
        if fl(x,1)[1]<=e+1: return (-(-x>>e),e)
        e=fl(x,1)[1]
RH=[rh(b) for b in range(nb)]
b=p.bit_length(); h=1<<(b-1); big=sum(1 for j in range(1,h) if j+h>p); cl=[(big,kap-b+1),(p-big,kap-b)]
tot=sum(c<<l for c,l in cl); lp=sum(c*l for c,l in cl)
def packed(M):   # z = zn/2^20 and, for each class, t = tn/(2^20 2^k), u = un/(2^20 2^k)
    def f(zn):
        out=[]
        for c,e in cl:
            s=1<<(kap-e); z=zn/2**20; d0=min(M,max(0,int(1/log(z)-wp/s))); ds=range(max(0,d0-2),min(M,d0+3)+1)
            tn=max(-(-((x*s+wp)<<(20+20*x))//zn**x) for x in ds)
            out.append((tn,tn+(wp<<20)+(((wp+2*M*s)<<20)>>L)+1))
        return out
    best=min(range(int(2**20*1.02),int(2**20*2.5),2000),key=lambda zn:(M-2)*log(zn/2**20)+sum(c*log(u) for (c,e),(t,u) in zip(cl,f(zn))))
    return best,f(best)
if mode=='single': off=(1<<20)+3
elif mode=='classes':
    off=max((wp*tot<<20)>>kap,(((wp-1)*tot<<20)>>kap)+((tot<<(20+lt))>>(L*eta*D)))+2
    zn,hh=packed(a-d); print('classes',cl,'total',tot,'z',zn,'t,u',hh)
else:
    N0=(1<<kap)-(1<<(kap//2)) if mode=='iid' else 1<<(kap-1); lp=(N0**p//p**p).bit_length()-1
    off=(D*(p-1)<<19)+max(wp<<20,((wp-1)<<20)+((1<<(20+lt+kap))>>(L*eta*D)))+2; print('sample set',N0)
print(f'lp := {lp}, off := {off}, lτ := {lt}, lmu := {lmu}, lal := {lal}, l0 := {l0}, l1 := {l1}, g := {g}, nb := {nb}, S := {S}')
for t,T in zip(['FU','FL','CN','NU','RH'],[FU,FL,CN,NU,RH]): print(t,''.join('%024x'%(m|e<<64) for m,e in T[::-1]))
