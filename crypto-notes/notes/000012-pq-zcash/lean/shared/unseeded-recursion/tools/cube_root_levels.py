# For each level at the cube-root radius: largest agreement that the queries allow, list bound, cube-root count (exact integers).
# H = history proof, S = service proof, then the four circuit shapes. Run: python3 cube_root_levels.py
from math import log2
def lvl(t,d,g,k,e,b):
    n=t<<d; D=k-1; lo,hi=1,n
    ok=lambda c:((c-1)**t*2**192+e*n**t)*2**b<=2**g*(n**t*2**192)
    while lo<hi:
        c=(lo+hi+1)//2
        if ok(c): lo=c
        else: hi=c-1
    a=lo; den=a**3-D*n*n
    B=(n+1)*n**3//den if den>0 else None
    L=n*(a-D)//(a*a-n*D)
    return a,L,B
for nm,b,L in (('H',160,[(76,16,20,106496),(55,15,18,8192),(46,13,15,512)]),('S',140,[(61,15,19,30720),(44,14,16,2048),(34,13,15,128)])):
    Ln=1
    for t,d,g,k in reversed(L):
        a,l,B=lvl(t,d,g,k,Ln*(t+1),b); print(nm,t,d,g,k,'a',a,'L',l,'B',B,'lg %.2f'%log2(B)); Ln=l
for s in ['13,206,6,14,63,21,4,13,44,18,3,13,33,18','12,204,6,14,55,21,3,12,49,19,3,12,36,18','17,400,7,11,252,20,4,13,64,18,5,11,44,18','14,640,7,10,128,18,5,10,55,14']:
    v=list(map(int,s.split(','))); k=v[1]; L=[v[i:i+4] for i in range(2,len(v),4)]; e=None
    for i in reversed(range(len(L))):
        R,d,t,g=L[i]; a,l,B=lvl(t,d,g,k,t if e is None else e*(t+1),132); print(v[0],t,d,g,k,'a',a,'L',l,'B',B,B and 'lg %.2f'%log2(B)); e=l; k<<=R
