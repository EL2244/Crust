# Local search for rows of digits with the error of the seal inside the maximum. Prints: bound met, bound / level, the row (s35_*, s36_*; the number is j in K = 13 j).
import random,math
from fractions import Fraction as Fr
from math import ceil
from row_grid import ev,q
def norm(s):
    t=sum(s); s=[max(1,round(1000*x/t)) for x in s]; s[2]=1000-s[0]-s[1]; return s
def job(z):
    K,ch,cp,g,b=z; random.seed(1)
    T=Fr(ceil(2**(b%10/10)*10000),10000)*2**(b//10)
    f=lambda c:ev(K,ch,cp,float(T),60,62,c[0]/2**14,c[1],c[2],[k/1000 for k in c[3]],c[4],[k/1000 for k in c[5]],6593,40,float)[0]
    best=None
    for st in ([2048,40,(4,2,2),[60,120,820],(16,8,2),[160,200,640]],[208,400,(2,2,2),[50,110,840],(2,2,2),[50,110,840]],[100,40,(4,2,2),[60,120,820],(32,16,4),[280,290,430]]):
        c=st;v=f(c)
        for it in range(6000):
            d=[c[0],c[1],list(c[2]),list(c[3]),list(c[4]),list(c[5])]
            for _ in range(random.choice((1,1,2,3))):
                k=random.randrange(6)
                if k==0: d[0]=max(1,round(d[0]*math.exp(random.gauss(0,.08))))
                elif k==1: d[1]=min(1450,max(1,round(d[1]*math.exp(random.gauss(0,.15)))))
                elif k in(2,4):
                    j=random.randrange(3); d[k][j]=min(128,max(2,d[k][j]+random.choice((-2,-1,1,2))))
                else: d[k]=norm([x*math.exp(random.gauss(0,.1)) for x in d[k]])
            if min(d[3])<1 or min(d[5])<1: continue
            w=f(d)
            if w<=v: c,v=d,w
        if best is None or v<best[0]: best=(v,c)
    c=best[1]; a=Fr(c[0],2**14)
    o=ev(K,ch,cp,T,60,62,a,c[1],c[2],[Fr(k,1000) for k in c[3]],c[4],[Fr(k,1000) for k in c[5]],6593,40)
    tot,uL,uN,M,G,m,wb,wh=o; go=Fr(ceil(tot/g*2**16),2**16)*g
    x=go+ch*T/2**127+11*(T+1)**2/2**256+Fr(1,2**69)
    rd=lambda x,s:'⟨%d, %d, %d, %s, %s, %s⟩'%(*x,*[k/1000 for k in s])
    return '%s %.5f '%(x<=g,x/g)+'noncomputable def s%d_%d_%d%s : NRow := ⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %s, %s, (%d, %d, %d), %s, %s, %s, %s, %s, %s, %s * 2 ^ %d, %s⟩'%(K//13,cp,ch,'a' if g>.1 else 'b',6593,c[1],40,60,62,b,wb,ch,cp,K,rd(c[2],c[3]),rd(c[4],c[5]),*uL,', '.join('(%d, %d, %d)'%tuple(u) for u in uN),float(wh),q(a),q(M),q(G[0])+', '+q(G[1]),q(m),ceil(2**(b%10/10)*10000)/10000,b//10,q(go)+', '+q(g))
if __name__=='__main__':
    import multiprocessing as mp
    h,l=Fr(1,2),Fr(1,2**20)
    J=[(K,ch,cp,g,b) for K in (455,468) for ch,cp,g,bs in ((1,64,h,(1164,1165)),(1,64,l,(1049,1050)),(1,60,h,(1111,1112)),(1,60,l,(1014,1015)),(4,64,h,(1154,1155)),(4,64,l,(1040,1041)),(4,60,h,(1101,1102)),(4,60,l,(1004,1005))) for b in bs]
    with mp.Pool() as p:
        for s in p.imap(job,J): print(s,flush=True)
