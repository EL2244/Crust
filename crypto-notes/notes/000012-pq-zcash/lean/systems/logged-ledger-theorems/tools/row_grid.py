# Grid search for rows of digits (values of type NRow); exact rationals, the same inequalities as Cert.Leaf and Cert.Node. Prints the rows r31_* and r36_* of Join/RowDefinitions.lean; the number is j in K = 13 j.
from fractions import Fraction as Fr
from math import ceil, log2
eL=[Fr(7072,10000)/2**119,Fr(1,2**125),Fr(316,2**128),Fr(156,2**128),Fr(5401,2**128),Fr(1,2**116),Fr(7072,10000)/2**111]
Q=lambda n:Fr(n,2**128)
S=[(4,[Fr(1,2**143),Q(3),Q(315),Q(730),Q(488),Q(12),Q(12776),Fr(7,10)/2**115],[10,20,14,14,14,9,18,17]),(1,[Fr(1,2**152),Q(3),Q(315),Q(730),Q(4744),Fr(81,100)/2**112],[10,19,14,14,17,20])]
eA=[Fr(1,2**133),Q(6),Fr(9,2**129)];bL=[18]*6+[20];bA=[0,0,0]
BP=[33,96,256,768,2048];NS=2**46
wf=lambda b,c:min(Fr(7071,10000)*2**(4*min(b,c)),Fr(2**255))
def ev(K,ch,cp,T,dg,cm,a,e,xL,sL,xN,sN,D,t,F=Fr):
    pL,p,ps=ch*T/F(wf(dg,cp)),ch*T/F(wf(64,cp)),ch*T/F(wf(cm,cp));v=D+2*e;wh=F(ceil((1+Fr(v,e+1))*100))/100;th=F(Fr(32,33))
    def rd(x,s,al):
        w=[F(y)/(y-1) for y in x];L=[x[0]*64,x[1]*K,x[2]*64*K]
        u=[max(6,ceil(F(Fr(84,100))*w[j]/(s[j]*al)+3)) for j in range(3)]
        return u,sum(L[j]*u[j] for j in range(3)),sum(w[j]*u[j]**2 for j in range(3))/2/2**128
    gL=8*pL+(t+2)*wh*p;gN=43*p;uL,nL,zL=rd(xL,sL,8*a);HL=zL+nL*(pL+2*gL-4*pL+(1+v+128)*ps)
    R=[rd(xN,sN,a*(1-th)*b/(1+a*th*b)) for b in BP];H0=lambda r:r[2]+r[1]*4*gN;H1=lambda r:r[2]+r[1]*gN
    r=(lambda y:(lambda k:ceil(y/k)*k)(Fr(2)**(int(log2(y))-14))) if F is Fr else (lambda y:y*1.0002)
    Pm=a*th*2**14;M=r(max([HL,H0(R[-1])]+[H0(R[j])+H1(R[j])*a*th*BP[j+1] for j in range(len(BP)-1)]));G=[r(max(cb*M,(cb-1)*M+H0(R[-1])+H1(R[-1])*Pm)) for cb,_,_ in S]
    m=r(max([8*(F(eL[i])+pL+(i==0)*wh*65536*p+(i==6)*(v+1)*ps)/2**bL[i] for i in range(7)]+[((cb+a*2**14)*(F(eN[i])+p+(i==0)*65536*p)+(i==1)*g)/2**bN[i] for (cb,eN,bN),g in zip(S,G) for i in range(len(bN))]+[(F(eA[i])+pL+(i==0)*wh*1024*p+(i==2)*129*ps)/2**bA[i] for i in range(3)]))
    wb=ceil(max(wh,1+a*2**14))
    return 3*T*T/2**257+(1+NS*wb)*(pL+p)+NS*wb*p+2*ps+T*m,uL,[x[0] for x in R],M,G,m,wb,wh
SH=[((4,2,2),(4,9,87)),((2,2,2),(5,11,84)),((4,4,2),(7,10,83)),((4,2,2),(3,6,91)),((64,32,8),(31,32,37)),((4,2,2),(6,12,82)),((8,4,2),(8,12,80)),((8,4,2),(3,5,92)),((16,8,2),(16,20,64)),((16,8,3),(22,24,54)),((32,16,4),(28,29,43)),((128,64,32),(33,33,34))]
A=[Fr(k,2**j) for j in range(5,14) for k in(8,9,10,11,12,13,14,15)]
q=lambda y:'%d / 2 ^ %d'%(y.numerator,y.denominator.bit_length()-1) if y.denominator>1 else str(y.numerator)
fl=lambda s:[k/100 for k in s]
def job(z):
    K,ch,cp,D,t,dg,cm,g,z0=z;lo,hi=z0-1,z0+4;best=None
    while hi-lo>1:
        b=(lo+hi)//2;T=Fr(ceil(2**(b%10/10)*10000),10000)*2**(b//10)
        c=min((ev(K,ch,cp,float(T),dg,cm,float(a),e,xL,fl(sL),xN,fl(sN),D,t,float)[0],a,e,xL,sL,xN,sN) for a in A for e in(40,100,250,400,700) for xL,sL in SH for xN,sN in SH)
        _,a,e,xL,sL,xN,sN=c;o=ev(K,ch,cp,T,dg,cm,a,e,xL,[Fr(k,100) for k in sL],xN,[Fr(k,100) for k in sN],D,t)
        go=Fr(ceil(o[0]/g*2**12),2**12)*g
        if go+ch*T/2**127+11*(T+1)**2/2**256+Fr(1,2**69)<=g: lo=b;best=(c,o,go)
        else: hi=b
    (_,a,e,xL,sL,xN,sN),(tot,uL,uN,M,G,m,wb,wh),go=best;b=lo
    rd=lambda x,s:'⟨%d, %d, %d, %s, %s, %s⟩'%(*x,*fl(s))
    return 'noncomputable def r%d_%d_%d%s : NRow := ⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %s, %s, (%d, %d, %d), %s, %s, %s, %s, %s, %s, %s * 2 ^ %d, %s⟩'%(K//13,cp,ch,'a' if g>.1 else 'b',D,e,t,dg,cm,b,wb,ch,cp,K,rd(xL,sL),rd(xN,sN),*uL,', '.join('(%d, %d, %d)'%tuple(u) for u in uN),float(wh),q(a),q(M),q(G[0])+', '+q(G[1]),q(m),ceil(2**(b%10/10)*10000)/10000,b//10,q(go)+', '+q(g))
if __name__=='__main__':
    import multiprocessing as mp
    h,l=Fr(1,2),Fr(1,2**20)      # z: start of the window of levels searched, in tenths of a bit
    J=[(K,ch,cp,6593,40,60,62,g,z) for K in(403,468) for ch,cp,g,z in((4,64,h,1153),(4,64,l,1040),(4,60,h,1100),(4,60,l,1004),(1,64,h,1163),(1,64,l,1048),(1,60,h,1110),(1,60,l,1014)) if K<468 or ch>1]
    with mp.Pool() as p:
        for s in p.imap(job,J): print(s,flush=True)
