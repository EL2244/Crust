# Prints the squaring chains, inverse witness and Cantor basis of GF(2^64) modulo x^64 + x^4 + x^3 + x + 1.
f=(1<<64)|27
def cl(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def dm(a):
    q=0
    while a.bit_length()>64:
        s=a.bit_length()-65; q|=1<<s; a^=f<<s
    return a,q
L=[];a=2
for i in range(64):
    r,q=dm(cl(a,a)); L.append((r,q)); a=r
assert a==2
u=L[31][0]; v=u^2; w=1; b=v
for i in range(63):
    b=dm(cl(b,b))[0]; w=dm(cl(w,b))[0]
r,q=dm(cl(v,w)); assert r==1
rows=[]
for i in range(64):
    x=1<<i; y=dm(cl(x,x))[0]^x
    for (yy,xx) in rows:
        if y^yy<y: y^=yy; x^=xx
    if y: rows.append((y,x)); rows.sort(reverse=True)
B=[1];Q=[0]
for i in range(63):
    y=B[-1];x=0
    for (yy,xx) in rows:
        if y^yy<y: y^=yy; x^=xx
    assert y==0
    B.append(x); Q.append(dm(cl(x,x))[1])
print(L[:32]);print(L[32:]);print(u);print(w);print(q);print(B);print(Q)
