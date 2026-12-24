# ML-DSA from the OpenSSL 4.0 inside Python's cryptography package. Times include about 2 us of Python.
import time, json
from cryptography.hazmat.primitives.asymmetric import mldsa
def bench(id, f, n=40):
    s=[]
    for _ in range(11):
        t=time.thread_time_ns()
        for _ in range(n): f()
        s.append((time.thread_time_ns()-t)/n)
    s.sort(); print(json.dumps(dict(id=id,ns=s[5],min=s[0],p90=s[9])))
m=bytes(32)
K=mldsa.MLDSA44PrivateKey; k=K.generate(); p=k.public_key(); s=k.sign(m)
assert s!=k.sign(m)  # signing is randomised, so the mean of 200 averages over the rejection loop
bench("mldsa44_keygen",K.generate); bench("mldsa44_sign",lambda:k.sign(m),200); bench("mldsa44_verify",lambda:p.verify(s,m))
