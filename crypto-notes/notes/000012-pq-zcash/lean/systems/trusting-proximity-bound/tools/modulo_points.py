# Bits lost at the round of points when each point is a 64-bit number reduced modulo n.
# A level is (lg q, R, n, t, a, j, list size, merge degree); agreement is A = a + (R-1) j.
import glob, os, re
from fractions import Fraction as Q
from math import log1p, log

def loss(lq, R, n, t, a, j, Lp, m):
    A = a + (R - 1) * j
    u = Q(A - 1, n) ** t + Q(Lp * m, 2 ** lq)
    v = ((A - 1) * (Q(1, n) + Q(1, 2 ** 64))) ** t + Q(Lp * m, 2 ** lq)
    return log1p(float(v / u - 1)) / log(2)

BATCH = [(128, 8, 524288, 73, 172701, 206, 1, 1), (128, 4, 196608, 41, 26486, 125, 1, 1),
         (128, 8, 2097152, 69, 673975, 188, 1, 1), (128, 4, 786432, 39, 103282, 224, 1, 1),
         (128, 8, 4194304, 69, 1343317, 794, 1, 1), (128, 4, 1572864, 39, 205835, 459, 1, 1),
         (128, 4, 524288, 28, 29739, 155, 1, 1), (128, 8, 14680064, 70, 5013470, 629, 1, 1),
         (128, 4, 6291456, 38, 820840, 867, 1, 1), (128, 4, 1835008, 28, 110865, 261, 1, 1)]

# the upper levels of the seal, read from the Lean table
SEAL = []
for f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '**', '*.lean'), recursive=True):
    for r in re.findall(r'⟨((?:\d+, ){15})\.\w+ \d+ \d+,', open(f, encoding='utf8').read()):
        lq, R, l, n, k, t, gp, gf, gl, a, j, J, Lp, m, roots = map(int, re.findall(r'\d+', r))
        SEAL.append((lq, R, n, t, a, j, Lp, m))

for name, rows in (('batch', BATCH), ('seal', SEAL)):
    print(name, 'levels', len(rows), 'n a power of two', sum(x[2] & (x[2] - 1) == 0 for x in rows),
          'largest loss %.2e bit' % max(loss(*x) for x in rows))
