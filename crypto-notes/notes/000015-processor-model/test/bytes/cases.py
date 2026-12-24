#!/usr/bin/env python3
"""cases.py make ARCH LIST SEED each|draw N: N states for each line of LIST, or N cases drawn evenly over the kinds of instruction.
cases.py short ARCH CASES MODEL: the results of the model in short: a digest of the new state, the flags with the mask of those defined, and the access.
cases.py compare LIST CASES SHORT OTHER [ABSENT [MODEL]]: these against the results of a processor or another model.
ABSENT: the result by which OTHER says that it lacks an instruction. MODEL serves to print the cases that differ.
Kinds of instruction that match the pattern SKIP count as lacking."""
import collections, hashlib, itertools, os, random, re, sys
M = 2**64; CODE = 0x12000
def lines(f): return [(l[0], l[1:]) for l in map(str.split, open(f))]
def word(R, b):
    k = R.randrange(10)
    if k < 4: return R.getrandbits(b)
    if k < 6: w = R.choice([8, 16, 32, 64]); return sum(R.choice([0, 1, 2**w - 1, 2**(w-1), 2**(w-1) - 1, R.getrandbits(w)]) << i for i in range(0, b, w))
    if k < 8: return (2**R.randrange(b) + R.choice([-1, 0, 1])) % 2**b
    return R.choice([0, 1, 2**b - 1, R.randrange(70), 2**b - R.randrange(1, 70)])
def state(R, arm, t):
    """Registers that send accesses into the data, most of the time. On AArch64 sp is a multiple of 16."""
    n = 32 if arm else 16; r = [word(R, 64) for _ in range(n)]; v = [word(R, 128) for _ in range(n)]
    if R.random() < .3: r[R.randrange(n)] = r[R.randrange(n)]
    if arm: r[31] &= -16
    if t[0][:3] == 'div' and R.random() < .8: r[2] = R.choice([0, 0, r[2] % 2**R.randrange(1, 64)])
    for k, x in enumerate(t):
        if x[:4] == 'far:' and R.random() < .9: r[int(x[4:])] = R.getrandbits(R.randrange(20, 47)) | 1 << 19
        if x[:2] == 'm:' and (T := [(int(a), int(c), w) for a, c, w in (y.split(':') for y in t[k + 1:])]):
            to = R.choice([0x10000, 0x11ff0, R.randrange(0x11ff0, 0x12000)] + 4 * [R.randrange(0x10000, 0x11ff0) & -R.choice([1, 8, 64])])
            b, c, _ = max(T, key=lambda y: (y[2] == 'x', not (arm and y[0] == 31), y[1] % 2, R.random()))  # the register that is solved for
            part = lambda a, c, w: c * (r[a] if w == 'x' else r[a] % 2**32 - (w == 's') * (r[a] >> 31 & 1) * 2**32)
            left = (to - int(x[2:]) - sum(part(*y) for y in T if y[0] != b)) % M; s = (c & -c).bit_length() - 1
            r[b] = ((left >> s) * pow(c >> s, -1, M) % (M >> s) + (R.getrandbits(s) << 64 - s if s else 0)) & (-16 if arm and b == 31 else -1)
    return '- - %x' % (R.getrandbits(12) & (15 if arm else 0x8d5)) + ''.join(' %x' % x for x in r + v)
def make(arch, lst, seed, how, n):
    R = random.Random(int(seed)); L = [x for x in dict(lines(lst)).items() if 'self' not in x[1]]; K = collections.defaultdict(list)  # a jump to itself never ends
    for x in L: K[x[1][0]].append(x)
    K = list(K.values())
    for h, t in [x for x in L for _ in range(int(n))] if how == 'each' else [R.choice(R.choice(K)) for _ in range(int(n))]: print(h, state(R, arch == 'a64', t))
def digest(x): return hashlib.blake2b(str(x).encode(), digest_size=5).hexdigest()
def rows(*files):
    for x in itertools.zip_longest(*map(open, files)):
        if None in x: sys.exit('lines lost')
        yield [l[:-1] for l in x]
def short(arch, cases, model):
    for c, a in rows(cases, model):
        if a == 'stop': print(a); continue
        u, _, v = a.partition(' | '); ip = int(u.split()[1], 16)
        print('far' if ip == CODE or (2**48 <= ip if arch == 'a64' else 2**47 <= ip < M - 2**47) else digest(u) + ' ' + v)
def compare(lst, cases, short, other, absent='lacks', model='/dev/null'):
    T = dict(lines(lst)); n = collections.Counter(); every = set(); good = set(); lacks = set(); wrong = set(); bad = collections.Counter(); full = open(model)
    for c, a, b in rows(cases, short, other):
        h = c[:c.index(' ')]; t = T[h]; every.add(h); n['cases'] += 1; long = full.readline()[:-1]
        if b in ('lacks', absent) or re.match(os.environ.get('SKIP', '$^'), t[0]): lacks.add(h); continue
        if a in ('stop', 'far'): n[a] += 1; continue
        u, f, mask, at, size = a.split(); p, _, q = b.partition(' | '); g, _, seen = q.partition(' ')
        ok = u == digest(p) and (int(f, 16) ^ int(g, 16)) & int(mask, 16) == 0
        ok = ok and (seen == '-' or {int(z, 16) for z in seen.split(',')[:-1]} == set(range(int(at), int(at) + int(size))))
        n['equal' if ok else 'differ'] += 1; (good if ok else wrong).add(h)
        if not ok:
            bad[t[0]] += 1
            if bad[t[0]] <= 2 and long: print('DIFFER', ' '.join(t), '\n case ', c, '\n model', long, '\n other', b, file=sys.stderr)
    print(f"{len(every)} strings, {len(every - lacks)} run, {len(good | wrong)} compared, {len(wrong)} with a difference, {len({T[h][0] for h in good})} kinds; {n['cases']} cases, {n['equal']} equal, "
          f"{n['differ']} differ, model stops {n['stop']}, target beyond the address space {n['far']}")
    if bad: print('differences:', dict(bad.most_common(40)), file=sys.stderr)
    sys.exit(bool(bad) or not good)
if __name__ == '__main__': globals()[sys.argv[1]](*sys.argv[2:])
