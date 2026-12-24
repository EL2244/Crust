#!/usr/bin/env python3
"""plan.py DIR: writes DIR/plan.ID, the advice for the check of CircuitFiles/Check.lean, for the masked circuits.

It finds the words that hold the fold draws, follows them through the constraints, and orders the words that depend on
them so that each is defined from earlier ones. The check does not trust it."""
import array, collections, sys

D = sys.argv[1]
ONE, Y = 168, [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
def words(name, n=None):
    a = array.array('Q'); b = open(f'{D}/{name}', 'rb').read(n); a.frombytes(b[:len(b) // 8 * 8]); return a

def circuit(i):
    """The constraints, as (kind, row, part, products, form); columns are counted from block 64."""
    w, o, L = words(f'c.{i}'), 8, []
    for s in range(64):
        n, m = w[o], w[o + 1]; e, a, rows = o + 2 + n, 0, []
        for b in w[o + 2:e]:
            rows.append([(w[p], tuple(w[p + 1:p + 4])) for p in range(e + 4 * a, e + 4 * b, 4)]); a = b
        L.append(rows); o = e + 4 * m
    k, tb, z = 1 << w[4], w[5], 256 * w[1]
    M = [[[((x if x // 256 < tb else x + 256 * y) - z, c) for x, c in r] for r in L[s] for y in range(k)]
         + [[(x - z, c) for x, c in r] for r in L[32 + s]] for s in range(32)]
    g = lambda s, r: M[s][r] if r < len(M[s]) else []
    for r in range(16384):
        for kind, ps, c in ((0, [(g(0, r), g(1, r))], g(2, r)), (1, [], g(3, r)), (2, [(g(16 + j, r), g(24 + j, r)) for j in range(8)], g(8, r))):
            ps = [p for p in ps if p[0] and p[1]]
            if ps: yield kind, r, 0, ps, c
            else:
                for j in range(3):
                    f = [(x, (a[j], 0, 0)) for x, a in c if a[j]]
                    if f: yield kind, r, j, [], f

def block():
    w, o, K = words('k', 1 << 23), 0, []
    for q in range(3):
        K.append([list(w[o + 16385 + w[o + r]:o + 16385 + w[o + r + 1]]) for r in range(16384)]); o += 16385 + w[o + 16384]
    return K

def schedule(K, outs):
    """Rows that define the bits of the words outs, each from earlier bits."""
    open_ = lambda y: y % 256 in outs and y != 256 + 191 and y not in done
    done, order, rows = set(), [], collections.defaultdict(list)
    for r in range(16384):
        for y in {y for q in range(3) for y in K[q][r]}: rows[y].append(r)
    todo = list(range(16384))
    while todo:
        r = todo.pop(); new = [y for y in K[2][r] if open_(y)]
        if len(new) == 1 and not any(open_(y) for y in K[0][r] + K[1][r]):
            done.add(new[0]); order.append((r, new[0])); todo += rows[new[0]]
    return order

def plan(i, K, schedules):
    P = list(circuit(i)); cols = lambda p: [x for f in [p[4]] + [f for q in p[3] for f in q] for x, _ in f]
    use = collections.defaultdict(list)
    for n, p in enumerate(P):
        for x in set(cols(p)): use[x].append(n)
    lin = lambda x: [n for n in use[x] if not P[n][3]]
    other = lambda x: [c for c in cols(P[lin(x)[0]]) if c != x] if lin(x) else None
    const = {}
    for n, p in enumerate(P):
        o = [e for e in p[4] if e[0] != ONE]
        if not p[3] and len(o) == 1 and o[0][1] == Y[0]: const[o[0][0]] = (n, sum(e[1][0] for e in p[4] if e[0] == ONE))
    # the header: the calls under the public digest
    head, todo = set(), [other(169)[0] // 256]
    while todo:
        u = todo.pop()
        if u in head: continue
        head.add(u)
        todo += [o[0] // 256 for j in range(168, 180) for o in [other(256 * u + j)] if o and len(o) == 1 and 184 <= o[0] % 256 < 188]
    leaves = sorted(u for u in head if not (len(other(256 * u + 175) or []) == 1 and 184 <= other(256 * u + 175)[0] % 256 < 188))
    msg = [256 * u + j for u in leaves for j in range(168, 176)]
    # id, rank, key, root, accumulator and branch bit, as the advice for the soundness check names them
    w, o, var = words(f't.{i}'), 0, {}
    for _ in range(4): o += 1 + w[o]
    for _ in range(w[o]): var[w[o + 1]] = w[o + 3]; o += 2 + 2 * w[o + 2]
    st, acc = [var[j] for j in range(10)], [var[j] for j in range(10, 300) if j in var]
    pairs = [o for x in msg[10:] for o in [other(x)] if o and len(o) == 2]; n = len(pairs) // 3
    ch = [[min(o, key=lambda c: c % 256 < 184) for o in pairs[3 * e:3 * e + 3]] for e in range(n)]
    pi = [[max(o, key=lambda c: c % 256 < 184) for o in pairs[3 * e:3 * e + 3]] for e in range(n)]
    v = [other(x)[0] if n else x for x in acc[-3:]]
    tri = lambda f: [next(x for x, a in f if a == y) for y in Y]
    e0 = e1 = u_ = S = kap = k = s = a = y = d = mu = []; t = [[]]; final = rT0 = rS = None
    if n:
        final = next(m for m in use[v[0]] if P[m][3])
        # the commitment to the pads: four sums of eight products of single words
        blocks = {c // 256 for t in pi for c in t}
        while True:
            more = {c // 256 for u in blocks for m in lin(256 * u + 184) for c in cols(P[m])}
            if more <= blocks: break
            blocks |= more
        hank = [next(m for m in use[256 * max(blocks) + 184 + q] if P[m][3]) for q in range(4)]
        kap = [P[hank[0]][3][k][0][0][0] for k in range(8)] + [P[hank[q]][3][7][0][0][0] for q in (1, 2, 3)]
        s = [b[0][0] for _, b in P[hank[0]][3]]
        a = [256 * max(blocks) + 184 + q for q in range(4)]
        y = [256 * (s[0] // 256) + 168 + q for q in range(4)]
        k = [next(x for x, _ in P[hank[q]][4] if x not in (a[q], y[q])) for q in range(4)]
        d = [256 * (s[7] // 256) + 184 + q for q in range(4)]
        # the rounds: the product of the point's entry with a message
        rU = [next(m for m in use[pi[e][0]] if len(P[m][3]) == 1 and len(P[m][4]) == 9) for e in range(n)]
        e1 = [tri(P[m][3][0][1]) for m in rU]
        rT = [next(m for m in use[pi[e][0]] if len(P[m][3]) == 1 and len(P[m][4]) == 6 and len(P[m][3][0][1]) == 3
                   and {x for x, _ in P[m][3][0][1]} <= {x for x, _ in P[rU[e]][4]}) for e in range(n)]
        u_ = [tri(P[m][3][0][1]) for m in rT]
        t = [tri([z for z in P[rU[e]][4] if z[0] not in e1[e] + u_[e]]) for e in range(n)] + [tri(P[final][4])]
        e0 = [tri([z for z in P[rT[e]][4] if z[0] not in t[e + 1]]) for e in range(n)]
        S = tri(P[final][3][0][0])
        rT0 = next(m for m in use[t[0][0]] if m != rU[0]); rS = next(m for m in use[S[0]] if m != final)
        mu = [x for _, b in P[rS][3] for x, _ in b]
    # steps: (tag, data, words written, words read)
    steps, wrote = [], set()
    def add(tag, data, outs, ins): steps.append((tag, data, outs, ins)); wrote.update(outs)
    for e in range(n): add(2, [0, e], pi[e], [])
    for j, c in enumerate(kap + k + s): add(3, [j], [c], [])
    for e in range(n):
        for h, c in ((1, e0[e]), (2, e1[e])): add(2, [h, e], c, mu + [x for z in range(e) for x in pi[z] + ch[z]])
    add(2, [3, 0], v, [x for z in range(n) for x in pi[z] + ch[z]])
    add(4, [], [167], [])
    solved, hashed, added = {final}, set(), set()
    for x in [256 * u + j for u in head for j in list(range(166, 180))] + list(range(169, 176)):
        if x not in st + v: m = lin(x)[0]; solved.add(m); add(0, list(P[m][:3]), [x], [c for c in cols(P[m]) if c != x])
    while True:
        size = len(steps)
        for x in sorted(wrote):
            u, j = divmod(x, 256)
            if 166 <= j < 180 and u not in hashed: hashed.add(u); wrote.update(256 * u + j for j in range(184, 188))
            if j in (188, 189) and u not in added: added.add(u); wrote.update(256 * u + j for j in range(190, 193))
            for m in use[x]:
                if m in solved: continue
                p = P[m]; new = [z for z in p[4] if z[0] not in wrote and z[0] != ONE]
                if not p[3]: new = [z for z in new if 166 <= z[0] % 256 < 180]
                if sorted(z[1] for z in new) not in ([Y[0]], sorted(Y)): continue
                out = tri(new) if len(new) == 3 else [new[0][0]]
                solved.add(m); add(0, list(p[:3]), out, [c for c in cols(p) if c not in out])
        if len(steps) == size and not any(166 <= x % 256 < 180 and x // 256 not in hashed for x in wrote): break
    assert all(m in solved for x in wrote for m in use[x]), 'a constraint on a changed word defines nothing'
    classes, mode = {}, {}
    for u in sorted({x // 256 for x in wrote}):
        H, A = u in hashed, u in added
        C = H or any(256 * u + j in wrote for j in range(180, 184))
        ins = list(range(166, 180)) * H + [188, 189] * A
        outs = (list(range(166)) + list(range(184, 188))) * H + [190, 191, 192] * A
        c = classes.setdefault((H, A, C), (len(classes), ins, outs, ins + outs + list(range(180, 184)) * C + list(range(193, 208)), list(range(57, 64)) * C))
        if C and u: mode[u] = const[256 * u + 167]
        add(1, [u, c[0]], [256 * u + j for j in outs], [256 * u + j for j in ins])
    # order the steps
    by = {x: m for m, z in enumerate(steps) for x in z[2]}; order, seen = [], set()
    def visit(m):
        stack = [(m, 0)]
        while stack:
            m, f = stack.pop()
            if f: order.append(m); continue
            if m in seen: continue
            seen.add(m); stack.append((m, 1)); stack += [(by[x], 0) for x in steps[m][3] if x in by and by[x] not in seen]
    for m in range(len(steps)): visit(m)
    steps = [steps[m] for m in order]; by = {x: m for m, z in enumerate(steps) for x in z[2]}
    # the steps that compute the weights, and the entries of the point that each reads
    mask, at = {}, {pi[e][0]: e for e in range(n)}
    def weigh(f):
        r = 0
        for x, _ in f:
            if x in at: r |= 1 << at[x]
            elif x in by and steps[by[x]][0] == 0 and len(steps[by[x]][2]) == 3:
                m = by[x]
                if m not in mask:
                    p = next(P[z] for z in use[x] if list(P[z][:3]) == steps[m][1]); mask[m] = 0
                    for f2 in [[z for z in p[4] if z[0] not in steps[m][2]]] + [g for q in p[3] for g in q]: mask[m] |= weigh(f2)
                r |= mask[m]
        return r
    for f, _ in P[rS][3] if n else []: weigh(f)
    for m in {m for e in range(n) for m in use[pi[e][0]] if P[m][3]} - set(rU + rT if n else []): weigh(P[m][4])
    o = [n]
    put = lambda l: o.extend([len(l)] + list(l))
    for l in pi + ch + e0 + e1 + u_ + t + [v, S, kap, k, s, a, y, d, st, acc, [var[304]]]: put(l)
    for m in (final, rT0, rS): put(P[m][:3] if n else [])
    o.append(len(steps))
    for m, (tag, data, outs, _) in enumerate(steps): o.append(tag); put(data); put(outs); o.append(mask.get(m, 1 << 63))
    o.append(len(classes))
    for c, ins, outs, chg, zero in sorted(classes.values()):
        key = tuple(outs)
        if key not in schedules: schedules[key] = schedule(K, set(outs))
        for l in (ins, outs, chg, zero, [x for z in schedules[key] for x in z]): put(l)
    o.append(len(mode))
    for u, (m, val) in mode.items(): o.extend([u, P[m][0], P[m][1], val])
    array.array('Q', o).tofile(open(f'{D}/plan.{i}', 'wb'))
    print(f'id {i}: point {n}, {len(steps)} steps, {len(by)} words, {len(hashed)} calls, {len(added)} adders, {len(mask)} products of the weights')

K, schedules = block(), {}
for i in map(int, sys.argv[2:] or (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19)): plan(i, K, schedules)
