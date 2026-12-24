#!/usr/bin/env python3
"""Rfc9420.py SEED COUNT: a group that goes through random operations, on trees kept as arrays and with the primitives
of the packages cryptography and pycryptodome. Each check in the text is met by a message that fails only that check.
Rfc9420.py SEED COUNT passive prints histories for vectors/Rfc9420/mlspp/generate.cpp to verify.
Random choices come from Python's Mersenne Twister."""
import copy, hashlib, hmac, json, random, sys
from Crypto.PublicKey import ECC
from Crypto.Util.asn1 import DerSequence
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305
rng, COUNT, PASSIVE = random.Random(int(sys.argv[1])), int(sys.argv[2]), len(sys.argv) > 3
rand = rng.randbytes

def emit(op, *args, to):
    show = lambda a: (" ".join(map(show, a)) if isinstance(a, (list, tuple)) else "fail" if a is None
                      else "b" + "01"[a] if isinstance(a, bool) else "x" + a.hex() if isinstance(a, bytes) else str(a))
    PASSIVE or print(op, show(args), "=>", show(to))
counted = lambda l: [len(l), l]

# Encodings
u = lambda n, v: v.to_bytes(n)
varint = lambda n: u(1, n) if n < 64 else u(2, n | 1 << 14) if n < 16384 else u(4, n | 2 << 30)
vec = lambda *items: varint(len(s := b"".join(items))) + s
opt = lambda s: b"\0" if s is None else b"\1" + s
u16s = lambda l: vec(*(u(2, i) for i in l))
exts = lambda l: vec(*(u(2, t) + vec(d) for t, d in l))
flip = lambda s: s[:-1] + bytes([s[-1] ^ 1])

# Primitives of the suites 1 and 3
S, AEAD, NK = 1, AESGCM, 16
H = lambda m: hashlib.sha256(m).digest()
mac = extract = lambda k, m: hmac.digest(k, m, "sha256")
def expand(prk, info, n):
    out = t = b""
    while len(out) < n:
        out += (t := mac(prk, t + info + u(1, len(out) // 32 + 1)))
    return out[:n]
pub = lambda sk: X25519PrivateKey.from_private_bytes(sk).public_key().public_bytes_raw()
lx = lambda suite, salt, label, ikm: extract(salt, b"HPKE-v1" + suite + label + ikm)
le = lambda suite, prk, label, info, n: expand(prk, u(2, n) + b"HPKE-v1" + suite + label + info, n)
def derive(ikm):
    sk = le(b"KEM\0\x20", lx(b"KEM\0\x20", b"", b"dkp_prk", ikm), b"sk", b"", 32)
    return pub(sk), sk
def setup(pk, info, ikm):
    enc, sk = derive(ikm)
    dh = X25519PrivateKey.from_private_bytes(sk).exchange(X25519PublicKey.from_public_bytes(pk))
    shared = le(b"KEM\0\x20", lx(b"KEM\0\x20", b"", b"eae_prk", dh), b"shared_secret", enc + pk, 32)
    suite = b"HPKE\0\x20\0\1" + u(2, S)
    context = b"\0" + lx(suite, b"", b"psk_id_hash", b"") + lx(suite, b"", b"info_hash", info)
    secret = lx(suite, shared, b"secret", b"")
    return enc, lambda label, n: le(suite, secret, label, context, n), suite
def encrypt(pk, label, context, pt, ikm):
    enc, key, _ = setup(pk, vec(b"MLS 1.0 " + label) + vec(context), ikm)
    return vec(enc) + vec(AEAD(key(b"key", NK)).encrypt(key(b"base_nonce", 12), pt, b""))
def external_init(pk, ikm):
    enc, key, suite = setup(pk, b"", ikm)
    return enc, le(suite, key(b"exp", 32), b"sec", b"MLS 1.0 external init secret", 32)
verifier = lambda sk: Ed25519PrivateKey.from_private_bytes(sk).public_key().public_bytes_raw()
sign = lambda sk, label, m: Ed25519PrivateKey.from_private_bytes(sk).sign(vec(b"MLS 1.0 " + label) + vec(m))
ewl = lambda s, label, context, n: expand(s, u(2, n) + vec(b"MLS 1.0 " + label) + vec(context), n)
ds = lambda s, label: ewl(s, label, b"", 32)
ref = lambda kind, value: H(vec(b"MLS 1.0 " + kind + b" Reference") + vec(value))
draw = lambda seed, a, b: (bytes([a, b]) + seed + bytes(32))[:32]

class Leaf:
    def __init__(l, **more):
        (l.key, l.priv), l.signer = derive(rand(32)), rand(32)
        l.sig, l.kind, l.source, l.select, l.exts = verifier(l.signer), 1, 1, u(8, 0) + u(8, 2 ** 63), [(1, b"id")]
        l.versions, l.suites, l.extensions, l.proposals, l.credentials = [1, 9], [7, S], [0xff00], [0xff01], [1, 2]
        l.__dict__.update(more)
        l.credential = u(2, l.kind) + (vec(rand(3)) if l.kind == 1 else vec(vec(rand(5)), vec(rand(2))))
        l.resign()
    def body(l):
        return (vec(l.key) + vec(l.sig) + l.credential + u16s(l.versions) + u16s(l.suites) + u16s(l.extensions)
                + u16s(l.proposals) + u16s(l.credentials) + u(1, l.source) + l.select + exts(l.exts))
    def resign(l, group=b"", index=0):
        l.signature = sign(l.signer, b"LeafNodeTBS", l.body() + (vec(group) + u(4, index)) * (l.source > 1))
        return l
    def renewed(l, source, select, group, index, keys=None, **more):
        l = copy.copy(l)
        (l.key, l.priv), l.source, l.select = keys or derive(rand(32)), source, select
        l.__dict__.update(more)
        return l.resign(group, index)
    parent_hash = property(lambda l: l.select[1:] if l.source == 3 else None)
    __bytes__ = lambda l: l.body() + vec(l.signature)

class Parent:
    def __init__(p, key, parent_hash, unmerged):
        p.key, p.parent_hash, p.unmerged = key, parent_hash, unmerged
    __bytes__ = lambda p: vec(p.key) + vec(p.parent_hash) + vec(*(u(4, i) for i in p.unmerged))

class Package:
    def __init__(k, leaf=None, version=1, suite=None, same=False):
        k.leaf, k.version, k.suite = leaf or Leaf(), version, suite or S
        k.init, k.priv = (k.leaf.key, k.leaf.priv) if same else derive(rand(32))
        k.body = u(2, k.version) + u(2, k.suite) + vec(k.init) + bytes(k.leaf) + exts([(0xdada, b"x")])
        k.signature = sign(k.leaf.signer, b"KeyPackageTBS", k.body)
    __bytes__ = lambda k: k.body + vec(k.signature)

# Trees are arrays of 2^(d+1) - 1 nodes.
low = lambda i: (i + 1) & -(i + 1)
children = lambda i: (i - low(i) // 2, i + low(i) // 2)
under = lambda i: range(i - low(i) + 1, i + low(i))
def steps(t, i):
    path, at = [], len(t) // 2
    while at != i:
        on, off = sorted(children(at), key=lambda c: i not in under(c))
        path.insert(0, (at, off))
        at = on
    return path
def resolution(t, i):
    if t[i]:
        return [i] + [2 * l for l in getattr(t[i], "unmerged", []) if 2 * l < len(t)]
    return [n for c in children(i) for n in resolution(t, c)] if i % 2 else []
filtered = lambda t, i: [s for s in steps(t, i) if resolution(t, s[1])]
node = lambda n: opt(n and bytes(n))
def tree_hash(t, i=None):
    i = len(t) // 2 if i is None else i
    if i % 2:
        return H(b"\2" + node(t[i]) + b"".join(vec(tree_hash(t, c)) for c in children(i)))
    return H(b"\1" + u(4, i // 2) + node(t[i]))
def parent_hash(t, p, s):
    gone = p.unmerged
    t = [n and (Parent(n.key, n.parent_hash, [l for l in n.unmerged if l not in gone]) if i % 2 else
                None if i // 2 in gone else n) for i, n in enumerate(t)]
    return H(vec(p.key) + vec(b"" if s in children(len(t) // 2) else p.parent_hash) + vec(tree_hash(t, s)))
def links(t, p):
    return sorted(d for c, s in (children(p), children(p)[::-1]) for d in set(resolution(t, c)) & set(under(c))
                  if t[p] and t[d] and t[d].parent_hash == parent_hash(t, t[p], s)
                  and {2 * l for l in t[p].unmerged} & set(under(c)) == set(resolution(t, c)) - {d})
def tree(t):
    last = max(i for i, n in enumerate(t) if n)
    return vec(*(opt(n and u(1, 1 + i % 2) + bytes(n)) for i, n in enumerate(t[:last + 1])))
def blank(t, i):
    for p, _ in steps(t, i):
        t[p] = None
def free(t):
    if all(t[::2]):
        t += [None] * (len(t) + 1)
    return 2 * t[::2].index(None)
def add(t, leaf):
    i = free(t)
    for p, _ in steps(t, i):
        t[p] = t[p] and Parent(t[p].key, t[p].parent_hash, sorted(t[p].unmerged + [i // 2]))
    t[i] = leaf
    return i
def remove(t, i):
    t[i] = None
    blank(t, i)
    while len(t) > 1 and not any(t[len(t) // 2 + 1::2]):
        del t[len(t) // 2:]

# A proposal is a type and its contents, and a sender is a type and an index.
psk_id = lambda name, nonce: name + vec(nonce)
named = lambda s: b"\1" + vec(s)
resumption = lambda usage, group, epoch: b"\2" + u(1, usage) + vec(group) + u(8, epoch)
def proposal(p):
    kind, v = p
    return u(2, kind) + (bytes(v) if kind < 3 else u(4, v) if kind == 3 else psk_id(*v) if kind == 4 else
                         v if kind == 5 else vec(v) if kind == 6 else exts(v))
sender = lambda s: u(1, s[0]) + (u(4, s[1]) if s[0] < 3 else b"")
reinit = lambda version: (5, vec(b"new") + u(2, version) + u(2, S) + exts([]))
PSKS = {named(b"a"): rand(20), named(b"b"): b"", **{resumption(n, b"old", 5): rand(32) for n in (1, 2, 3)}}
store = lambda psks=PSKS: counted([(name + b"\0", key) for name, key in psks.items()])
def psk_secret(ids):
    secret = bytes(32)
    for i, (name, nonce) in enumerate(ids):
        label = psk_id(name, nonce) + u(2, i) + u(2, len(ids))
        secret = extract(ewl(extract(bytes(32), PSKS[name]), b"derived psk", label, 32), secret)
    return secret

class Group:
    """The public state, the epoch secret, and the private keys of each member."""
    def __init__(g, leaf, extensions):
        g.id, g.epoch, g.t, g.confirmed, g.exts, g.secret, g.suite = rand(5), 0, [leaf], b"", extensions, rand(32), S
        g.keys, g.received, g.interim = {0: [(leaf.key, leaf.priv)]}, [], H(vec(g.tag()))
        emit("createGroup", S, bytes(leaf), leaf.priv, g.id, exts(g.exts), g.secret, to=g.shown(0))
    tag = lambda g: mac(ds(g.secret, b"confirm"), g.confirmed)
    context = lambda g: (u(2, 1) + u(2, g.suite) + vec(g.id) + u(8, g.epoch) + vec(tree_hash(g.t)) + vec(g.confirmed)
                         + exts(g.exts))
    public = lambda g: [g.context(), tree(g.t), g.interim]
    member = lambda g, i: g.public() + [i, counted(g.keys[i]), g.secret]
    shown = lambda g, i: g.public() + [i, ds(g.secret, b"authentication"), g.keys[i]]
    def frame(g, who, signer, kind, body, wire=1, data=b"", epoch=None):
        content = vec(g.id) + u(8, g.epoch if epoch is None else epoch) + sender(who) + vec(data) + u(1, kind) + body
        tbs = u(2, 1) + u(2, wire) + content + g.context() * (who[0] in (1, 4))
        return content, tbs, sign(signer, b"FramedContentTBS", tbs)
    def protect(g, who, wire, content, tbs, auth, body, data, kind, generation=0, padding=b""):
        """The message on the wire."""
        if wire == 1:
            return content + auth + vec(mac(ds(g.secret, b"membership"), tbs + auth)) * (who[0] == 1)
        secret, guard, head = ds(g.secret, b"encryption"), rand(4), vec(g.id) + u(8, g.epoch) + u(1, kind)
        for p, off in reversed(steps(g.t, 2 * who[1])):
            secret = ewl(secret, b"tree", b"left" if off > p else b"right", 32)
        secret = ds(secret, b"application" if kind == 1 else b"handshake")
        for j in range(generation):
            secret = ewl(secret, b"secret", u(4, j), 32)
        nonce = bytes(a ^ b for a, b in zip(ewl(secret, b"nonce", u(4, generation), 12), guard + bytes(8)))
        ct = AEAD(ewl(secret, b"key", u(4, generation), NK)).encrypt(nonce, body + auth + padding, head + vec(data))
        key, nonce = (ewl(ds(g.secret, b"sender data"), l, ct[:32], n) for l, n in ((b"key", NK), (b"nonce", 12)))
        emit("protect-private", S, u(2, 2) + content + auth, len(g.t).bit_length() - 1, ds(g.secret, b"encryption"),
             ds(g.secret, b"sender data"), generation, len(padding), guard, to=(m := head + vec(data) + vec(
                 AEAD(key).encrypt(nonce, u(4, who[1]) + u(4, generation) + guard, head)) + vec(ct))) if not any(padding) else 0
        return head + vec(data) + vec(AEAD(key).encrypt(nonce, u(4, who[1]) + u(4, generation) + guard, head)) + vec(ct)
    def propose(g, who, signer, p):
        """A proposal by reference."""
        content, tbs, signature = g.frame(who, signer, 2, proposal(p))
        g.received.append((u(2, 1) + content + vec(signature), who, p,
                           g.protect(who, 1, content, tbs, vec(signature), None, b"", 2)))
        if p[0] == 2:
            g.keys[who[1]] = g.keys[who[1]] + [(p[1].key, p[1].priv)]
        return len(g.received) - 1
    def commit(g, who, items, path=True, joiner=None, init=None, fault="", seed=None, good=True, operation=1, wire=1,
               rotate=False, now=5):
        """The next state. An item is a proposal or the number of a received one. good says whether the Commit is valid,
        and rotate gives the new leaf another signature key."""
        listed = [g.received[i][1:3] if isinstance(i, int) else (who, i) for i in items]
        refs = vec(*(b"\2" + vec(ref(b"Proposal", g.received[i][0])) if isinstance(i, int) else b"\1" + proposal(i) for i in items))
        of = lambda kind: [(s, p[1]) for s, p in listed if p[0] == kind]
        n, seed, data = copy.copy(g), seed or rand(30), rand(rng.randrange(3))
        n.t, n.keys, n.received, n.epoch = list(g.t), dict(g.keys), [], g.epoch + 1
        for _, e in of(7):
            n.exts = e
        for s, leaf in of(2):
            n.t[2 * s[1]] = leaf
            blank(n.t, 2 * s[1])
        for _, i in of(3):
            2 * i < len(n.t) and remove(n.t, 2 * i)
            n.keys.pop(i, None)
        added = [(add(n.t, k.leaf), k) for _, k in of(1)]
        me = 2 * who[1] if who[0] == 1 else free(n.t)
        template = joiner or g.t[me]
        signer = template.signer
        if rotate:
            template = copy.copy(template)
            template.sig = verifier(new := rand(32))
            template.signer = new
        secrets, update, fresh, way = [bytes(32)], None, [], []
        if path:
            way, secrets = filtered(n.t, me), [draw(fault if isinstance(fault, bytes) else seed, 255, 0)]
            for _ in way:
                secrets.append(ds(secrets[-1], b"path"))
            fresh, above = [derive(ds(s, b"node")) for s in secrets[:-1]], b""
            if fault == "node key":
                fresh[-1] = derive(rand(32))
            blank(n.t, me)
            for (p, off), (key, _) in reversed(list(zip(way, fresh))):
                n.t[p] = Parent(key, above, [])
                above = parent_hash(n.t, n.t[p], off)
            keys = (template.key, template.priv) if fault == "leaf key" else derive(draw(seed, 255, 1))
            n.t[me] = template.renewed(3, vec(flip(above) if fault == "parent hash" else above), g.id, me // 2, keys)
            if fault == "source":
                n.t[me] = template.renewed(2, b"", g.id, me // 2, keys)
            if fault == "leaf signature":
                n.t[me].signature = flip(n.t[me].signature)
            nodes = []
            for a, (p, off) in enumerate(way):
                to = [n.t[r].key for r in resolution(n.t, off) if r not in dict(added)]
                to += to[:1] * (fault == "ciphertexts" and a == len(way) - 1)
                nodes.append(vec(n.t[p].key) + vec(*(encrypt(key, b"UpdatePathNode", n.context(), secrets[a], draw(seed, a, b))
                                                     for b, key in enumerate(to))))
            update = bytes(n.t[me]) + vec(*nodes, *nodes[:fault == "nodes"])
            fresh.insert(0, keys)
        above = lambda i: next(a for a, (_, off) in enumerate(way) if i in under(off))
        for i in n.keys:
            n.keys[i] = (fresh if 2 * i == me else fresh[1 + above(2 * i):] if path else []) + n.keys[i]
        n.keys.setdefault(me // 2, fresh)
        n.keys = {i: [k for k in keys if k[0] in {x.key for x in n.t if x}] for i, keys in n.keys.items()}
        body = refs + opt(update)
        content, tbs, signature = g.frame(who, signer, 3, body, wire, data, g.epoch + (fault == "epoch"))
        n.confirmed = H(g.interim + u(2, wire) + content + vec(signature))
        ids, init = [p for _, p in of(4)], init or ds(g.secret, b"init")
        n.joiner = ewl(extract(init, secrets[-1]), b"joiner", n.context() if n.epoch < 2 ** 64 else b"", 32)
        n.psks, middle = ids, extract(n.joiner, psk_secret(ids))
        n.secret, n.welcome = ewl(middle, b"epoch", n.context(), 32), ds(middle, b"welcome")
        tag = flip(n.tag()) if fault == "tag" else n.tag()
        n.interim, auth = H(n.confirmed + vec(tag)), vec(signature) + vec(tag)
        n.message, n.signer = u(2, wire) + content + auth, me // 2
        n.wire = u(2, 1) + u(2, wire) + g.protect(who, wire, content, tbs, auth, body, data, 3, 1, bytes(3))
        n.new = [(i, k, secrets[above(i)] if path else None) for i, k in added]
        for i, k, secret in n.new:
            n.keys[i // 2] = [(k.leaf.key, k.leaf.priv)] + (fresh[1 + above(i):] if path else [])
        received = vec(*(r[0] for r in g.received))
        if not fault:
            emit("createCommit", S, g.public(), counted(g.keys[who[1]] if who[0] == 1 else []), init, sender(who),
                 signer, refs, received, u(1, operation), store(), [bytes(template), template.signer] if path else None,
                 u(2, wire), data, now, seed, to=[n.message, n.shown(me // 2), [(bytes(k), n.group_secrets(s)) for _, k, s in n.new]] if good else None)
        if others := [i for i in g.keys if i in n.keys and (1, i) != who and 2 * i not in dict(added) and 2 * i != me]:
            i = rng.choice(others)
            emit("processCommit", S, g.member(i), n.message, received, u(1, operation), store(),
                 to=n.shown(i) if (good or now != 5) and not fault else None)
        return n
    def group_secrets(g, secret):
        return vec(g.joiner) + opt(secret and vec(secret)) + vec(*(psk_id(*p) for p in g.psks))
    def info(g, extensions, fault=""):
        tag = flip(g.tag()) if fault == "tag" else g.tag()
        body = g.context() + exts(extensions) + vec(tag) + u(4, g.signer)
        signature = sign(g.t[2 * g.signer].signer if g.t[2 * g.signer] else rand(32), b"GroupInfoTBS", body)
        out = body + vec(flip(signature) if fault == "signature" else signature)
        if not fault:
            emit("createGroupInfo", S, g.member(g.signer), exts(extensions), g.t[2 * g.signer].signer, b"", to=out)
        return out
    def welcomes(g, fault="", good=True, fetched=False, psks=PSKS, suite=None, groups=()):
        """One Welcome for all new members, which the last of them processes."""
        info, seed = g.info([] if fetched is True else [(2, tree(g.t))], fault), rand(30)
        sealed = AEAD(ewl(g.welcome, b"key", b"", NK)).encrypt(ewl(g.welcome, b"nonce", b"", 12), info, b"")
        w = u(2, suite or S) + vec(*(vec(ref(b"KeyPackage", bytes(k))) + encrypt(k.init, b"Welcome", sealed,
            g.group_secrets(s), draw(seed, 0, m)) for m, (_, k, s) in enumerate(g.new))) + vec(sealed)
        if not fault:
            emit("createWelcome", S, info, g.welcome, counted([(bytes(k), g.group_secrets(s)) for _, k, s in g.new]), seed, to=w)
        i, k, _ = g.new[-1]
        emit("processWelcome", S, w, bytes(k), k.priv, k.leaf.priv, store(psks), tree(g.t) if fetched is True else fetched or None,
             counted(groups), to=g.shown(i // 2) if good and not fault else None)
        return w
    def rekeyed(g, **changes):
        """The same Commit as a dishonest sender could present it to new members."""
        n = copy.copy(g)
        n.__dict__.update(changes)
        middle = extract(n.joiner, psk_secret(n.psks))
        n.secret, n.welcome = ewl(middle, b"epoch", n.context(), 32), ds(middle, b"welcome")
        n.interim = H(n.confirmed + vec(n.tag()))
        return n
    def join(g, leaf, items=(), show=True, **more):
        """An external Commit."""
        seed, key = rand(30), derive(ds(g.secret, b"external"))[0]
        enc, init = external_init(key, draw(seed, 0, 0))
        if show:
            emit("prepareExternalCommit", S, g.info([(4, vec(key))]), tree(g.t), seed, to=g.public() + [vec(enc), init])
        return g.commit((4, 0), [(6, enc), *items], joiner=leaf, init=init, **more)

OUTSIDER = rand(32)
SENDERS = (5, vec(vec(rand(32)) + u(2, 1) + vec(b"0"), vec(verifier(OUTSIDER)) + u(2, 1) + vec(b"1")))
nonce = lambda: rand(32)

def history(epochs, most, lopsided=False):
    """lopsided begins with a Commit that blanks the left half of the tree, so that no path reaches the root."""
    g, record = Group(Leaf(), [SENDERS]), None
    for e in range(epochs):
        who, *rest = rng.sample(sorted(g.keys), len(g.keys))
        rest = [i for i in rest if not record or i != record[0]]
        if record and who == record[0]:
            who, *rest = rest
        items, need = [], False
        if lopsided and e < 2:
            n = g.commit((1, 2 * e), [(3, 0), (3, 1)] if e else [(1, Package()) for _ in range(3)])
        elif e > 1 and rng.random() < .2 and len(g.keys) < most:
            g.signer = who
            n = g.join(Leaf(), [(3, rest.pop())][:rng.randrange(2)] if rest else [])
        else:
            for _ in range(min(rng.randrange(3) + (e == 0), most - len(g.keys))):
                k = Package(Leaf(kind=1 if PASSIVE else rng.randrange(1, 3)))
                items.append(rng.choice([lambda: (1, k), lambda: g.propose((3, 0), k.leaf.signer, (1, k)),
                                         lambda: g.propose((2, 1), OUTSIDER, (1, k))])())
            while rest and rng.random() < .4:
                i, need = rest.pop(), True
                items.append((3, i) if rng.randrange(2) else
                             g.propose((1, i), g.t[2 * i].signer, (2, g.t[2 * i].renewed(2, b"", g.id, i))))
            items += [(4, (name, nonce())) for name in (named(b"b"), named(b"a")) if rng.random() < .3]
            if record and rng.random() < .2:
                PSKS[name := resumption(1, g.id, g.epoch)] = ds(g.secret, b"resumption")
                items.append((4, (name, nonce())))
            if rng.random() < .2:
                items, need = items + [(7, [(0xff00, rand(2)), SENDERS])], True
            rng.shuffle(items)
            n = g.commit((1, who), items, path=(path := need or not items or rng.random() < .4), wire=rng.randrange(1, 3),
                         rotate=path and rng.random() < .3)
        if record:
            record[1]["epochs"].append({"proposals": [(u(2, 1) + u(2, 1) + r[3]).hex() for r in g.received],
                "commit": n.wire.hex(), "epoch_authenticator": ds(n.secret, b"authentication").hex()})
        g = n
        if g.new:
            w = g.welcomes(fetched=(fetched := rng.random() < .3))
            i, k, _ = g.new[-1]
            record = record or (i // 2, {"cipher_suite": S, "key_package": (u(2, 1) + u(2, 5) + bytes(k)).hex(),
                "signature_priv": k.leaf.signer.hex(), "encryption_priv": k.leaf.priv.hex(), "init_priv": k.priv.hex(),
                "external_psks": [{"psk_id": n.hex(), "psk": PSKS[named(n)].hex()} for n in (b"a", b"b")], "epochs": [],
                "welcome": (u(2, 1) + u(2, 3) + w).hex(), "ratchet_tree": tree(g.t).hex() if fetched else None,
                "initial_epoch_authenticator": ds(g.secret, b"authentication").hex()})
        for p in range(1, len(g.t), 2):
            emit("links", S, tree(g.t), p, to=links(g.t, p)) if g.t[p] else 0
    return record[1]

if PASSIVE:
    sys.exit(print(json.dumps([history(12, 9, n % 2) for n in range(COUNT)])))

# 2.1
for n in (0, 37, 63, 64, 15293, 16383, 16384, 494878333, 2 ** 30 - 1, *(rng.getrandbits(k) for k in (6, 14, 30))):
    emit("WriteVarint", n, to=varint(n))
    emit("ReadVarint", varint(n) + b"\7", to=[n, b"\7"])
emit("WriteVarint", 2 ** 30, to=None)
for s in "", "403f", "4000", "40", "80003fff", "800040", "c0000000", "c000000040000000", "ff":
    emit("ReadVarint", bytes.fromhex(s), to=None)
for w in 16, 32, 64:
    emit("uint", w, 2 ** w - 1, to=2 ** w - 1)
    emit("uint", w, 2 ** w, to=None)
for name, good, bad in [
        ("optional", ["00", "011234"], ["021234", "02", "0112", "0000", ""]),
        ("vector", ["00", "080000000100000002"], ["0500000001ff", "0800000001", "4004ffffffff"]),
        ("opaque", ["00", "4040" + "ab" * 64], ["02ab", "01abab"]), ("application_id", ["01ab"], []),
        ("Credential", ["000101aa", "00020501aa02bbcc"], ["000001aa", "000301aa", "000201aa"]),
        ("Sender", ["0100000001", "0200000002", "03", "04"], ["00", "05", "0300000000", "01"]),
        ("PreSharedKey", ["0101aa00", *(f"020{n}01aa000000000000000501bb" for n in range(5))], ["0001aa00", "0301aa00"]),
        ("Proposal", ["000300000001", "000601aa", "000700"], ["000000000001", "000800"]),
        ("Commit", ["0000", "030201aa00"], ["030001aa00", "030301aa00"]),
        ("GroupContext", ["000100010000000000000000000000" "00"], ["000200010000000000000000000000" "00"]),
        ("RequiredCapabilities", ["02000102000200"], ["020001020002"]), ("ExternalPub", ["01aa"], []),
        ("SenderData", ["00000001000000020a0b0c0d"], ["00000001000000020a0b0c"]),
        ("application", ["01aa01bb", "01aa01bb0000"], ["01aa01bb0001", "01aa01bb0100"]),
        ("external_senders", [SENDERS[1].hex()], []),
        ("MLSMessage", ["000100030001" "0000", "00010002000000000000000000" "01000000"],
         ["000200030001" "0000", "000100000001" "0000", "000100060001" "0000",
          "00010002000000000000000000" "00000000", "00010002000000000000000000" "04000000"])]:
    for s in good + bad:
        emit("recode-" + name, bytes.fromhex(s), to=bytes.fromhex(s) if s in good else None)
emit("usages", to=b"\1\2\3")
emit("defaults", to=[u16s(range(1, 8)), u16s(range(1, 6)), u16s([1, 3, 4, 5, 7]), u16s([2, 3, 6, 7])])
for t, data in (1, b"a"), (2, None), (3, b"b"):
    emit("extension", exts([(1, b"a"), (3, b"b")]), t, to=data)
for now in 4, 5, 7, 8:
    emit("covers", u(8, 5) + u(8, 7), now, to=5 <= now <= 7)
for before, after, most in (5, 7, 1), (5, 7, 2), (5, 7, 3), (7, 5, 0), (2 ** 64 - 1, 2 ** 64 - 1, 1), (0, 2 ** 64 - 1, 2 ** 64):
    emit("atMost", u(8, before) + u(8, after), most, to=after - before <= most)
for types in [], [1], [1, 2], [1, 1], [1, 2, 1], [2, 1, 1]:
    emit("distinctTypes", exts([(t, rand(1)) for t in types]), to=len(set(types)) == len(types))
for e, p in *(([t], []) for t in range(9)), *(([], [t]) for t in range(9)), ([9, 5], [9]), ([9], [9, 7]):
    emit("omitsDefaults", u16s([1]) + u16s([1]) + u16s(e) + u16s(p) + u16s([1]),
         to=not set(e) & set(range(1, 6)) and not set(p) & set(range(1, 8)))
emit("GREASE", to=u16s(0x0a0a + 0x1010 * i for i in range(15)))
for row in [(1, 32, 1, 1, 0x807, 32), (2, 16, 1, 1, 0x403, 32), (3, 32, 1, 3, 0x807, 32), (4, 33, 3, 2, 0x808, 64),
            (5, 18, 3, 2, 0x603, 64), (6, 33, 3, 3, 0x808, 64), (7, 17, 2, 2, 0x503, 48)]:
    emit("sizes", row[0], to=row[1:])
    emit("MAC", row[0], k := rand(70), m := rand(9), to=hmac.digest(k, m, f"sha{8 * row[-1]}"))
for d in range(4):
    t = [None] * (2 ** (d + 1) - 1)
    emit("positions", d, to=list(range(len(t))))
    for i in range(len(t)):
        emit("directPath", d, i, to=[p for p, _ in steps(t, i)])
        emit("copath", d, i, to=[c for _, c in steps(t, i)])
        emit("leaves", d, i, to=[n // 2 for n in under(i) if n % 2 == 0])

# 5, 8, 9
s, m = rand(32), rand(40)
emit("refs", S, m, to=[ref(b"KeyPackage", m), ref(b"Proposal", m)])
for n in 0, 33, 8160, 8161, 65536:
    emit("ExpandWithLabel", S, s, b"l", m, n, to=ewl(s, b"l", m, n) if n <= 8160 else None)
emit("ExpandWithLabel", S, s + b"0", b"l", m, 1, to=None)
emit("path_secret", S, s, 2, to=ds(ds(s, b"path"), b"path"))
emit("nodeKeyPair", S, s, to=derive(ds(s, b"node"))[0])
pk, sk = derive(s)
emit("EncryptWithLabel", S, pk, b"l", m, s, m, to=encrypt(pk, b"l", m, s, draw(m, 0, 0)))
emit("EncryptWithLabel", S, pk + b"0", b"l", m, s, m, to=None)
emit("DecryptWithLabel", S, sk, b"l", m, pk + b"0", s, to=None)
emit("externalInitS", S, pk, m, to=(pair := external_init(pk, draw(m, 0, 0))))
emit("externalInitR", S, pair[0], sk, to=pair[1])
emit("VerifyWithLabel", S, verifier(s) + b"0", b"l", m, sign(s, b"l", m), to=False)
for n in 0, 31, 32, 33:
    emit("sender-data", S, s, m[:n], to=[ewl(s, b"key", m[:min(n, 32)], NK), ewl(s, b"nonce", m[:min(n, 32)], 12)])
key, k = ECC.construct(curve="P-256", d=int.from_bytes(s) // 2 + 1), int.from_bytes(b"\1" + draw(m, 0, 0)[:16])
order, e = int(key._curve.order), int.from_bytes(H(vec(b"MLS 1.0 l") + vec(m)))
r = int(ECC.construct(curve="P-256", d=k).pointQ.x) % order
signature, point = DerSequence([r, pow(k, -1, order) * (e + r * int(key.d)) % order]).encode(), key.public_key().export_key(format="raw")
emit("SignWithLabel", 2, int(key.d).to_bytes(32), b"l", m, m, to=signature)
for p in point, flip(point), b"\5" + point[1:], point[:-1]:
    emit("VerifyWithLabel", 2, p, b"l", m, signature, to=p == point)

# A group of five with a blank leaf and an unmerged one: A B _ D E F, and F unmerged at the root
g = Group(Leaf(), [SENDERS])
emit("createGroup", S, bytes(g.t[0]), g.t[0].priv, g.id, exts([]), None, to=None)
lonely = g.commit((1, 0), [])
g = g.commit((1, 0), [(1, Package()) for _ in range(4)], path=False)
g = g.commit((1, 1), [])
g = g.commit((1, 3), [])
g = g.commit((1, 0), [(1, Package()), (1, Package())], path=False)
g = g.commit((1, 4), [(3, 6)])
g = g.commit((1, 0), [(3, 2)])
A, B, D, E = ((1, i) for i in (0, 1, 3, 4))
signer = lambda who: g.t[2 * who[1]].signer
update = lambda who, source=2, **more: (2, g.t[2 * who[1]].renewed(source, b"" if source == 2 else vec(b""), g.id, who[1], **more))

# 6
body = vec(b"hello")
pair = copy.copy(g)
pair.t = [None, None, g.t[2]]
secrets = [ds(g.secret, l) for l in (b"encryption", b"sender data", b"membership")]
for who, kind, wire, padding, good in [(B, 1, 2, b"", True), (B, 1, 2, bytes(40), True), (B, 1, 2, b"\0\1", False),
        (A, 1, 2, b"", False), (B, 1, 1, b"", True), (B, 2, 2, b"", True)]:
    raw = body if kind == 1 else proposal((3, 0))
    content, tbs, signature = pair.frame(who, signer(B), kind, raw, wire, b"data")
    emit("sign-content", S, content, u(2, wire), pair.context(), signer(B), b"", to=signature)
    for auth in vec(signature), vec(flip(signature)):
        m = u(2, 1) + u(2, wire) + pair.protect(who, wire, content, tbs, auth, raw, b"data", kind, 2, padding)
        emit("unprotect", S, pair.context(), g.t[2].sig, m, secrets, to=raw if good and auth == vec(signature) else None)
for who, kind, wire, good in [(A, 2, 1, True), ((2, 1), 2, 1, True), ((3, 0), 2, 1, True), (A, 1, 1, False), (A, 2, 2, False)]:
    content, tbs, signature = g.frame(who, OUTSIDER, kind, body if kind == 1 else proposal((3, 0)), wire)
    emit("protect-public", S, u(2, wire) + content + vec(signature), g.context(), secrets[2],
         to=g.protect(who, 1, content, tbs, vec(signature), None, b"", kind) if good else None)
for who, wire, d, guard in (A, 1, 3, rand(4)), ((2, 0), 2, 3, rand(4)), (E, 2, 2, rand(4)), (A, 2, 3, None):
    content, tbs, signature = g.frame(who, OUTSIDER, 1, body, wire)
    emit("protect-private", S, u(2, wire) + content + vec(signature), d, secrets[:2], 0, 0, guard, to=None)
k = Package()
commit = lambda path: vec() + opt(path)
for who, kind, raw, key in [(A, 1, body, g.t[0].sig), ((1, 2), 1, body, None), ((1, 8), 1, body, None),
        *(((2, 1), 2, proposal(p), verifier(OUTSIDER) if p[0] not in (2, 6) else None) for p in
          [(1, k), update(A), (3, 0), (4, (named(b"a"), b"")), reinit(1), (6, b""), (7, [])]),
        ((2, 2), 2, proposal((3, 0)), None), ((2, 1), 1, body, None), ((2, 1), 3, commit(None), None),
        ((3, 0), 2, proposal((1, k)), k.leaf.sig), ((3, 0), 2, proposal((3, 0)), None), ((3, 0), 1, body, None),
        ((4, 0), 3, commit(bytes(k.leaf) + vec()), k.leaf.sig), ((4, 0), 3, commit(None), None),
        ((4, 0), 2, proposal((1, k)), None)]:
    emit("signatureKey", g.context(), tree(g.t), g.frame(who, OUTSIDER, kind, raw)[0], to=key)
bare = copy.copy(g)
bare.exts = []
emit("signatureKey", bare.context(), tree(g.t), g.frame((2, 0), OUTSIDER, 2, proposal((3, 0)))[0], to=None)

# 7.2, 7.3
for source, select in (1, u(16, 3)), (2, b""), (3, vec(b"ph")):
    leaf = k.leaf.renewed(source, select, g.id, 9)
    emit("sign-leaf", S, leaf.body() + vec(), g.id, 9, leaf.signer, b"", to=bytes(leaf))
    emit("sign-leaf", S, leaf.body() + vec(), g.id, 2 ** 32, leaf.signer, b"", to=bytes(leaf) if source == 1 else None)
    emit("recode-LeafNode", leaf.body().replace(u(1, source) + select + exts(leaf.exts), b"\4" + exts([])) + vec(), to=None)
first = Leaf()
required = lambda e, p, c: [(3, u16s(e) + u16s(p) + u16s(c))]
for other, leaf, extensions, good in [({}, {}, [], True), ({}, {"versions": [2]}, [], False), ({}, {"suites": [7]}, [], False),
        ({}, {}, [(0xff00, b"")], True), ({}, {"extensions": []}, [(0xff00, b"")], False), ({}, {}, [SENDERS], True),
        ({}, {}, required([2, 0xff00], [7, 0xff01], [2]), True), ({}, {"extensions": []}, required([0xff00], [], []), False),
        ({}, {"proposals": []}, required([], [0xff01], []), False), ({}, {"credentials": [1]}, required([], [], [2]), False),
        ({}, {}, [(3, b"\0\0")], False), ({}, {"kind": 2}, [], True), ({"credentials": [1]}, {"kind": 2}, [], False),
        ({}, {"exts": [(0xff00, b"")]}, [], True), ({}, {"exts": [(0xff02, b"")]}, [], False),
        ({}, {"key": first.key}, [], False), ({}, {"sig": first.sig, "signer": first.signer}, [], False)]:
    bare.t, bare.exts = [first.renewed(2, b"", g.id, 0, (first.key, 0), **other), None, None, None, Leaf(**leaf)], extensions
    bare.t += [None, None]
    emit("validateLeaves", S, tree(bare.t), bare.context(), to=good)
bare.t, bare.exts = [Leaf(credentials=[2])], []
emit("validateLeaves", S, tree(bare.t), bare.context(), to=False)
for group, index in (g.id, 0), (b"", 0), (g.id, 1):
    bare.t = [first.renewed(2, b"", group, index)]
    emit("verifyTree", S, bare.context(), tree(bare.t), to=(group, index) == (g.id, 0))
emit("verifyTree", S, bare.context(), tree([first]), to=False)
bare.t = [Leaf(credentials=[1]), None, Leaf(kind=2)]
emit("validateLeaf", S, tree(bare.t), bare.context(), 0, to=False)

# 4, 7.7, 7.9, 12.4.3.1, 12.4.3.3 on trees that are filled at random
small = [Leaf() for _ in range(8)]
for _ in range(COUNT):
    d = rng.randrange(1, 4)
    t = [rng.choice([None, Parent(rand(2), rand(2), sorted(rng.sample(range(9), rng.randrange(3)))) if i % 2 else small[i // 2]])
         for i in range(2 ** (d + 1) - 1)]
    t[-1 - rng.randrange(len(t) // 4 + 1) * 2] = small[7]
    emit("resolutions", tree(t), to=[resolution(t, i) + [None] for i in range(len(t))])
    emit("filteredDirectPath", tree(t), i := rng.randrange(2 ** d), to=[p for p, _ in filtered(t, 2 * i)])
    emit("members", tree(t), to=[i // 2 for i in range(0, len(t), 2) if t[i]])
    emit("treeHash", S, tree(t), to=[tree_hash(t, i) for i in range(len(t))])
    emit("extend", tree(t), to=[d + 1, 2 * len(t) + 1, tree(t)])
    after = list(t)
    add(after, k.leaf)
    emit("apply", tree(t), proposal((1, k)), 0, to=[len(after).bit_length() - 1, tree(after)])
    after = list(t)
    t[2 * i] and remove(after, 2 * i)
    if any(after):
        emit("apply", tree(t), proposal((3, i)), 0, to=[len(after).bit_length() - 1, tree(after)] if t[2 * i] else None)
    after = list(t)
    blank(after, 2 * i)
    after[2 * i] = k.leaf
    emit("apply", tree(t), proposal((2, k.leaf)), i, to=[d, tree(after)] if t[2 * i] else None)
emit("apply", tree([first, None, None, None, None, None, None, None, k.leaf]), proposal((3, 4)), 0, to=[0, tree([first])])
emit("apply", tree([first, Parent(b"", b"", [0, 1, 2])]), proposal((1, k)), 0,
     to=[1, tree([first, Parent(b"", b"", [0, 1, 1, 2]), k.leaf])])
L, P = opt(b"\1" + bytes(first)), opt(b"\2" + bytes(Parent(b"k", b"", [])))
for nodes, good in [([L], True), ([L, P], True), ([b"\0", b"\0", L, P, L], True), ([], False), ([L, b"\0"], False),
                    ([b"\0"], False), ([P], False), ([L, L], False), ([L, P, P], False), ([opt(b"\3" + bytes(first))], False)]:
    emit("recode-ratchet_tree", vec(*nodes), to=vec(*nodes) if good else None)
for changes, good in [({}, True), ({7: [1], 3: [1]}, True), ({7: [1]}, False), ({7: [2]}, False), ({7: [8]}, False),
        ({3: [4], 7: [4]}, False), ({3: [1]}, True), ({1: [0]}, True), ({9: [1]}, False), ({7: [4], 9: [4]}, True),
        ({3: small[4].key}, False), ({3: b"\7"}, False), ({9: small[0].key}, False)]:
    t = [small[0], None, small[1], 0, None, None, small[3], 0, small[4], None, None, None, None, None, None]
    for i in {3, 7, *changes}:
        c = changes.get(i, [])
        t[i] = Parent(c, b"", []) if isinstance(c, bytes) else Parent(u(1, i), b"", c)
    emit("verifyParentNodes", tree(t), to=good)
# D has the parent hash of the root with copath child s. The unmerged leaves of the root vary.
for unmerged in [], [0], [1], [2], [0, 1], [1, 2], [1, 5], [0, 1, 2]:
    for d, s in (0, 5), (4, 5), (1, 5), (4, 1), (3, 1):
        t = [small[0], None, small[1], Parent(b"r", b"", unmerged), small[2], None, None]
        h = parent_hash(t, t[3], s)
        if d != 3:
            t[d] = Parent(b"p", h, unmerged[:1]) if d % 2 else t[d].renewed(3, vec(h), b"", 0)
        emit("links", S, tree(t), 3, to=links(t, 3))
        for op in "verifyParentHashes", "verifyParentHashes-bottom-up":
            emit(op, S, tree(t), to=all(len(links(t, p)) == 1 for p in (1, 3, 5) if t[p]))
# The root has a parent hash, which does not enter its own.
for above in b"", b"x":
    h = H(vec(b"r") + vec(above) + vec(tree_hash([small[0], None, small[1]], 2)))
    t = [small[0].renewed(3, vec(h), b"", 0), Parent(b"r", b"x", []), small[1]]
    for op in "verifyParentHashes", "verifyParentHashes-bottom-up":
        emit(op, S, tree(t), to=not above)
for side in 1, 5:
    t = small[:4]
    t = [t[0], None, t[1], None, t[2], None, t[3]]
    t[side] = Parent(b"p", b"", [])
    emit("verifyParentHashes", S, tree(t), to=False)
    emit("verifyParentHashes-bottom-up", S, tree(t), to=False)

# 10
emit("sign-key-package", S, k.body + vec(), k.leaf.signer, b"", to=bytes(k))
forged = Package()
forged.signature = flip(forged.signature)
for package, good in [(k, True), (forged, False), (Package(version=2), False), (Package(suite=3), False),
                      (Package(same=True), False), (Package(first.renewed(2, b"", b"", 0)), False)]:
    emit("validate-key-package", S, bytes(package), g.context(), to=good)
    emit("key_package", u(2, 1) + u(2, 5) + bytes(package), to=bytes(package) if package.version == 1 else None)
emit("key_package", bytes.fromhex("0001000300010000"), to=None)
for listed, own in ([0xdada], [1]), ([0xdada, 9], [9]), ([0xdada], [9]), ([9], [9]), ([], []):
    emit("listsExtensions", bytes(Package(Leaf(extensions=listed, exts=[(t, b"") for t in own]))),
         to={0xdada, *own} <= {1, *listed})
brief = Package(Leaf(select=u(8, 5) + u(8, 7)))
for now in 4, 5, 7, 8:
    emit("current", b"\1" + proposal((1, brief)), now, to=5 <= now <= 7)
for item in (b"\1" + proposal((1, Package(first.renewed(2, b"", b"", 0)))), b"\1" + proposal(update(A)),
             b"\1" + proposal((3, 0)), b"\2" + vec(b"ref")):
    emit("current", item, 2 ** 64 - 1, to=True)

# 8.4
epochs = [(u(2, 1) + u(2, S) + vec(group) + u(8, epoch) + vec() + vec() + exts([]), rand(32))
          for group, epoch in ((b"a", 1), (b"b", 1), (b"a", 2))]
for name, key in [(named(b"a"), b"x"), (named(b"c"), None), (resumption(1, b"a", 1), epochs[0][1]),
                  (resumption(2, b"b", 1), epochs[1][1]), (resumption(3, b"a", 2), epochs[2][1]),
                  (resumption(1, b"b", 2), None), (resumption(1, b"c", 1), None)]:
    emit("PSKs", counted([(b"b", b"y"), (b"a", b"x")]), counted(epochs), psk_id(name, rand(2)), to=key)
for n in rand(32), None:
    emit("resumptionID", S, epochs[2][0], b"\2", n, to=n and psk_id(resumption(2, b"a", 2), n))

# 12.1, 12.2
psk = lambda name, n=32: (4, (name, rand(n)))
old = lambda n: resumption(n, b"old", 5)
again, J, init = psk(named(b"a")), (4, 0), (6, b"")
for committer, operation, listed, good in [(A, 1, [], True), (A, 1, [(B, (1, k)), (B, update(B)), (A, (3, 3))], True),
        (A, 1, [(B, (1, forged))], False), (A, 1, [(B, update(B, 3))], False),
        (A, 1, [(B, update(B, keys=(g.t[2].key, 0)))], False), (A, 1, [((1, 2), update(B))], False),
        (A, 1, [((2, 1), update(B))], False), (A, 1, [(B, (3, 2))], False), (A, 1, [(B, (3, 8))], False),
        *((A, o, [(A, psk(old(n)))], n in (0, 1, 4, o)) for o in (1, 2, 3) for n in range(5)),
        (A, 1, [(A, psk(named(b"a"), 31))], False), (A, 1, [(A, psk(named(b"a"), 33))], False),
        (A, 1, [(A, reinit(0))], False), (A, 1, [(A, reinit(1))], True), (A, 1, [(A, reinit(2))], True),
        (A, 1, [(A, update(A))], False), (A, 1, [(B, (3, 0))], False), (A, 1, [(B, update(B)), (B, update(B))], False),
        (A, 1, [(B, update(B)), (A, (3, 1))], False), (A, 1, [(A, (3, 1)), (D, (3, 1))], False),
        (A, 1, [(A, again), (A, psk(named(b"a")))], True), (A, 1, [(A, again), (B, again)], False),
        (A, 1, [(A, (7, []))], True), (A, 1, [(A, (7, [])), (A, (7, []))], False),
        (A, 1, [(A, reinit(1)), (A, again)], False), (A, 1, [(A, init)], False),
        (J, 1, [(J, init)], True), (J, 1, [(J, again), (J, (3, 0)), (J, init), (J, psk(named(b"b")))], True),
        (J, 1, [], False), (J, 1, [(J, again)], False), (J, 1, [(J, init), (J, init)], False),
        (J, 1, [(J, init), (J, (3, 0)), (J, (3, 1))], False), (J, 1, [(J, init), (J, (7, []))], False),
        (J, 1, [(J, init), (J, (3, 2))], False)]:
    emit("validate-list", S, g.public(), u(1, operation), sender(committer),
         counted([(sender(s), proposal(p)) for s, p in listed]), to=good)
for p in (1, k), update(B), (3, 1), again, reinit(1), init, (7, [(9, b"")]):
    t = list(g.t)
    i = add(t, k.leaf) if p[0] == 1 else remove(t, 2) if p[0] == 3 else None
    if p[0] == 2:
        t[2] = p[1]
        blank(t, 2)
    emit("apply-list", g.public(), 2, sender(B), proposal(p), sender(B), proposal(again),
         to=[tree(t), exts(p[1] if p[0] == 7 else g.exts), vec(*[psk_id(*again[1])] * (1 + (p[0] == 4))), p[0] in (2, 3, 6, 7),
             [[i // 2, bytes(k)]] if i else []])
emit("apply-list", g.public(), 0, to=[tree(g.t), exts(g.exts), vec(), True])
emit("apply-list", g.public(), 2, [sender(B), proposal(init)] * 2, to=[tree(g.t), exts(g.exts), vec(), True])

# 12.4
for fault in "node key", "leaf key", "parent hash", "source", "leaf signature", "ciphertexts", "nodes", "epoch", "tag":
    g.commit(D, [], fault=fault)
g.commit(D, [], seed=(used := rand(30))).commit(D, [], fault=used)  # the same path secrets again
for items in [], [(3, 1)], [(7, [SENDERS])]:
    g.commit(A, items, path=False, good=False)
for items in [(3, 0)], [(1, forged)], [(1, Package(Leaf(versions=[])))], [(7, [(0xff02, b"")])], [psk(old(3))]:
    g.commit(A, items, good=False, path=items != [(3, 0)])
g.commit(A, [psk(old(3))], operation=3)
g.commit(A, [reinit(1)], path=False)
g.commit(A, [(1, Package())], rotate=True).welcomes()
both = copy.copy(g)  # A also has the key of D, which stays in the tree
both.keys = {**g.keys, 0: g.keys[0] + [(g.t[6].key, g.t[6].priv)]}
both.commit(A, [])
for now in 4, 5, 7, 8:  # the sender checks the time, and the receiver does not
    g.commit(A, [(1, brief)], path=False, now=now, good=5 <= now <= 7)
g.commit(A, [g.propose(B, signer(B), (1, brief))], path=False, now=8)
g.received = []
g.commit(D, [], seed=used).commit(D, [], seed=used, good=False)  # the same leaf key again
g.join(k.leaf, seed=used).join(k.leaf, [(3, 2)], show=False, seed=used, good=False)
n = g.commit(E, [(3, 1), (3, 3), (1, k), (1, Package())])  # B is removed, its leaf is filled, and it has the keys of A
emit("processCommit", S, g.public(), 1, counted(g.keys[0]), g.secret, n.message, vec(), b"\1", store(), to=None)
g.join(g.t[2], [(3, 1)], show=False)
g.join(g.t[2], [(3, 1)], show=False, fault="leaf key")
number = g.propose(B, signer(B), again)
g.join(Leaf(), [number], show=False, good=False)
n = g.commit(A, [number], path=False)
emit("processCommit", S, g.member(1), n.message, vec(), b"\1", store(), to=None)
emit("processCommit", S, g.member(1), n.message, vec(g.received[0][0]), b"\1", store({}), to=None)
emit("processCommit", S, g.member(1), g.received[0][0], vec(), b"\1", store(), to=None)
emit("processCommit", S, g.member(1), g.commit(A, [(3, 1)]).message, vec(), b"\1", store(), to=None)
content, _, signature = g.frame(B, signer(B), 1, body)
g.received = [(u(2, 1) + content + vec(signature), B, again, None)]
g.commit(A, [0], path=False, good=False)
content, _, signature = g.frame(B, signer(B), 2, proposal(again), epoch=g.epoch - 1)
g.received = [(u(2, 1) + content + vec(signature), B, again, None)]
g.commit(A, [0], path=False, good=False)
g.received = []
for who in (2, 1), (3, 0), (1, 2):
    emit("createCommit", S, g.public(), 0, rand(32), sender(who), OUTSIDER, vec(b"\1" + proposal(init)) if who[0] > 1 else vec(),
         vec(), b"\1", 0, bytes(first), first.signer, u(2, 1), b"", 5, rand(30), to=None)
for epoch in 2 ** 64 - 2, 2 ** 64 - 1:
    last = copy.copy(g)
    last.epoch = epoch
    if epoch < 2 ** 64 - 1:
        last.commit(A, [again], path=False)
    else:
        emit("createCommit", S, last.public(), 0, rand(32), sender(A), signer(A), vec(b"\1" + proposal(again)), vec(), b"\1",
             store(), None, u(2, 1), b"", 5, rand(30), to=None)

# 12.4.3
n = g.commit(E, [(1, Package()), again, (1, Package())])
n.welcomes()
n.welcomes(fetched=tree(g.t))
for fault in "signature", "tag":
    n.welcomes(fault)
n.welcomes("no PSK", psks={})
n.welcomes("suite", suite=3)
n.rekeyed(suite=7).welcomes("suite in the context")
n.rekeyed(new=[(4, Package(n.new[0][1].leaf, suite=3), None)]).welcomes("suite in the KeyPackage")
n.rekeyed(new=[(4, Package(n.new[0][1].leaf, suite=7), None)]).welcomes("suite in both", suite=7)
n.rekeyed(new=[(4, Package(), None)]).welcomes("no leaf")
n.rekeyed(new=[n.new[0][:2] + (rand(32),)]).welcomes("path secret")
n.rekeyed(signer=7).welcomes("blank signer")
n.rekeyed(signer=2, new=n.new[:1]).welcomes("own signer")
for i, change in (3, Parent(b"p", b"", [])), (0, g.t[0].renewed(2, b"", b"", 0)), (7, None):
    t = list(n.t)
    t[i] = change
    n.rekeyed(t=t).welcomes("tree")
partial = g.commit(E, [(1, Package())], path=False)
t = list(partial.t)
t[7] = Parent(t[7].key, t[7].parent_hash, t[7].unmerged + [9])
partial.rekeyed(t=t).welcomes("unmerged")
known = lambda group=b"old", epoch=5, suite=S, to=(): (
    u(2, 1) + u(2, suite) + vec(group) + u(8, epoch) + vec() + vec() + exts([]),
    opt(to and vec(to[0]) + u(2, to[1]) + u(2, to[2]) + exts(to[3]) or None))
same, other = (g.id, 1, S, g.exts), known(b"other")
for psks, epoch, groups, good in [([2], 1, [other, known(suite=3, to=same)], True), ([3, 1], 1, [other, known(epoch=9)], True),
        ([1, 1], 2, [], True), ([2], 2, [known(to=same)], False), ([3], 0, [known()], False),
        ([2, 3], 1, [known(to=same)], False), ([2], 1, [known(b"other", to=same)], False), ([3], 1, [other], False),
        ([2], 1, [known()], False), ([2], 1, [known(epoch=6, to=same)], False), ([3], 1, [known(suite=3, to=same)], False),
        *(([2], 1, [known(to=same[:i] + (c,) + same[i + 1:])], False) for i, c in enumerate((b"new", 2, 3, [])))]:
    partial.rekeyed(psks=[psk(old(i))[1] for i in psks], epoch=epoch).welcomes(good=good, groups=groups)
i, k, _ = n.new[0]
emit("processWelcome", S, n.welcomes(fetched=True), bytes(k), k.priv, k.leaf.priv, store(), None, 0, to=None)
emit("processWelcome", S, n.welcomes(fetched=True), bytes(k), k.priv, k.leaf.priv, store(), tree(g.t), 0, to=None)
emit("processWelcome", S, n.welcomes(), bytes(forged), forged.priv, forged.leaf.priv, store(), None, 0, to=None)
emit("prepareExternalCommit", S, n.info([]), tree(n.t), b"", to=None)

for S, AEAD, NK in (1, AESGCM, 16), (3, ChaCha20Poly1305, 32):
    history(COUNT // 3, 6, S == 1)
