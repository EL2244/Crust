"""Tests the verifier on hostile proofs and keys. Usage: python3 abuse.py [category ...]"""
import random
import sys
from collections import Counter
from itertools import count
from unittest.mock import patch

import vrf
from check_vectors import VECTORS
from vrf import *


def verdict(P, pk, x, proof, skip=None):
    """The output as bytes, or the name of the check that failed. The check named skip is switched off."""
    with patch.object(vrf, "need", lambda condition, check: check == skip or need(condition, check)):
        try:
            return verify(PublicKey(P, pk) if isinstance(pk, bytes) else pk, x, proof)
        except Refused as check:
            return str(check)


def flip(data, bit):
    return le(integer(data) ^ 1 << bit, len(data))


def move(sk, y, bits, d=1):
    V = np.concatenate([d * np.eye(1, 256, dtype=np.int64), sk.s[0], sk.e[1], sk.s[1], sk.e[2], sk.s[2]])
    return y + sum(shift(V, j) for j, bit in enumerate(bits) if bit)


def cheat(sk, X, claim, d=1):
    """A key owner who ignores secrecy and moves c by d. Returns the first state and its challenge."""
    P = X.P
    for _ in range(30):
        y = 0 * move(sk, 0, [1])
        y[0, :P.T] = -2 * ((d + 1) // 4)
        y[1] = [random.randrange(-3, 4) for _ in range(256)]
        message = expand(X, claim, y)
        bits = challenge(X, message)
        if expand(X, claim, move(sk, y, bits, d)) == message:
            return y, bits
    raise AssertionError("the cheating prover found no proof")


def cheat_proof(sk, X, claim, d=1, M=0):
    return encode(X.P, symbols(X.pk, move(sk, *cheat(sk, X, claim, d), d)), M) + claim


def rewritten_key(P, s, e, change):
    pk = b""
    for i in range(1, 8):
        pk += pack(P.bits[i], [change(i, a) for a in key_layer(P, i, s, e, pk).tolist()])
    return pk


def run(category):
    random.seed(category)
    P = parameters(category)
    sk = keygen(P, bytes(range(32)))
    pk, x, X = sk.pk, b"", Input(sk.pk, b"")
    proof, other = (bytes.fromhex(p["proof"]) for p in VECTORS[str(category)]["proofs"][:2])
    body, claim, output = proof[:P.body], proof[P.body:], evaluate(sk, x)
    w, total = X.dot(sk.s[6][None])[0], Counter()
    some = lambda cases, n: cases if category == 1 else random.sample(cases, n)

    def refuse(title, cases, check=None):
        seen = Counter(verdict(P, *case) for case in cases)
        assert all(isinstance(v, str) for v in seen) and (not check or set(seen) == {check}), (title, seen)
        total.update(seen)
        print(f"  {title}: refused by {dict(seen)}", flush=True)

    def refuse_proofs(title, proofs, check=None):
        refuse(title, ((pk, x, p) for p in proofs), check)

    def only(title, check, key, p):
        assert isinstance(verdict(P, key, x, p, skip=check), bytes), title
        refuse(title + ", otherwise valid", [(key, x, p)], check)

    print(f"category {category}")
    assert verdict(P, pk.bytes, x, proof) == output

    # Altered proofs
    refuse_proofs("a bit of a body byte", (flip(proof, 8 * i + random.randrange(8)) for i in some(range(P.body), 12)))
    refuse_proofs("a bit of the claim", (body + flip(claim, i) for i in some(range(8 * len(claim)), 12)))
    refuse_proofs("every truncation", (proof[:n] for n in range(len(proof))))
    refuse_proofs("zeros appended", (proof + bytes(n) for n in range(1, P.longest + 2)))
    refuse_proofs("a byte inserted or removed", [body + b"\0" + claim, body[:-1] + claim, b"\0" + proof, proof[1:]])
    refuse_proofs("spliced or constant body", [other[:P.body] + claim, body + other[P.body:],
                                               bytes(P.body) + claim, b"\xff" * P.body + claim])
    refuse("another input", [(pk, b"\0", proof), (pk, b"\1", proof), (pk, x, other)])
    start, bits = cheat(sk, X, claim)
    y = move(sk, start, bits)
    code = lambda state: encode(P, symbols(pk, state)) + claim
    assert verdict(P, pk, x, code(y)) == output
    unit = lambda n: np.eye(1, y.size, n, dtype=np.int64).reshape(y.shape)
    refuse_proofs("response changed and coded afresh", map(code, [
        -y, y + 2 * unit(0), y - 2 * unit(P.T - 1), y + unit(256), y - unit(256 * P.n[0] + 255)]), "challenge")
    refuse_proofs("one parity wrong", (code(move(sk, start, [b ^ (i == j) for i, b in enumerate(bits)]))
                                       for j in {0, P.T - 1, *some(range(P.T), 4)}), "challenge")
    pairs = symbols(pk, y)
    refuse_proofs("one hint changed", (
        encode(P, pairs[:i] + [(pairs[i][0], 1 - pairs[i][1])] + pairs[i + 1:]) + claim
        for i in [len(pairs) - 1, *random.sample(range(P.T + 256 * P.n[0], len(pairs)), 7)]))

    # Non-canonical encodings, made by the key's owner so that the challenge is right
    only("coder started at 1", "coder", pk, encode(P, pairs, 1) + claim)
    only("claim one byte too long", "claim length", pk, cheat_proof(sk, X, claim_of(P, w, P.longest + 1)))
    only("claim one byte too short", "not clear", pk, cheat_proof(sk, X, claim_of(P, w, len(claim) - 1)))
    for n in count():
        s, e = secrets(P, le(n, 32))
        if any((key_layer(P, i, s, e, None) + P.q < 2**P.bits[i]).any() for i in range(3, 7)):
            break
    bad = rewritten_key(P, s, e, lambda i, a: a + P.q if a + P.q < 2**P.bits[i] else a)
    with patch.object(vrf, "need", lambda *_: None):
        Y = Input(PublicKey(P, bad), x)
    only("q added to a key coefficient", "key range", bad,
         cheat_proof(SimpleNamespace(s=s, e=e), Y, shortest_claim(P, Y.dot(s[6][None])[0])))

    # Malformed keys
    key, ends = pk.bytes, [0, *accumulate(256 * P.rows[i] * P.bits[i] for i in range(1, 8))]
    L = P.bits[7]
    put = lambda at, a: le(integer(key) & ~(2**L - 1 << at) | a << at, len(key))
    refuse("key of a wrong length", ((k, x, proof) for k in (b"", key[:-1], key + b"\0", key + key)), "key length")
    refuse("key coefficient out of range", ((put(at, a), x, proof) for i in range(3, 8)
           for at in (ends[i - 1], ends[i] - L) for a in (P.q, 2**L - 1)), "key range")
    refuse("key changed within range", ((k, x, proof) for k in
           [flip(key, at) for at in ends[:-1]] + [put(ends[2], P.q - 1), bytes(len(key))]))

    # Malicious keys. The zero key has two claims with right challenges and different outputs.
    zero = SimpleNamespace(s=[0 * a for a in sk.s], e={i: 0 * a for i, a in sk.e.items()})
    Y = Input(PublicKey(P, bytes(len(key))), x)
    both = [cheat_proof(zero, Y, bytes([a] * P.longest)) for a in (0, 255)]
    assert len({verdict(P, Y.pk, x, p, skip="not clear") for p in both}) == 2
    for p in both:
        only("zero key", "not clear", Y.pk, p)
    # A key divided by d can prove any claim near (w + kQ)/d. At d = 17 it needs a coefficient 9 in c.
    for d in range(1, 18, 2) if category == 1 else (3, 17):
        Y = Input(PublicKey(P, rewritten_key(
            P, sk.s, sk.e, lambda i, a: a * pow(d, -1, P.modulus[i]) % P.modulus[i])), x)
        values = [[(a + k * P.Q) // d % P.Q for a in Y.dot(sk.s[6][None])[0]] for k in range(3)]
        claims = [claim_of(P, v, len(shortest_claim(P, v)) + k) for k, v in enumerate(values)]
        if d < 17:
            outputs = {verdict(P, Y.pk, x, cheat_proof(sk, Y, c, d)) for c in claims}
            assert outputs == {Y.out(values[0])}
            print(f"  key divided by {d}: three claims accepted, with one output", flush=True)
        else:
            assert all(clear(P, c) and abs(move(sk, *cheat(sk, Y, c, d), d)[0]).max() == 9 for c in claims)
            assert len({Y.out(centres(P, c)[1]) for c in claims}) == 3
            print("  key divided by 17: three outputs if c could hold a 9, which the body cannot express")
    print(f"  {total.total()} cases refused, and none wrongly accepted", flush=True)


if __name__ == "__main__":
    for category in sys.argv[1:] or VECTORS:
        run(int(category))
