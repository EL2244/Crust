"""Prints more_vectors.json: category 1 cases for checks that ../vectors.json never triggers.

With those proofs, each end of each guard in each layer is the sole reason for some
dropped attempt, except the lower end of the binding guard.
"""
import json

from abuse import *

random.seed(0)
P = parameters(1)
sk = keygen(P, bytes(range(32)))
proofs, edges = [], []
for i, case in {16: "value guard, lower end", 26: "layer 5, lower end of Delta", 38: "layer 3, lower end of p",
                53: "value guard, upper end",
                72: "layer 5, upper end of Delta; layer 6, lower end of Delta; the code overflows the body",
                92: "layer 3, lower end of Delta; layer 5, upper end of p", 116: "layer 4, upper end of Delta",
                124: "layer 4, lower end of p", 221: "layer 4, lower end of Delta; layer 5, lower end of p"}.items():
    x, rnd, dropped = bytes([i] * i), bytes([i] * 32), []
    proof = prove(sk, x, rnd, dropped)
    assert verify(sk.pk, x, proof) == evaluate(sk, x)
    proofs.append(dict(case=case, x=x.hex(), rnd=rnd.hex(), refused=dropped,
                       output=evaluate(sk, x).hex(), proof=proof.hex()))


def edge(case, check, pk, proof, **key):
    assert verdict(P, pk, b"", proof) == check and isinstance(verdict(P, pk, b"", proof, skip=check), bytes)
    edges.append(dict(case=case, **key, x="", output=None, proof=proof.hex()))


X = Input(sk.pk, b"")
w = X.dot(sk.s[6][None])[0]
edge("claim one byte too long", "claim length", sk.pk, cheat_proof(sk, X, claim_of(P, w, P.longest + 1)))
claim = shortest_claim(P, w)
y, bits = cheat(sk, X, claim)
y = move(sk, y, bits[:-1] + [1 - bits[-1]])
edge("only the last parity is wrong", "challenge", sk.pk, encode(P, symbols(sk.pk, y)) + claim)

owner = keygen(P, le(90, 32))
at = P.pk_bytes - 6 * (256 * P.binding - 252)
patch_bytes = le(integer(owner.pk.bytes[at:at + 6]) + P.q, 6)
bad = owner.pk.bytes[:at] + patch_bytes + owner.pk.bytes[at + 6:]
with patch.object(vrf, "need", lambda *_: None):
    Y = Input(PublicKey(P, bad), b"")
edge("q added to a coefficient of t_7: write pk_patch at pk_offset of this seed's key", "key range", bad,
     cheat_proof(owner, Y, shortest_claim(P, Y.dot(owner.s[6][None])[0])),
     seed=owner.seed.hex(), pk_offset=at, pk_patch=patch_bytes.hex(), pk_sha256=hashlib.sha256(bad).hexdigest())
print(json.dumps({"1": dict(seed=sk.seed.hex(), proofs=proofs, edges=edges)}, indent=1))
