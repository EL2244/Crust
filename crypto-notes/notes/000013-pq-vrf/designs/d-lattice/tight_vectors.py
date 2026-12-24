"""Prints tight_vectors.json: vectors in the form of vectors.json for the set of proofs.md, section 9. A seed serves only one set, so this one is 20 21 ... 3f."""
from ref import *
def digest(b): return hashlib.sha256(b).hexdigest()
def numbers(x): return digest(",".join(map(str, x if isinstance(x, list) else x.ravel().tolist())).encode())

SEED = bytes(range(32, 64)); p = VRF("1", **TIGHT); sk, pk = p.keygen(SEED); key = p.parse(pk); proofs = []
for i in range(3):
    x, rnd = bytes([i])*i, bytes([i])*32; proof = p.prove(sk, x, rnd); y = p.evaluate(sk, x); assert p.verify(pk, x, proof) == y
    proofs.append(dict(x=x.hex(), rnd=rnd.hex(), refused=p.log, output=y.hex(), proof=proof.hex()))
proof = bytes.fromhex(proofs[0]["proof"]); b = p.input(pk, b""); w = p.dot(b, sk["k"][None])[0]; c, z, z2 = p.decode(key, proof[:p.body]); message = p.message(key, b, proof[p.body:], c, z2)[0]
edges = []
for why, n in ("longest claim", p.nmax), ("claim one byte too long", p.nmax + 1):        # both claims are clear, and both bodies answer their challenges
    got = p.prove(sk, b"", claim=p.prefix(w, n)); y = p.verify(pk, b"", got); assert p.clear(got[p.body:]) and y == (p.evaluate(sk, b"") if n == p.nmax else None)
    edges.append(dict(case=why, x="", output=y and y.hex(), proof=got.hex()))
print(json.dumps({"tight": dict(seed=SEED.hex(), pk_bytes=len(pk), pk_sha256=digest(pk), tables={k: numbers(getattr(p, k)) for k in ("Gc", "Gz", "Fc", "Fz")},
    matrices=[numbers(a) for a in p.A], secrets=[numbers(s) for s in sk["s"]], noises=[numbers(e) for e in sk["e"]],
    first_proof=dict(w=[hex(y) for y in w], first_state=numbers(np.concatenate(p.draw(p.H(pk, b"", 3, SEED + bytes(34))))), c=numbers(c), z=numbers(z), z_after_layer_2=numbers(z2),
                     responses=numbers(p.fan(key, c, z2)[0]), message_sha256=digest(message), challenge=p.H(pk, b"", 1, message).read(p.T//8).hex()), proofs=proofs, edges=edges)}, indent=1))
