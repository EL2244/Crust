"""Recomputes every field of ../vectors.json, or with the argument tight of ../tight_vectors.json. Usage: python3 check_vectors.py [category ...]"""
import json
import sys
from pathlib import Path

from vrf import *

load = lambda name: json.loads((Path(__file__).resolve().parent.parent / name).read_text())
VECTORS = load("vectors.json")
sha = lambda data: hashlib.sha256(data).hexdigest()
digest = lambda a: sha(",".join(map(str, a if isinstance(a, list) else a.ravel().tolist())).encode())


def verdict(pk, x, proof):
    """The output in hexadecimal and None, or None and the check that failed."""
    try:
        return verify(pk, x, proof).hex(), None
    except Refused as check:
        return None, str(check)


def recompute(name, given):
    P, first = (parameters(1, tight=True), 32) if name == "tight" else (parameters(int(name)), 0)
    sk = keygen(P, bytes(range(first, first + 32)))
    pk = sk.pk
    mine = dict(seed=sk.seed.hex(), pk_bytes=len(pk.bytes), pk_sha256=sha(pk.bytes),
                tables={name: digest(getattr(P, name)) for name in ("Gc", "Gz", "Fc", "Fz")},
                matrices=[digest(A) for A in P.A.values()], secrets=[digest(s) for s in sk.s],
                noises=[digest(e) for e in sk.e.values()], proofs=[])
    for i in range(len(given["proofs"])):
        x, rnd, dropped = bytes([i] * i), bytes([i] * 32), []
        proof, output = prove(sk, x, rnd, dropped), evaluate(sk, x)
        assert verify(pk, x, proof) == output
        mine["proofs"].append(dict(x=x.hex(), rnd=rnd.hex(), refused=dropped, output=output.hex(), proof=proof.hex()))
    X, proof = Input(pk, b""), bytes.fromhex(mine["proofs"][0]["proof"])
    c, z, stretched = decode(pk, proof[:P.body])
    zs = fan(pk, c, stretched)
    message = first_message(X, proof[P.body:], c, zs)
    mine["first_proof"] = dict(
        w=[hex(a) for a in X.dot(sk.s[6][None])[0]], first_state=digest(draw(P, X.H(3, sk.seed + bytes(34)))),
        c=digest(c), z=digest(z), z_after_layer_2=digest(stretched), responses=digest(zs),
        message_sha256=sha(message), challenge=X.H(1, message).read(P.T // 8).hex())
    for edge in given.get("edges", []):
        output, check = verdict(pk, bytes.fromhex(edge["x"]), bytes.fromhex(edge["proof"]))
        print(f"  edge '{edge['case']}': {check or 'accepted'}")
        mine.setdefault("edges", []).append(edge | dict(output=output))
    return mine


def differences(mine, given, path):
    if isinstance(given, dict) and isinstance(mine, dict):
        return [d for k in given | mine for d in differences(mine.get(k), given.get(k), f"{path}/{k}")]
    if isinstance(given, list) and isinstance(mine, list):
        return differences(dict(enumerate(mine)), dict(enumerate(given)), path)
    return [] if mine == given else [path]


if __name__ == "__main__":
    failed = False
    for category in sys.argv[1:] or VECTORS:
        given = (load("tight_vectors.json") if category == "tight" else VECTORS)[category]
        wrong = differences(recompute(category, given), given, category)
        title = "the set of section 9" if category == "tight" else f"category {category}"
        print(f"{title}, {len(given['proofs'])} proofs:", wrong or "every field agrees", flush=True)
        failed |= bool(wrong)
    sys.exit(failed)
