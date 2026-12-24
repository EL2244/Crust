import hashlib
from Rfc8391 import cases, first, verdict

def approved(path):
    """The key pairs, HSS signatures and verdicts among the vectors for RFC 8554 and RFC 9858. Section 4 refuses to
    generate key pairs with two hash functions. A key pair or signature with two levels also gives what an external
    device puts together."""
    for line in open(path).read().replace("mixed.", "").splitlines():
        op, *words = line.split()
        args, result = words[:words.index("=>")] if "=>" in words else [], words[words.index("=>") + 1:] if "=>" in words else []
        if op in ("LMS.keyPair", "HSS.generateKeyPair"):
            levels = [args[:2]] if op == "LMS.keyPair" else [args[1 + 4 * i:3 + 4 * i] for i in range(int(args[0]))]
            if len({int(lms) // 5 for lms, _ in levels} | {(int(ots) + 3) // 4 for _, ots in levels}) > 1:
                line, result = f"{op} {' '.join(args)} => fail", ["fail"]
        if op in ("LMS.keyPair", "HSS.generateKeyPair", "HSS.sign", "LMS.verify", "HSS.verify"):
            yield line
        if args[:1] == ["2"] and result != ["fail"]:
            if op == "HSS.generateKeyPair":
                yield f"HSS.External.publicKey {result[3]} => {result[0]}"
            if op == "HSS.sign":
                S, _, _, _, pub, sig = result
                yield f"HSS.External.signature {sig} {pub} x{S[7 + len(sig) + len(pub):]} => {S}"

def strings(path):
    """The verdicts for XMSS and XMSS^MT, where the key alone names the parameter set. Other sets of RFC 8391 are refused."""
    for line in open(path).read().splitlines():
        op, *words = line.split()
        if op in ("XMSS_verify", "XMSSMT_verify"):
            refused = range(4, 13) if op == "XMSS_verify" else range(9, 33)
            yield f"{op.replace('_', '.')} {' '.join(words[1:-1])} b{int(words[-1] == 'b1' and int(words[0]) not in refused)}"

def sets(path):
    """The cases with parameter sets of section 5 and keys by Algorithm 10'. The files for XMSS^MT have SHA-256 only."""
    for c in cases(path):
        if c["oid"] in (range(1, 9) if c["name"] == "XMSSMT" else [1, 2, 3, *range(13, 22)]) and not c.get("legacy"):
            yield c | {"family": 1 if c["oid"] < 13 else (c["oid"] - 7) // 3}

def verdicts(path):
    for c in sets(path):
        yield verdict(c)
        if "S" in c and c["idx"] == 0:
            yield first(c)

def trees(path, keep):
    """Key pairs and signatures. For XMSS^MT, the top tree and the part of the signature that the bottom tree makes."""
    for c in filter(keep, sets(path)):
        S, prf, root, seed = ("x" + c[k] for k in ("S", "prf", "root", "seed"))
        if c["name"] == "XMSS":
            signed = (f" {c['idx']} x{c['M']}", f" x{c['sig']}") if c["sig"] else ("", "")
            yield f"XMSS_keyGen {c['oid']} {S} {prf} {seed}{signed[0]} => 0 x{c['PK']}{signed[1]}"
            continue
        sk = lambda L: hashlib.sha256(bytes.fromhex(f"{4:064x}{c['S']}{c['seed']}{L:08x}{0:056x}")).hexdigest()
        L, size = c["layers"] - 1, c["skip"] + c["n"] * (4 + c["n"] + c["height"])
        yield f"XMSS'_keyGen {c['oid']} {L} 0 x{'0' * len(c['PK'])} {S} {seed} {prf} => 0 0 x{sk(L)} {prf} {root} {seed} x{c['PK']}"
        yield f"XMSS'_sign {c['oid']} x{c['M']} 0 0 0 {S} {prf} {root} {seed} => 0 1 x{sk(0)} {prf} {root} {seed} x{c['sig'][:size]}"

FORMATS = {"approved": approved, "approved-strings": strings, "approved-verdicts": verdicts,
           "approved-low-trees": lambda p: trees(p, lambda c: c["height"] < 10),
           "approved-trees": lambda p: trees(p, lambda c: c["height"] == 10)}
