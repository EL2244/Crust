import json

HASHES = ["SHA2-256", "SHA2-512/256", "SHA3-256", "SHA2-384", "SHA3-384", "SHA2-512", "SHA3-512"]

def tests(path):
    data = json.load(open(path))
    return ((data.get("mode") or data["algorithm"], g, t) for g in data["testGroups"] for t in g["tests"])

def conditioning(path):
    """The hash functions of Table 2, and outputs of one block."""
    for mode, g, t in tests(path):
        if "hashAlg" not in g and g.get("outputLen", 128) == 128:
            i = g["keyLen"] // 64 - 2
            yield (mode, i), (f"condition 5 {i} x{t['key']} x{t['pt']} => x{t['ct']}" if "ct" in t else
                              f"condition 6 {i} x x{t['inputString']} => x{t['requestedBits']}")
        elif g.get("hashAlg") in HASHES:
            s = format(int("1" + t["payload"], 16), "b")[1:1 + t["payloadLen"]]
            yield g["hashAlg"], f"condition 3 {HASHES.index(g['hashAlg'])} x b{s} => x{t['requestedBits']}"

def rbg2(path):
    """A test of a DRBG as calls on RBG2(P): the nonce is the end of the seed material, and a request with
    prediction resistance is a reseed request and a generate request."""
    for algorithm, g, t in tests(path):
        mode, plain = g["mode"], algorithm == "ctrDRBG" and not g["derFunc"]
        if mode not in HASHES and not mode.startswith("AES") or g.get("counterFieldLen", 128) != 128:
            continue
        kind, i = ({"hashDRBG": 1, "hmacDRBG": 2}[algorithm], HASHES.index(mode)) if mode in HASHES else \
            (4 - plain, int(mode[4:]) // 64 - 2)
        s, n, e = 256 if mode in HASHES else int(mode[4:]), g["returnedBitsLen"], g["entropyInputLen"]
        source = "3 0 0 0 x 1" if plain else "1 0 1"
        layer = (f"2 8 {kind} {i} {s} {e + g['nonceLen'] * (not plain)} {g['persoStringLen']} {g['additionalInputLen']} {n} 9 "
                 f"1 {source} {source} 0 0 x 1")
        answers, calls = [t["entropyInput"] + t["nonce"] * (not plain)], [f"1 1 {s} 0 0 x{t['persoString']}"]
        results, log = ["0"], [e if plain else 3 * s // 2]
        for o in t["otherInput"]:
            a = o["additionalInput"]
            if o["entropyInput"]:
                answers.append(o["entropyInput"]); calls.append(f"1 3 0 0 0 x{a}"); results.append("0")
                log.append(e if plain else s)
                a = ""
            if o["intendedUse"] == "generate":
                last = o is t["otherInput"][-1]
                calls.append(f"1 {2 if last else 9} 0 {n} {s} x{a}")
                results.append(f"x{t['returnedBits']}" if last else "0")
        yield (mode, kind, g["predResistance"]), (f"rbg {len(answers)} x{' x'.join(answers)} 1 {layer} {len(calls)} "
            f"{' '.join(calls)} => {' '.join(results)} " + " ".join(f"{m} 1 -1" for m in log))

shortest = lambda cases: dict(sorted(cases, key=lambda c: -len(c[1]))).values()
FORMATS = {"second-conditioning": lambda p: (l for _, l in conditioning(p)), "second-rbg2": lambda p: (l for _, l in rbg2(p)),
           "second-conditioning-first": lambda p: shortest(conditioning(p)), "second-rbg2-first": lambda p: shortest(rbg2(p))}
