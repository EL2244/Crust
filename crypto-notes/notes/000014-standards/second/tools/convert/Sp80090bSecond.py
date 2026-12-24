import json

HASHES = ["SHA-1", "SHA2-224", "SHA2-256", "SHA2-384", "SHA2-512", "SHA2-512/224", "SHA2-512/256"]

def acvp(path):
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            if data["mode"] == "AES-CBC-MAC":
                yield f"condition 3 x{t['key']} x{t['pt']} => 128 128 x{t['ct']}"
            elif data["mode"] == "Hash_DF":
                n, size = t["payloadLen"], 4 * len(t["requestedBits"])
                x = "x" + t["payload"] if n % 8 == 0 else "b" + f"{int('1' + t['payload'], 16):b}"[1:n + 1]
                yield f"condition 5 0 {HASHES.index(g['hashAlg'])} {x} => {size} {size} x{t['requestedBits']}"
            elif g["outputLen"] == g["keyLen"]:  # the output length of Table 1
                yield f"condition 6 {g['keyLen']} x{t['inputString']} => 128 128 x{t['requestedBits']}"

def cutoffs(path):
    """The cutoff for one bit of entropy is one more than CRITBINOM(W, 1/2, 1 - α)."""
    for _, W, _, d, _, _, _, C in map(str.split, open(path)):
        yield f"CRITBINOM {W} 1 2 {int(d) - 1} {d} => {int(C) - 1}"

FORMATS = {"second-cutoffs": cutoffs, "second-conditioning-acvp": acvp}
