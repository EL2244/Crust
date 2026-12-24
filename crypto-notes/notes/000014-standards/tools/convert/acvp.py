"""Formats for the files of NIST's ACVP server (internalProjection.json). Cases of gigabytes (LDT) are left out."""
import json

def cases(path):
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            if g["testType"] != "LDT":
                yield data["algorithm"], g, t

def low(x, n):
    """The server puts the bits of a partial last byte at the top, and FIPS 202's h2b at the bottom."""
    x = x[:(n + 7) // 8 * 2]
    return x[:-2] + f"{int(x[-2:], 16) >> -n % 8:02x}" if n % 8 else x

def sha3(path):
    # Revision 1.0 of SHAKE has the bits of an output's partial byte at the bottom.
    out = (lambda x, n: x) if json.load(open(path))["revision"] == "1.0" else low
    for name, g, t in cases(path):
        op, xof = name.replace("SHAKE-", "SHAKE"), "SHAKE" in name
        if g["testType"] != "MCT":
            d = t["outLen"] if xof else 4 * len(t["md"])
            yield f"{op} x{low(t['msg'], t['len'])} {t['len']}{f' {d}' * xof} => x{out(t['md'], d)}"
            continue
        seed, lo, hi = t["msg"], g.get("minOutLen", 0) // 8, g.get("maxOutLen", 0) // 8
        length = hi
        for r in t["resultsArray"]:
            yield f"{op}-monte x{seed}{f' {length} {lo} {hi}' * xof} => x{r['md']}"
            seed, length = r["md"], lo + int(r["md"][-4:], 16) % (hi - lo + 1)

def aes(path):
    for _, g, t in cases(path):
        op, a, b = ("AES", "pt", "ct") if g["direction"] == "encrypt" else ("INVAES", "ct", "pt")
        for r in t.get("resultsArray", [t]):
            yield f"{op}-{g['keyLen']}{'-monte' * (r is not t)} x{r['key']} x{r[a]} => x{r[b]}"

def gcm(path):
    for name, g, t in cases(path):
        k, n, iv, a, tag, valid = t["key"], g["tagLen"], t["iv"], t["aad"], t["tag"], t.get("testPassed", True)
        if "salt" in t:  # XPN is GCM with the IV and a salt added.
            iv = f"{int(iv, 16) ^ int(t['salt'], 16):024x}"
        if g["direction"] == "encrypt":
            yield f"GMAC x{k} {n} x{iv} x{a} => x{tag}" if "GMAC" in name else \
                  f"GCM-AE x{k} {n} x{iv} x{t['pt']} x{a} => x{t['ct']} x{tag}"
        else:
            yield f"GMAC-verify x{k} {n} x{iv} x{a} x{tag} => b{int(valid)}" if "GMAC" in name else \
                  f"GCM-AD x{k} {n} x{iv} x{t['ct']} x{a} x{tag} => {'x' + t['pt'] if valid else 'fail'}"

def xecdh(path):
    for _, g, t in cases(path):
        op = g["curve"].replace("Curve", "X")
        if "z" in t:
            yield from (f"{op}-public x{t['private' + s]} => x{t['public' + s]}" for s in ("Iut", "Server"))
            yield f"{op}-shared x{t['privateIut']} x{t['publicServer']} => x{t['z']}"
        elif t.get("reason") == "most significant bit set":
            u = int.from_bytes(bytes.fromhex(t["publicKey"]), "little")
            yield f"{op}-public x{t['privateKey']} => x{(u - 2 ** 255).to_bytes(32, 'little').hex()}"
            yield f"decodeUCoordinate 255 x{t['publicKey']} => {u - 2 ** 255} {u}"
        elif t.get("testPassed", True):
            yield f"{op}-public x{t['privateKey']} => x{t['publicKey']}"
        else:
            yield f"{op}-shared x{t['privateKey']} x{t['publicKey']} => fail"

FORMATS = {"acvp-sha3": sha3, "acvp-aes": aes, "acvp-gcm": gcm, "acvp-xecdh": xecdh}
