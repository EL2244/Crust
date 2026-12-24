import json, Sp800232

def aead(k, n, a, alen, p, c, plen, t, lam, valid, masked=False):
    e, d = ("E", "D") if masked else ("enc", "dec")
    if valid:
        yield f"second.{e} x{k} x{n} x{a} {alen} x{p} {plen} {lam} => x{c} x{t}"
    yield f"second.{d} x{k} x{n} x{a} {alen} x{c} {plen} x{t} {lam} => {'x' + p if valid else 'fail'}"

def acvp(path, limit=10 ** 9):
    """The tests whose strings have at most limit bits each."""
    data = json.load(open(path))
    for g in data["testGroups"]:
        for t in g["tests"]:
            if max(v for k, v in t.items() if k.lower().endswith("len")) > limit:
                continue
            if data["mode"] == "AEAD128":
                yield from aead(t["key"] + t.get("secondKey", ""), t["nonce"], t["ad"], t["adLen"], t["pt"], t["ct"],
                                t["payloadLen"], t["tag"], t["tagLen"], t.get("testPassed", True), "secondKey" in t)
            else:
                L = f" {t['outLen']}" if "outLen" in t else ""
                Z = f" x{t['cs']} {t['csLen']}" if "cs" in t else ""
                yield f"second.{data['mode']} x{t['msg']} {t['len']}{L}{Z} => x{t['md']}"

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield from aead(t["key"], t["iv"], t["aad"], 4 * len(t["aad"]), t["msg"], t["ct"], 4 * len(t["ct"]),
                            t["tag"], g["tagSize"], t["result"] == "valid")

def renamed(name):
    return lambda path: ("second." + line.removeprefix("Ascon-").removeprefix("AEAD128.") for line in Sp800232.FORMATS[name](path))

FORMATS = {"ascon-c-second": renamed("ascon-c"), "openssl-ascon-second": renamed("openssl-ascon"),
           "acvp-ascon-second": acvp, "acvp-ascon-second-short": lambda path: acvp(path, 4096),
           "wycheproof-ascon-second": wycheproof}
