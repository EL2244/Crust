import json, os, sys
from acvp import cases
from Rfc9846 import tls_capture
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "random"))

def kdf(path):
    """The four strings stand for the two hello messages and the two Finished messages."""
    from tls_second import secrets_line
    names = {"c e traffic": "clientEarlyTraffic", "e exp master": "earlyExporterMaster",
             "c hs traffic": "clientHandshakeTraffic", "s hs traffic": "serverHandshakeTraffic",
             "c ap traffic": "clientApplicationTraffic", "s ap traffic": "serverApplicationTraffic",
             "exp master": "exporterMaster", "res master": "resumptionMaster"}
    for _, g, t in cases(path):
        words = ["fail"] * 15
        for i, k in (0, "psk"), (1, "dhe"), (2, "helloClientRandom"), (5, "helloServerRandom"), \
                    (10, "finishedServerRandom"), (14, "finishedClientRandom"):
            if i > 1 or k.upper() in g["runningMode"]:
                words[i] = "x" + t[k]
        yield secrets_line(g["hmacAlg"].replace("2-", "-"), words, {op: t[k + "Secret"] for op, k in names.items()})

def shares(path):
    """Wycheproof's public values as key shares. Compressed points and all-zero secrets are refused."""
    for g in json.load(open(path))["testGroups"]:
        code, n = {"secp256r1": (0x17, 65), "secp384r1": (0x18, 97), "secp521r1": (0x19, 133),
                   "curve25519": (0x1D, 32), "curve448": (0x1E, 56)}[g["curve"]]
        for t in g["tests"]:
            good = t["result"] != "invalid" and (code < 0x1D or int(t["shared"], 16))
            result = "fail 50 47" if len(t["public"]) != 2 * n else "x" + t["shared"] if good else "fail 47"
            yield f"receive b1 {code} x{t['private']} x{t['public']} => {result}"

def capture(path):
    """The traffic keys and the protected records of captured connections."""
    for op, suite, rest in (line.split(" ", 2) for line in tls_capture(path)):
        if op in ("write-keys", "protect"):
            op, rest = ("trafficKeys", rest) if op != "protect" else (op, rest.replace(" =>", " 16385 =>"))
            yield f"{op} x{int(suite):x} {rest}"

FORMATS = {"second-tls13-kdf": kdf, "second-tls13-shares": shares, "second-tls13-capture": capture}
