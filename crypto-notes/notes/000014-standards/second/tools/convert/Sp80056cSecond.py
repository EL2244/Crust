import json
from Sp800108Second import MODES, ORDERS

def line(op, args, out, passed):
    """A test that is marked as failing has a wrong output, from which the right one differs."""
    args, out = args.split(), " ".join("x" + o for o in out)
    return f"{op} {' '.join(args)} => {out}" if passed else f"{op}-differs {len(args)} {' '.join(args)} {out} => b1"

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        c = g.get("kdfConfiguration") or g["kdfMultiExpansionConfiguration"]
        for t in g["tests"]:
            p, passed = t.get("kdfParameter") or t["kdfMultiExpansionParameter"], t.get("testPassed", True)
            salt = "-1" if c.get("saltMethod", "default") == "default" else "x" + p["salt"]
            if "dkm" in t:
                party = lambda s: t[s]["partyId"] + t[s].get("ephemeralData", "")
                info, out = party("fixedInfoPartyU") + party("fixedInfoPartyV"), [t["dkm"]]
            if c["kdfType"] == "oneStep":  # The pattern t||… puts T after Z.
                yield line(f"one-step-{c['auxFunction']}",
                           f"-1 -1 1000000 x{p['z']} x{p.get('t', '')} {salt} {p['l']} x{info}{p['l']:08x}", out, passed)
            elif c["kdfType"] == "oneStepNoCounter":  # One call of H.
                yield line(f"H-{c['auxFunction']}", f"{salt} {p['l']} x{p['z']}{p['t']}{info}{p['l']:08x}", out, passed)
            else:
                hkdf = c["kdfType"] == "hkdf"
                mac, mode, r, order, iv = ("HMAC-" + c["hmacAlg"], 2, 8, "000401", "") if hkdf else \
                    (c["macMode"], MODES[c["kdfMode"]], c["counterLen"], ORDERS[c["counterLocation"]], p["iv"])
                if "dkm" in t:  # The KDF appends [L]_2 to the context.
                    order, asked = order.replace("04", "0405"), f"{p['l']} x{iv} x x{info}"
                else:
                    asked = " ".join(f"{q['l']} x{iv} x x{q['fixedInfo']}" for q in p["iterationParameters"])
                    out = t["dkms"]
                yield line(f"two-step-{mac}", f"{mode} {r} x{order} 32 x{p['z']} x{p.get('t', '')} {salt} {asked}", out, passed)

def wycheproof(path):
    """HKDF as the two-step method, where HKDF has an output that is not empty."""
    data = json.load(open(path))
    mac = data["algorithm"].replace("HKDF-SHA-", "HMAC-SHA2-").replace("SHA2-1", "SHA-1")
    for g in data["testGroups"]:
        for t in g["tests"]:
            if t["result"] == "valid" and t["size"]:
                salt = "x" + t["salt"] if t["salt"] else "-1"
                yield f"two-step-{mac} 2 8 x000401 0 x{t['ikm']} x {salt} {8 * t['size']} x x x{t['info']} => x{t['okm']}"

FORMATS = {"second-acvp-kda": acvp, "second-wycheproof-hkdf": wycheproof}
