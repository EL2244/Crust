import json
import Sp80090a

def acvp(path):
    return scripts(json.load(open(path)))

def other(cases):
    """Tests from other files, which the converter for the first text puts into the form of ACVP."""
    return lambda path: (line for algorithm, g, t in cases(path)
                         for _, line in scripts({"algorithm": algorithm, "testGroups": [g | {"tests": [t]}]}))

def scripts(data):
    """Each test as a script for the functions of section 9. TDEA is left out."""
    for g in data["testGroups"]:
        mode, ctr, pr = g["mode"].replace("SHA2", "SHA"), data["algorithm"] == "ctrDRBG", int(g["predResistance"])
        if mode == "TDES":
            continue
        op = {"hashDRBG": "Hash_DRBG-", "hmacDRBG": "HMAC_DRBG-", "ctrDRBG": "CTR_DRBG-" + "df-" * g["derFunc"]}
        s = 128 if mode in ("SHA-1", "AES-128") else 192 if mode[-3:] in ("224", "192") else 256
        e, n = g["entropyInputLen"], g["returnedBitsLen"]
        call = lambda p: f"{s} {e if ctr and not g['derFunc'] else s} {e} {p} "
        for t in g["tests"]:
            line = (f"{op[data['algorithm']]}{mode} {s} 1 {e} {g['nonceLen']} {g['persoStringLen']} "
                    f"{g['additionalInputLen']} {n} {2**48} {g.get('counterFieldLen', 128)} 1 "
                    f"0 x{t['entropyInput']} 1 {s} {pr} x{t['persoString']} x{t['nonce']}")
            want = call(pr) + "0"
            for o in t["otherInput"]:
                last = o is t["otherInput"][-1]
                if o["entropyInput"]:
                    line += f" 0 x{o['entropyInput']}"
                    want += " " + call(pr).strip()
                line += (f" 2 0 {pr}" if o["intendedUse"] == "reSeed" else f" {3 if last else 8} 0 {n} {s} {pr}")
                line += f" x{o['additionalInput']}"
                want += f" x{t['returnedBits']}" if last else " 0"
            yield (mode, g["derFunc"], pr), f"{line} => {want}"

FORMATS = {"acvp-drbg-second": lambda path: (l for _, l in acvp(path)),
           "acvp-drbg-second-one": lambda path: dict(acvp(path)).values(),
           "openssl-drbg-second": other(Sp80090a.openssl), "boringssl-drbg-second": other(Sp80090a.boringssl),
           "botan-drbg-second": other(Sp80090a.botan), "cavp-drbg-second": other(Sp80090a.cavp)}
