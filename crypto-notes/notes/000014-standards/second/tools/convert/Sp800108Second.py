import json, re
from common import rsp

# The fields are numbered chain, counter, label, separator, context, length. Fixed data in one piece is a context.
ORDERS = {"before fixed data": "000104", "after fixed data": "000401", "middle fixed data": "00020104",
          "before iterator": "010004", "none": "000104"}
MODES = {"counter": 1, "feedback": 2, "double pipeline iteration": 3}

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            if "KMAC" in g["macMode"]:
                yield f"KDF-{g['macMode']} x{t['keyDerivationKey']} x{t['context']} {t['derivedKeyLength']} " \
                      f"x{t['label']} => x{t['derivedKey']}"
            elif "TDES" not in g["macMode"]:
                label, context, where = "x", "x" + t["fixedData"], g["counterLocation"]
                if where == "middle fixed data":
                    bits, at = f"{int(t['fixedData'], 16):0{4 * len(t['fixedData'])}b}", t["breakLocation"]
                    label, context = "b" + bits[:at], "b" + bits[at:]
                yield f"KDF-{g['macMode']} {MODES[g['kdfMode']]} {g['counterLength'] or -1} x{ORDERS[where]} 0 " \
                      f"x{t['keyIn']} {label} {context} x{t['iv']} {g['keyOutLength']} => x{t['keyOut']}"

def cavp(path):
    r = {}
    for part in open(path).read().split("\n\n"):
        r.update(re.findall(r"(\w+) ?= ?(\w*)", part))
        if "COUNT" in part and "TDES" not in r["PRF"]:
            prf = re.sub(r"SHA(?=\d\d\d)", "SHA2-", r["PRF"].replace("_", "-")).replace("SHA1", "SHA-1")
            where = r["CTRLOCATION"].split("_")[0].lower() + " fixed data"
            label, context = (r["DataBeforeCtrData"], r["DataAfterCtrData"]) if "middle" in where else ("", r["FixedInputData"])
            yield f"KDF-{prf} 1 {r['RLEN'].split('_')[0]} x{ORDERS[where]} 0 x{r['KI']} x{label} x{context} x {r['L']} => x{r['KO']}"

def cavp_iterated(path):
    where = {"BEFORE_ITER": "before iterator", "AFTER_ITER": "before fixed data", "AFTER_FIXED": "after fixed data", None: "none"}
    for r in rsp(path):
        if "KO" in r and "TDES" not in r["PRF"]:
            prf = re.sub(r"SHA(?=\d\d\d)", "SHA2-", r["PRF"].replace("_", "-")).replace("SHA1", "SHA-1")
            yield (f"KDF-{prf} {2 if 'Feedback' in path else 3} {r.get('RLEN', '-1').split('_')[0]} x{ORDERS[where[r.get('CTRLOCATION')]]} "
                   f"0 x{r['KI']} x x{r['FixedInputData']} x{r.get('IV', '')} {r['L']} => x{r['KO']}")

FORMATS = {"second-acvp-kbkdf": acvp, "second-cavp-kbkdf": cavp, "second-cavp-kbkdf-iterated": cavp_iterated}
