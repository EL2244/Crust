import json

def tests(path):
    return ((g, t) for g in json.load(open(path))["testGroups"] for t in g["tests"])

def mlkem(path):
    for g, t in tests(path):
        p, function = g["parameterSet"][7:], g.get("function")
        if function is None:
            yield f"second.ML-KEM.KeyGen {p} x{t['d']}{t['z']} => x{t['ek']} x{t['dk']} 0"
        elif function == "encapsulation":
            yield f"second.ML-KEM.Encaps {p} x{t['ek']} x{t['m']} => x{t['k']} x{t['c']} 0"
        elif function == "decapsulation" and "dk" in t:
            yield f"second.ML-KEM.Decaps {p} x{t['dk']} x{t['c']} => x{t['k']}"
        elif function == "encapsulationKeyCheck" and not t["testPassed"]:
            yield f"second.ML-KEM.Encaps {p} x{t['ek']} x => fail 1"
        elif function == "decapsulationKeyCheck" and not t["testPassed"]:
            yield f"second.ML-KEM.Decaps {p} x{t['dk']} x{'00' * {'512': 768, '768': 1088, '1024': 1568}[p]} => fail 1"

def lines(path):
    """The lines for the algorithms of ML-KEM among the vectors for FIPS 203."""
    for line in open(path).read().splitlines():
        left, _, right = line.partition(" => ")
        op, *a = left.split() or [""]
        p, _, name = op[7:].partition(".")
        name = name.removesuffix("_internal")
        if name in ("KeyGen", "Encaps", "Decaps") and "fail" not in line:
            a = [a[0] + a[1][1:]] if name == "KeyGen" else a
            yield f"second.ML-KEM.{name} {p} {' '.join(a)} => {right}{' 0' * (name != 'Decaps')}"

def tags(path):
    """The tags of key confirmation in SP 800-56A, for the algorithms that Table 1 has. KMAC has the string KC."""
    for g, t in tests(path):
        row = {"CMAC": "11", "KMAC_256": f"8 {g['macLen']} x4b43"}.get(g["keyAgreementMacType"])
        if row:
            yield f"second.MacTag {row} {g['macLen']} x{t['macKey']} x{t['macData']} x{t['tag']} => x{t['tag']}"

FORMATS = {"second-mlkem-acvp": mlkem, "second-mlkem-lines": lines, "second-kc-acvp": tags}
