import json
from Rfc8554 import hss
from Sp800208 import sets, trees

def lines(given):
    """The vectors of the first text for keys and signatures of XMSS and XMSS^MT, without the one-time keys."""
    for line in given:
        left, _, right = line.partition(" => ")
        (op, *a), out = left.split(), right.split()
        name, single = op.rstrip("*"), op.startswith("XMSS_")
        if name not in ("XMSS_keyGen XMSS_verify XMSSMT_verify XMSS'_keyGen XMSS'_sign External.keygen External.sign").split():
            continue
        if op[-1] != "*":
            shape, a = f"{int(not single)} {a[0]}", a[1:]
        else:
            h, d = int(a[1]), 1 if single else int(a[2])
            shape, a = f"2 {int(a[0]) - 1} {h // d} {d} {h}", a[3 - single:]
        if out == ["fail"]:
            continue
        if name == "XMSS_keyGen":
            op, out = "XMSS", out[1:]
        elif "verify" in name:
            op = name.replace("_", ".")
        elif name in ("XMSS'_keyGen", "XMSS'_sign"):
            op, out = name[6:], [out[1]] + out[3:]
        elif name == "External.keygen":
            # The draws and skips are listed by t. The requests are those that the device makes.
            count, groups, t, path = int(a[0]), [a[i:i + 3] for i in range(4, len(a), 3)], 0, []
            while t < len(groups):
                path += groups[t]
                t += int(groups[t][2]) + 1
            op, a = "Device.keyGen", a[:4] + [str(len(path) // 3)] + path
            states = out[1 + 2 * count:]
            out = out[:1] + out[2:1 + 2 * count:2] + [v for i, v in enumerate(states) if i % 6 not in (0, 2)]
        else:
            op, a, out = "Device.sign", a[:7] + [str(len(a[7:]) // 2)] + a[8::2], out[-1:]
        yield f"second.{op} {shape} {' '.join(a)} => {' '.join(out)}"

def acvp(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            key = t.get("publicKey") or g["publicKey"]
            if "seed" in t:
                yield f"second.Lms.keyGen {int(key[:8], 16)} {int(key[8:16], 16)} x{t['seed']} x{t['i']} => x{key} 0"
            else:
                yield f"second.Lms.verify x{key} x{t['signature']} x{t['message']} => {int(t.get('testPassed', True))}"

def lms(given):
    """The keys, signatures and verdicts among the vectors for RFC 8554 and RFC 9858."""
    for line in given:
        left, _, right = line.partition(" => ")
        op, *a = left.split() or [""]
        if op in ("LMS.verify", "HSS.verify"):
            yield f"second.{op.title()[:3]}.verify {' '.join(a[:3])} => {right.split()[0]}"
        elif op in ("LMS.keyPair", "LMS.sign") and "fail" not in line:
            yield f"second.Lms.{op[4:].replace('Pair', 'Gen')} {' '.join(a)} => {right}"

def verdicts(path):
    """The signatures that have the length of their parameter set."""
    for c in sets(path):
        if len(c["sig"]) == c["skip"] + c["n"] * (1 + c["layers"] * (c["n"] + 3 + c["height"])):
            yield f"{c['name']}_verify {c['oid']} x{c['sig']} x{c['M']} x{c['PK']} => b{int(c['valid'])}"

read = lambda path: open(path).read().splitlines()
FORMATS = {"second-lms-lines": lambda p: lms(read(p)), "second-stateful-lines": lambda p: lines(read(p)),
           "second-lms-acvp": acvp, "second-approved-hss": lambda p: lms(hss(p)),
           "second-approved-verdicts": lambda p: lines(verdicts(p)),
           "second-approved-low-trees": lambda p: lines(trees(p, lambda c: c["height"] < 10)),
           "second-approved-trees": lambda p: lines(trees(p, lambda c: c["height"] == 10))}
