import hashlib, json, math, re

MAX = 10 ** 6  # max_hash_inputLen and max_H_inputBits
num = lambda s: int(s, 16)
named = lambda s: s.replace("SHA2-", "SHA-").replace("KMAC-", "KMAC")

def cases(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield g, t

def key(t, who):
    """The private key in the format of the file. A CRT key may come without d, which RSADP does not use."""
    f = lambda s: num(t.get(who + s, "0"))
    if who + "Dmp1" in t:
        return f"2 {f('N')} {f('E')} 0 {f('P')} {f('Q')} {f('Dmp1')} {f('Dmq1')} {f('Iqmp')}"
    return f"0 {f('N')} {f('D')}" if t["tcId"] % 2 else f"1 {f('P')} {f('Q')} {f('D')}"

def confirm(mac, k, n, direction, P, ids, K, eph, received):
    name = f"CMAC-{k}" if mac == "CMAC" else named(mac)
    return f"confirm-{name} {n} x4b43 {direction} {P} {k // 8} {n // 8} x{ids[0]} x{ids[1]} x x x{K} x{eph[0]} x{eph[1]} {received}"

def confirmed(g, t, ids, eph):
    """Party V sends the tag, and party U accepts it unless the test has changed it."""
    m = g["macConfiguration"]
    line = lambda P, received: confirm(m["macType"], m["keyLen"], m["macLen"], 1, P, ids, t["dkm"], eph, received)
    rest = "x" + t["dkm"][m["keyLen"] // 4:]
    if t["testPassed"]:
        yield f"{line(1, -1)} => x{t['tag']} {rest}"
        yield f"{line(0, 'x' + t['tag'])} => -1 {rest}"
    elif "DKM" not in t["testCaseDisposition"]:
        yield f"{line(0, 'x' + t['tag'])} => -1 fail 16"

def kas(path):
    for g, t in cases(path):
        U, V = ("iut", "server") if g["kasRole"] == "initiator" else ("server", "iut")
        ids, p, two = (g[U + "Id"], g[V + "Id"]), t["kdfParameter"], g["scheme"].startswith("KAS2")
        eph, L = (t[U + "C"], t[V + ("C" if two else "Nonce")]), f"{p['l']:08x}"
        if p["kdfType"] == "oneStep":
            name = "OneStep-" + named(p["auxFunction"])
            extra = f" {p['l']}" * ("KMAC" in name) + (" x" + p["salt"] if "salt" in p else "")
            method = f"x{p['algorithmId']}{L} x{ids[0]} x{ids[1]} x {p['l']} {MAX}{extra}"
        else:
            name = f"TwoStep-{p['kdfMode']}-{named(p['macMode'])}"
            method = f"x{L}{p['label']} x{ids[0]} x{ids[1]} x{p['context']} {p['l']} {p['counterLen']} x000201 x{p['salt']} x{p['iv']}"
        public = lambda who: f"{num(t[who + 'N'])} {num(t[who + 'E'])}"
        if two:
            runs = [("KAS2-U", f"{public(V)} x{t[U + 'Z']} x{eph[1]} {key(t, U)}"),
                    ("KAS2-V", f"{public(U)} x{t[V + 'Z']} x{eph[0]} {key(t, V)}")]
        else:
            runs = [("KAS1-U", f"{public(V)} x{t[U + 'Z']} x{eph[1]}"), ("KAS1-V", f"x{eph[0]} x{eph[1]} {key(t, V)}")]
        for op, args in runs:
            args, out = f"{args} {method}", f"x{t['dkm']} x{eph[0]} x{eph[1]}"
            if "DKM" in t["testCaseDisposition"]:
                yield f"{op}-{name}-differs {len(args.split())} {args} {out} => b1"
            else:
                yield f"{op}-{name} {args} => {out}"
        if "tag" in t:
            yield from confirmed(g, t, ids, eph)

def ssc(path):
    """Each component of Z. A failing test changes the components that it lists."""
    for g, t in cases(path):
        for sender, owner in ("iut", "server"), ("server", "iut"):
            if sender + "C" in t:
                Z, C = t[sender + "Z"], t[sender + "C"]
                if not t["testPassed"]:
                    yield f"RECOVER-differs {len(key(t, owner).split()) + 1} x{C} {key(t, owner)} x{Z} => b1"
                    continue
                yield f"GENERATE {num(t[owner + 'N'])} {num(t[owner + 'E'])} x{Z} => x{Z} x{C}"
                yield f"RECOVER x{C} {key(t, owner)} => x{Z}"

def kc(path):
    for g, t in cases(path):
        U, V = ("Iut", "Server") if g["kasRole"] == "initiator" else ("Server", "Iut")
        part = lambda f: [t["macData" + s].get(f, "") for s in (U, V)]
        P = int((g["keyConfirmationRole"] == "provider") == (V == "Iut"))
        both = g["keyConfirmationDirection"] == "bilateral"
        line = lambda Q, r: confirm(g["keyAgreementMacType"], g["keyLen"], g["macLen"], 2 if both else P, Q,
                                    part("partyId"), t["macKey"], part("ephemeralData"), r)
        yield f"{line(P, -1)} => x{t['tag']} {'fail 16' if both else 'x'}"
        if not both:
            yield f"{line(1 - P, 'x' + t['tag'])} => -1 x"

def seed(H, n, d, C):
    """The seed under a ciphertext, which the files do not give."""
    h = lambda x: hashlib.new(H.replace("-", ""), x).digest()
    EM, L = pow(num(C), d, n).to_bytes(len(C) // 2), len(h(b""))
    return bytes(a ^ b for a, b in zip(EM[1:1 + L], h(EM[1 + L:] + bytes(4)))).hex()

def kts(path):
    for g, t in cases(path):
        U, V = ("iut", "server") if g["kasRole"] == "initiator" else ("server", "iut")
        c, ids, C, K = g["ktsConfiguration"], (g[U + "Id"], g[V + "Id"]), t[U + "C"], t[U + "K"]
        H, n = named(c["hashAlg"]), num(t[V + "N"])
        A = f"{g['l']:08x}{ids[0]}{ids[1]}{t['ktsParameter']['label']}" if c["associatedDataPattern"] else ""
        yield f"decrypt-{H}-{H} {MAX} x{C} x{A} {key(t, V)} => x{K} x{K} x{C} x"
        yield f"encrypt-{H}-{H} {MAX} {n} {num(t[V + 'E'])} x{K} x{A} x{seed(H, n, num(t[V + 'D']), C)} => x{C} x{K} x{C} x"
        yield from confirmed(g, t, ids, (C, ""))

def primitive(path):
    for g, t in cases(path):
        for r in t.get("resultsArray", []):
            if r["testPassed"]:
                yield f"RSAEP {num(r['n'])} {num(r['e'])} {num(r['plainText'])} => {num(r['cipherText'])}"
        if "ct" in t:
            n, e, d, p, q = (num(t[s]) for s in "nedpq")
            K = f"2 {n} {e} {d} {p} {q} {num(t['dmp1'])} {num(t['dmq1'])} {num(t['iqmp'])}" if t["dmp1"] else f"0 {n} {d}"
            yield f"RSADP {num(t['ct'])} {K} => {num(t['pt']) if t['testPassed'] else 'fail 7'}"

def keygen(path):
    """Generation from the primes, recovery of the primes, and validation. The files leave out d."""
    for g, t in cases(path):
        if t.get("iqmp"):
            n, e, p, q, dP, dQ, qInv = (num(t[s]) for s in "n e p q dmp1 dmq1 iqmp".split())
            d = pow(e, -1, math.lcm(p - 1, q - 1))
            nBits, eBits = g["modulo"], e.bit_length()
            for i, K in enumerate([f"0 {n} {d}", f"1 {p} {q} {d}", f"2 {n} {e} {d} {p} {q} {dP} {dQ} {qInv}"]):
                yield f"generate 112 {nBits} 0 {e} {i} 2 -1 {p} {q} => {n} {e} {K}"
                yield f"generate 112 {nBits} 1 {eBits} {i} 2 {e} {p} {q} => {n} {e} {K}"
                for intended in f"0 {e}", f"1 {eBits}", "2 0":
                    yield f"validate -1 112 {nBits} {intended} {n} {e} {K} => 1"
            yield f"recover {n} {e} {d} => {max(p, q)} {min(p, q)}"
            yield f"validate 2 112 {nBits} 2 0 {n} {e} 0 {n} {d} 2 3 5 7 11 13 17 19 23 => 1"

def wycheproof(path):
    for g, t in cases(path):
        k = {s: num(v) for s, v in g["privateKey"].items()}
        n, C = k["modulus"], t["ct"]
        K = " ".join(str(k[s]) for s in "modulus publicExponent privateExponent prime1 prime2 exponent1 exponent2 coefficient".split())
        wrong = len(C) // 2 != (n.bit_length() + 7) // 8 or not 1 < num(C or "0") < n - 1
        out = "fail 10 fail 10" if wrong else "fail 9 fail 9" if t["result"] == "invalid" else f"x{t['msg']} x{t['msg']} x{C} x"
        yield f"decrypt-{g['sha']}-{g['mgfSha']} {MAX} x{C} x{t['label']} 2 {K} => {out}"

def laboratories(path):
    f = {}
    for name, value in re.findall(r"# ([\w ]+): *\n([\da-f \n]+)", open(path).read().replace("\r", "")):
        f[name] = "".join(value.split())
        if name == "Encryption":
            n, e, K, C = num(f["Modulus"]), num(f["Public exponent"]), f["Message"], f["Encryption"]
            yield f"encrypt-SHA-1-SHA-1 {MAX} {n} {e} x{K} x x{f['Seed']} => x{C} x{K} x{C} x"
            yield f"decrypt-SHA-1-SHA-1 {MAX} x{C} x 0 {n} {num(f['Exponent'])} => x{K} x{K} x{C} x"

FORMATS = {"second-56b-" + f.__name__: f for f in (kas, ssc, kc, kts, primitive, keygen, wycheproof, laboratories)}
