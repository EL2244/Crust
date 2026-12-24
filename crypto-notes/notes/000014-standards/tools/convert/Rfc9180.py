import json, re

def hpke(v):
    """One set of Appendix A. For X25519 and X448 the private keys are printed as derived, before clamping."""
    x = lambda *names: " ".join("x" + v.get(n, "") for n in names)
    kem, mode, auth = v["kem_id"], v["mode"], "Auth" * (v["mode"] >= 2)
    suite = f"{kem} {v['kdf_id']} {v['aead_id']}"
    key = lambda n: x(n) if kem >= 32 else int(v[n], 16)
    for r in "ERS"[:2 + bool(auth)]:
        yield f"DeriveKeyPair {kem} {x('ikm' + r)} => {key(f'sk{r}m')} {x(f'pk{r}m')}"
    if kem < 32:
        yield f"GenerateKeyPair {kem} {x('ikmE')} => {x('skEm', 'pkEm')}"
    yield f"{auth}Encap {kem} {x('pkRm')} {key('skSm') if auth else ''} {x('ikmE')} => {x('shared_secret', 'enc')}"
    yield f"{auth}Decap {kem} {x('enc')} {key('skRm')} {x('pkSm') if auth else ''} => {x('shared_secret')}"
    schedule = f"{suite} {mode} {x('shared_secret', 'info', 'psk', 'psk_id')}"
    context = lambda seq: f"{x('key', 'base_nonce')} {seq} {x('exporter_secret')}"
    yield f"KeySchedule-values {schedule} => {x('key_schedule_context', 'secret')}"
    yield f"KeySchedule {schedule} => {context(0)}"
    S = f"{suite} {mode} {x('pkRm', 'info', 'psk', 'psk_id', 'skSm', 'ikmE')}"
    R = f"{suite} {mode} {x('enc', 'skRm', 'info', 'psk', 'psk_id', 'pkSm')}"
    yield f"SetupS {S} => {x('enc')} {context(0)}\nSetupR {R} => {context(0)}"
    for seq, e in enumerate(v["encryptions"]):
        seq = e.get("sequence number", seq)
        yield f"ComputeNonce {suite} {context(0)} {seq} => x{e['nonce']}"
        yield f"ContextS.Seal {suite} {context(seq)} x{e['aad']} x{e['pt']} => x{e['ct']}"
        yield f"ContextR.Open {suite} {context(seq)} x{e['aad']} x{e['ct']} => x{e['pt']}"
    if first := v["encryptions"][:3]:
        for op, a, b in ("ContextS.Seal", "pt", "ct"), ("ContextR.Open", "ct", "pt"):
            yield " ".join([op, suite, context(0), *(f"x{e['aad']} x{e[a]}" for e in first), "=>", *("x" + e[b] for e in first)])
        aad, pt, ct = (f"x{first[0][n]}" for n in ("aad", "pt", "ct"))
        yield f"Seal {S} {aad} {pt} => {x('enc')} {ct}\nOpen {R} {aad} {ct} => {pt}"
        if mode == 3:
            yield f"SealAuthPSK {suite} {x('pkRm', 'info')} {aad} {pt} {x('psk', 'psk_id', 'skSm', 'ikmE')} => {x('enc')} {ct}"
            yield f"OpenAuthPSK {suite} {x('enc', 'skRm', 'info')} {aad} {ct} {x('psk', 'psk_id', 'pkSm')} => {pt}"
    for e in v["exports"]:
        yield f"Export {suite} {context(0)} x{e['exporter_context']} {e['L']} => x{e['exported_value']}"
    yield f"SendExport {S} x{e['exporter_context']} {e['L']} => {x('enc')} x{e['exported_value']}"
    yield f"ReceiveExport {R} x{e['exporter_context']} {e['L']} => x{e['exported_value']}"

def hpke_json(path):
    for v in json.load(open(path)):
        yield from hpke(v)

def wycheproof_dh(path):
    """A compressed point and a shared secret of zeros are refused."""
    for group in json.load(open(path))["testGroups"]:
        kem = {"secp256r1": 16, "secp384r1": 17, "secp521r1": 18, "curve25519": 32, "curve448": 33}[group["curve"]]
        for t in group["tests"]:
            refused = t["result"] == "invalid" or (t["public"][:2] != "04" if kem < 32 else int(t["shared"], 16) == 0)
            sk = int(t["private"], 16) if kem < 32 else "x" + t["private"]
            yield f"DH {kem} {sk} x{t['public']} => {'fail' if refused else 'x' + t['shared']}"

def wycheproof_hpke(path, prefix="", opens="Opens", fail=lambda t: "fail"):
    """The base mode with X25519. The cases marked acceptable are those that the text accepts."""
    for group in json.load(open(path))["testGroups"]:
        suite = f"{group['kemId']} {group['kdfId']} {group['aeadId']} 0"
        for t in group["tests"]:
            x = lambda *names, t=t: " ".join("x" + t[n] for n in names)
            good, messages = t["result"] != "invalid", t.get("decryptions")
            if "skRm" in t and "enc" in t:
                R = f"{suite} {x('enc', 'skRm', 'info')} x x x"
                if messages:
                    yield " ".join([prefix + opens, R, *(x("aad", "ct", t=e) for e in messages), "=>",
                                    *(x("pt", t=e) if e["result"] == "valid" else "fail" for e in messages)])
                else:
                    yield f"{prefix}Open {R} {x('aad', 'ct')} => {x('pt') if good else fail(t)}"
            if "ikmE" in t and not messages:
                yield f"{prefix}Seal {suite} {x('pkRm', 'info')} x x x {x('ikmE', 'aad', 'pt')} => {x('enc', 'ct') if good else fail(t)}"

def botan(path, prefix="", opens="Opens"):
    """The sets for P-384. The others repeat the CFRG's file."""
    for block in open(path).read().split("\n\n"):
        t = dict(line.split(" = ") for line in block.splitlines() if " = " in line)
        if t.get("Kem") != "17":
            continue
        x = lambda *names: " ".join("x" + t.get(n, "") for n in names)
        suite = f"17 {t['Kdf']} {t['Aead']} {t['Mode']}"
        S = f"{suite} {x('PkRm', 'Info', 'Psk', 'PskId', 'SkSm', 'IkmE')}"
        R = f"{suite} {x('Enc', 'SkRm', 'Info', 'Psk', 'PskId', 'PkSm')}"
        if not prefix:
            for r in "ERS"[:2 + ("IkmS" in t)]:
                yield f"DeriveKeyPair 17 {x('Ikm' + r)} => {int(t[f'Sk{r}m'], 16)} {x(f'Pk{r}m')}"
            auth = "Auth" * ("PkSm" in t)
            yield f"{auth}Decap 17 {x('Enc')} {int(t['SkRm'], 16)} {x('PkSm') if auth else ''} => {x('SharedSecret')}"
        if "Ct" in t:
            aad, pt, ct = (["x" + s for s in t[n].split(",")] for n in ("Aad", "Pt", "Ct"))
            yield f"{prefix}Seal {S} {aad[0]} {pt[0]} => {x('Enc')} {ct[0]}"
            yield " ".join([prefix + opens, R, *(f"{a} {c}" for a, c in zip(aad, ct)), "=>", *pt])
        for context, value in zip(["", *t["ExportCtx"].split(",")], [t["ExportEmptyCtxVal"], *t["ExportVal"].split(",")]):
            yield f"{prefix}SendExport {S} x{context} {len(value) // 2} => {x('Enc')} x{value}"
            yield f"{prefix}ReceiveExport {R} x{context} {len(value) // 2} => x{value}"

def boringssl(path):
    """The sets of a file, with their lists of encryptions and exports. sender_seed is ikmE for the NIST curves. For
    X25519 it is skE, which no function takes, so ikmE is left out."""
    for part in open(path).read().split("\nmode")[1:]:
        head, *items = ("mode" + part).split("\n# e")
        read = lambda s: dict(re.findall(r"^(\w+) = ?(\w*)$", s, re.M))
        v = read(head)
        v |= {n: int(v[n]) for n in ("mode", "kem_id", "kdf_id", "aead_id")}
        v |= {"ikmE": v["sender_seed"]} if v["kem_id"] < 32 else {}
        yield v | {"encryptions": [read(s) for s in items if s[0] == "n"], "exports": [read(s) for s in items if s[0] == "x"]}

def boringssl_hpke(path):
    for v in boringssl(path):
        x = lambda *names: " ".join("x" + v.get(n, "") for n in names)
        kem, auth = v["kem_id"], "Auth" * (v["mode"] >= 2)
        key = lambda n: x(n) if kem >= 32 else int(v[n], 16)
        suite = f"{kem} {v['kdf_id']} {v['aead_id']} {v['mode']}"
        S, R = f"{suite} {x('pkRm', 'info', 'psk', 'psk_id', 'skSm', 'ikmE')}", f"{suite} {x('enc', 'skRm', 'info', 'psk', 'psk_id', 'pkSm')}"
        yield f"DeriveKeyPair {kem} {x('ikmR')} => {key('skRm')} {x('pkRm')}"
        yield f"{auth}Decap {kem} {x('enc')} {key('skRm')} {x('pkSm') if auth else ''} => {x('shared_secret')}"
        yield " ".join(["Opens", R, *(f"x{e['aad']} x{e['ct']}" for e in v["encryptions"]), "=>", *("x" + e["pt"] for e in v["encryptions"])])
        yield from (f"ReceiveExport {R} x{e['exporter_context']} {e['L']} => x{e['exported_value']}" for e in v["exports"])
        if "ikmE" in v:
            e = v["encryptions"][0]
            yield f"{auth}Encap {kem} {x('pkRm')} {key('skSm') if auth else ''} {x('ikmE')} => {x('shared_secret', 'enc')}"
            yield f"Seal {S} x{e['aad']} x{e['pt']} => {x('enc')} x{e['ct']}"
            yield from (f"SendExport {S} x{e['exporter_context']} {e['L']} => {x('enc')} x{e['exported_value']}" for e in v["exports"])

def boringssl_dhkem(path):
    """The kind of KEM, the private key, the encapsulated key and the shared secret, or None for a refusal."""
    keys = {}
    for part in open(path).read().split("\n\n"):
        r = dict(re.findall(r"^(\w+) = (\S*)$", part, re.M))
        if "Key" in r:
            keys[r["Key"] + "/Private"] = r.get("RawPrivate", r.get("ECPrivateScalar"))
        elif "Decapsulate" in r:
            yield {"P256": 16, "P384": 17, "X25519": 32}[r["KEM"].split("-")[1]], keys[r["Decapsulate"]], r["Input"], r.get("Output")

def boringssl_decap(path):
    for kem, sk, enc, secret in boringssl_dhkem(path):
        yield f"Decap {kem} x{enc} {'x' + sk if kem >= 32 else int(sk, 16)} => {'x' + secret if secret else 'fail'}"

FORMATS = {"wycheproof-hpke": wycheproof_hpke, "botan-hpke": botan,
           "boringssl-hpke": boringssl_hpke, "boringssl-dhkem": boringssl_decap,
           "hpke-json": hpke_json, "wycheproof-dhkem": wycheproof_dh}
