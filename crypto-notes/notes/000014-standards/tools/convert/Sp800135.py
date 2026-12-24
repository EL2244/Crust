"""Formats for SP 800-135. A line for TLS 1.0 ends with the digests of MD5 that it needs, from Python's hashlib."""
import hashlib, re
from acvp import cases

def named(path):
    for _, g, t in cases(path):
        yield g.get("hashAlg", "").replace("SHA2-", "SHA-"), g, t

NAMES = {"CKY_I": "ckyInit", "CKY_R": "ckyResp", "Ni": "nInit", "Nr": "nResp", "g^xy": "gxy", "g^ir": "gir",
         "g^ir (new)": "girNew", "pre-shared-key": "preSharedKey", "SKEYID": "sKeyId", "SKEYID_d": "sKeyIdD",
         "SKEYID_a": "sKeyIdA", "SKEYID_e": "sKeyIdE", "SPIi": "spiInit", "SPIr": "spiResp", "SKEYSEED": "sKeySeed",
         "DKM": "derivedKeyingMaterial", "DKM(Child SA)": "derivedKeyingMaterialChild",
         "DKM(Child SA D-H)": "derivedKeyingMaterialDh", "SKEYSEED(Rekey)": "sKeySeedReKey"}

def cavp(path):
    """The tests of a CAVP file under the names of ACVP. All strings are whole bytes."""
    for group in re.split(r"^\[(?=SHA|TLS)", open(path).read(), flags=re.M)[1:]:
        H = re.findall(r"SHA-\d+", group.split("]")[0]) or [""]
        for test in group.split("COUNT")[1:]:
            camel = lambda k: re.sub(r"_(.)", lambda m: m[1].upper(), k)
            t = {NAMES.get(k) or camel(k): v for k, v in re.findall(r"^([^[\n]+) = (\w+)", test, re.M)}
            g = {k + "Length": 4 * len(v) for k, v in t.items()}
            yield H[0], g | {"dhLength": g.get("gxyLength", g.get("girLength")), "tlsVersion": "" if H[0] else "v1.0/1.1",
                             "authenticationMethod": "psk" if "preSharedKey" in t else "dsa"}, t

def bits(x, n, start=0):
    """n bits of a hexadecimal string, as an argument."""
    b = f"{int('1' + x, 16):b}"[1 + start:1 + start + n]
    return "b" + b if n % 8 else "x" + int("1" + b, 2).to_bytes(n // 8 + 1, "big")[1:].hex()

def padded(x, n, start):
    """The same as a result."""
    b = f"{int('1' + x, 16):b}"[1 + start:1 + start + n] + "0" * (-n % 8)
    return "x" + int("1" + b, 2).to_bytes(len(b) // 8 + 1, "big")[1:].hex()

def key(x, n, before=0):
    """The end of a key for HMAC. The server fills a key with zeros to whole bytes, also before it hashes it."""
    b = f"{int('1' + x, 16):b}"[1:1 + n]
    return "b" + b + "0" * (-(before + n) % 8)

def md5_pairs(secret, seed, n):
    """The messages that P_MD5 hashes for n bytes, with their digests."""
    pairs = {}
    def md5(m):
        pairs[m] = hashlib.md5(m).digest()
        return pairs[m]
    key = secret[:(len(secret) + 1) // 2]
    key = (md5(key) if len(key) > 64 else key).ljust(64, bytes(1))
    mac = lambda m: md5(bytes(b ^ 0x5C for b in key) + md5(bytes(b ^ 0x36 for b in key) + m))
    A = seed
    for _ in range(-(-n // 16)):
        A = mac(A)
        mac(A + seed)
    return "".join(f" x{m.hex()} x{d.hex()}" for m, d in pairs.items())

def ikev1(path, named=named):
    for H, g, t in named(path):
        i, r, gxy = bits(t["nInit"], g["nInitLength"]), bits(t["nResp"], g["nRespLength"]), bits(t["gxy"], g["dhLength"])
        cky = f"x{t['ckyInit']} x{t['ckyResp']}"
        if g["authenticationMethod"] == "psk":
            yield f"IKEv1-preshared-{H} {key(t['preSharedKey'], g['preSharedKeyLength'])} {i} {r} => x{t['sKeyId']}"
        else:
            last = key(t["nResp"], g["nRespLength"], g["nInitLength"])
            yield f"IKEv1-signature-{H} {i} {last} {gxy} => x{t['sKeyId']}" if g["authenticationMethod"] == "dsa" else \
                  f"IKEv1-encryption-{H} {i} {r} {cky} => x{t['sKeyId']}"
        yield f"IKEv1-dae-{H} x{t['sKeyId']} {gxy} {cky} => x{t['sKeyIdD']} x{t['sKeyIdA']} x{t['sKeyIdE']}"

def ikev2(path, named=named):
    for H, g, t in named(path):
        i, r = bits(t["nInit"], g["nInitLength"]), bits(t["nResp"], g["nRespLength"])
        old, new = bits(t["gir"], g["dhLength"]), bits(t["girNew"], g["dhLength"])
        n, m = g["derivedKeyingMaterialLength"], g["derivedKeyingMaterialChildLength"]
        seed, dkm, p = t["sKeySeed"], t["derivedKeyingMaterial"], 4 * len(t["sKeySeed"])
        yield f"IKEv2-SKEYSEED-{H} {i} {key(t['nResp'], g['nRespLength'], g['nInitLength'])} {old} => x{seed}"
        if n >= 3 * p:  # The output is cut into the seven keys.
            a = (n - 3 * p) // 5
            e = (n - 3 * p) // 2 - a
            lengths = [p, a, a, e, e, p, p]
            keys = " ".join(padded(dkm, l, sum(lengths[:j])) for j, l in enumerate(lengths))
            yield f"IKEv2-keys-{H} x{seed} {i} {r} x{t['spiInit']} x{t['spiResp']} {a} {e} => {keys}"
        S = "".join(f"{int('1' + t[k], 16):b}"[1:1 + l] for k, l in (
            ("nInit", g["nInitLength"]), ("nResp", g["nRespLength"]), ("spiInit", 64), ("spiResp", 64)))
        yield f"IKEv2-prf+-{H} x{seed} b{S} {n} => x{dkm}"
        d = bits(dkm, p)
        yield f"IKEv2-KEYMAT-{H} {d} x {i} {r} {m} => x{t['derivedKeyingMaterialChild']}"
        yield f"IKEv2-KEYMAT-{H} {d} {new} {i} {r} {m} => x{t['derivedKeyingMaterialDh']}"
        yield f"IKEv2-rekey-{H} {d} {new} {i} {r} => x{t['sKeySeedReKey']}"

def tls(path, named=named):
    for H, g, t in named(path):
        old, b, n = g["tlsVersion"] == "v1.0/1.1", bytes.fromhex, g["keyBlockLength"] // 8
        op = lambda name: f"TLS10-{name}" if old else f"{H.replace('-', '')}-{name}"
        pairs = lambda secret, seed, n: md5_pairs(b(secret), seed, n) if old else ""
        pre, master, c, s = t["preMasterSecret"], t["masterSecret"], t["clientRandom"], t["serverRandom"]
        if "sessionHash" in t:
            yield f"{op('extended')} x{pre} x{t['sessionHash']} => x{master}"
        else:
            ch, sh = t["clientHelloRandom"], t["serverHelloRandom"]
            yield f"{op('master')} x{pre} x{ch} x{sh}{pairs(pre, b'master secret' + b(ch + sh), 48)} => x{master}"
        yield f"{op('key-block')} x{master} x{s} x{c} {n}{pairs(master, b'key expansion' + b(s + c), n)} => x{t['keyBlock']}"

def x942(path):
    for H, g, t in named(path):
        if g["kdfType"] == "concatenation":
            yield f"X963-{H} x{t['zz']} {t['keyLen'] // 8} x{t['otherInfo']} => x{t['derivedKey']}"
            continue
        # The server puts the octets of a field right after its tag and length.
        fields = [t[k] for k in ("partyUInfo", "partyVInfo", "suppPubInfo", "suppPrivInfo")]
        rest = "".join(f"a{i}{len(x) // 2:02x}{x}" for i, x in enumerate(fields) if x)
        yield f"KM-{H} x{t['zz']} x{g['oid'][4:]} {t['keyLen'] // 8} x{rest} => x{t['derivedKey']}"

def ssh(path):
    for H, _, t in named(path):
        for X, k in zip("ABCDEF", (a + b for a in ("initialIv", "encryptionKey", "integrityKey") for b in ("Client", "Server"))):
            tail = f"x{t['h']} x{X.encode().hex()} x{t['sessionId']}"
            yield f"SSH-{H} x{t['k']} {tail} {4 * len(t[k])} => x{t[k]}"
            yield f"SSH-key-{H} {int(t['k'][8:], 16)} {tail} {len(t[k]) // 2} => x{t[k]}"

def srtp(path):
    for _, g, t in named(path):
        if not g["kdr"]:
            continue
        kdr = int(g["kdr"], 16)
        head = f"x{t['masterKey']} x{t['masterSalt']}"
        for p, index, first in ("srtp", t["index"], 0), ("srtcp", t["srtcpIndex"], 3):
            keys = [t[p + k] for k in ("Ke", "Ka", "Ks")]
            yield f"{p.upper()}-keys {head}{' 48' * (first > 0)} {kdr} x{index} " + \
                  " ".join(str(4 * len(k)) for k in keys) + " => " + " ".join("x" + k for k in keys)
            yield from (f"SRTP {head} {kdr} x{index} x0{first + i} {4 * len(k)} => x{k}" for i, k in enumerate(keys))

def snmp(path):
    for _, g, t in named(path):
        yield f"SNMP x{t['password'].encode().hex()} x{g['engineId']} => x{t['sharedKey']}"

def tpm(path):
    for _, _, t in named(path):
        yield f"TPM x{t['auth']} x{t['nonceEven']} x{t['nonceOdd']} => x{t['sKey']}"

def no_counter(path):
    """The tests for SP 800-108 whose modes, without a counter, are P_hash and IKEv1's KEYMAT."""
    for _, g, t in cases(path):
        H, n, k, x = g["macMode"][5:].replace("SHA2-", "SHA-"), g["keyOutLength"], t["keyIn"], t["fixedData"]
        if g["counterLocation"] != "none" or "HMAC" not in g["macMode"]:
            continue
        if g["kdfMode"] != "feedback":
            yield f"TLS-P-{H} x{k} x{x} {n // 8} => x{t['keyOut'][:n // 8 * 2]}"
        elif g["zeroLengthIv"] and "3-" not in H and "/" not in H:
            yield f"IKEv1-KEYMAT-{H} x{k} x{x[:6]} x{x[6:8]} x{x[8:16]} x{x[16:26]} x{x[26:]} {n} => x{t['keyOut']}"

def evp(path):
    """The records of one of OpenSSL's files. Repeated seeds are joined, as the KDF joins them."""
    for text in open(path).read().split("\n\n"):
        r = dict(re.findall(r"^(Output|Result|Reason) = (.*)", text, re.M))
        for name, value in re.findall(r"^Ctrl\.\S+ = ([\w-]+):(.*)", text, re.M):
            value = value.encode().hex() if name in ("seed", "pass", "type") else value.lower()
            name = name.removeprefix("hex")
            r[name] = r.get(name, "") * (name == "seed") + value
        if "digest" in r:
            r["digest"] = re.sub(r"^sha2?-?(1|\d{3})", r"SHA-\1", r["digest"]).replace("2-2", "2/2")
        if "\nKDF = " in "\n" + text:
            yield r

WRAP = {"id-aes128-wrap": ("608648016503040105", 16), "id-aes256-wrap": ("60864801650304012d", 32),
        "id-smime-alg-cms3deswrap": ("2a864886f70d0109100306", 24)}

def openssl(path):
    """Of the refusals, those that the text makes too. The others concern missing arguments and OpenSSL's policy."""
    kind, keys = re.search(r"evpkdf_([a-z]+)", path)[1], []
    for r in evp(path):
        H, out, why = r.get("digest"), r.get("Output", "").lower(), r.get("Reason")
        n = len(out) // 2
        if kind == "srtp" and why in (None, "invalid kdr", "invalid index length") and ("Result" in r) == bool(why):
            head, kdr, index = f"x{r['key']} x{r['salt']}", int(r.get("kdr", "0"), 0), r.get("index") or "0" * 12
            yield f"SRTP {head} {kdr} x{index} x0{r.get('label', 0)} {8 * n} => " + ("fail" if why else "x" + out)
            keys = keys[-2:] + ["x" + out]
            if r.get("label") == "5" and not why:  # SRTCP's index has 32 bits.
                yield f"SRTCP-keys {head} 32 {kdr} x{index} 128 160 112 => {' '.join(keys)}"
        elif kind == "snmp" and len(r.get("pass", "")) == 14:
            yield f"SNMP-password x{r['pass']} => b0"
        elif "Result" in r:
            continue
        elif kind == "snmp":
            yield f"SNMP x{r['pass']} x{r['eid']} => x{out}"
        elif kind == "ssh":
            yield f"SSH-{H} x{r['key']} x{r['xcghash']} x{r['type']} x{r['session_id']} {8 * n} => x{out}"
        elif kind == "tls":
            yield prf(H, r["secret"], r["seed"], out)
        elif kind == "ikev":
            nonces, mode = f"x{r['ni']} x{r['nr']}", r.get("mode", "0")
            yield (f"IKEv2-SKEYSEED-{H} {nonces} x{r['secret']}" if mode == "0" else
                   f"IKEv2-rekey-{H} x{r['key']} x{r['secret']} {nonces}" if mode == "2" else
                   f"IKEv2-KEYMAT-{H} x{r['key']} x{r.get('secret', '')} {nonces} {8 * n}" if "key" in r else
                   f"IKEv2-prf+-{H} x{r['seed']} x{r['ni']}{r['nr']}{r['spii']}{r['spir']} {8 * n}") + f" => x{out}"
        elif kind == "x":
            (oid, size), Z = WRAP[r["cekalg"]], r.get("secret") or r["key"]
            length = f"{8 * size:08x}" * ("use-keybits" not in r)
            fields = [r.get("ukm", r.get("partyu-info")), r.get("partyv-info"), r.get("supp-pubinfo", length), r.get("supp-privinfo")]
            rest = "".join(f"a{i}{len(x) // 2 + 2:02x}04{len(x) // 2:02x}{x}" for i, x in enumerate(fields) if x)
            yield f"KM-{H} x{Z} x{oid} {n} x{r.get('acvp-info', rest)} => x{out}"
            if rest == f"a2060404{length}" and n == size:
                yield f"KEK-{H} x{Z} x{oid} {n} => x{out}"

def prf(H, secret, seed, out):
    """The label is the start of the seed."""
    n = len(out) // 2
    old = f"TLS10-PRF x{secret} x x{seed} {n}{md5_pairs(bytes.fromhex(secret), bytes.fromhex(seed), n)}"
    return f"{old if H == 'md5-sha1' else f'TLS12-PRF-{H} x{secret} x x{seed} {n}'} => x{out}"

def botan_tls(path):
    for text in re.split(r"^\[", open(path).read(), flags=re.M)[1:]:
        H = re.findall(r"SHA-\d+", text.split("]")[0]) or ["md5-sha1"]
        for record in text.split("\n\n"):
            if r := dict(re.findall(r"^(\w+) = (\w*)", record, re.M)):
                yield prf(H[0], r["Secret"], r.get("Label", "") + r.get("Salt", ""), r["Output"].lower())

FORMATS = {"cavp-ikev1": lambda p: ikev1(p, cavp), "cavp-ikev2": lambda p: ikev2(p, cavp), "cavp-tls12": lambda p: tls(p, cavp),
           "openssl-kdf": openssl, "botan-tls": botan_tls,
           "acvp-ikev1": ikev1, "acvp-ikev2": ikev2, "acvp-tls12": tls, "acvp-no-counter": no_counter,
           "acvp-x942": x942, "acvp-ssh": ssh, "acvp-srtp": srtp, "acvp-snmp": snmp, "acvp-tpm": tpm}
