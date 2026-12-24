import hashlib, json, os
import Sp800135

h = bytes.fromhex
name = lambda s: s.replace("SHA2-", "SHA-")

def md5_pairs(run):
    """The pairs that stand for MD5: run is given an HMAC-MD5 and an MD5 that note each message that is hashed."""
    pairs = {}
    def md5(m):
        pairs[hashlib.sha256(m).hexdigest()] = hashlib.md5(m).hexdigest()
        return hashlib.md5(m).digest()
    def mac(k, m):
        k = (md5(k) if len(k) > 64 else k).ljust(64, b"\0")
        return md5(bytes(c ^ 0x5C for c in k) + md5(bytes(c ^ 0x36 for c in k) + m))
    run(mac, md5)
    return "".join(f" x{q} x{a}" for q, a in pairs.items())

def p_md5(mac, secret, seed, n):
    secret, a = secret[:(len(secret) + 1) // 2], seed
    for _ in range(-(-n // 16)):
        a = mac(secret, a)
        mac(secret, a + seed)

def tlv(tag, x):
    n = len(x).to_bytes((len(x).bit_length() + 7) // 8)
    return bytes([tag]) + (bytes([len(x)]) if len(x) < 128 else bytes([0x80 + len(n)]) + n) + x

def case(mode, g, t):
    H, x = name(g.get("hashAlg", "")), lambda *keys: " ".join("x" + t[k] for k in keys)
    bits = lambda k, n: f"x{t[k]} {g[n]}"
    if g.get("kdr") == "":  # Groups that give no rate are left out.
        return
    if mode == "ikev1":
        method = ["dsa", "pke", "psk"].index(g["authenticationMethod"])
        psk = " " + bits("preSharedKey", "preSharedKeyLength") if method == 2 else ""
        yield (f"IKEv1-{H} {method} {bits('nInit', 'nInitLength')} {bits('nResp', 'nRespLength')} {bits('gxy', 'dhLength')} "
               f"{x('ckyInit')} 64 {x('ckyResp')} 64{psk} => {x('sKeyId', 'sKeyIdD', 'sKeyIdA', 'sKeyIdE')}")
    elif mode == "ikev2":
        yield (f"IKEv2-{H} {g['derivedKeyingMaterialLength']} {g['derivedKeyingMaterialChildLength']} {x('spiInit', 'spiResp')} "
               f"{bits('nInit', 'nInitLength')} {bits('nResp', 'nRespLength')} {bits('gir', 'dhLength')} {bits('girNew', 'dhLength')} => "
               + x("sKeySeed", "derivedKeyingMaterial", "derivedKeyingMaterialChild", "derivedKeyingMaterialDh", "sKeySeedReKey"))
    elif mode == "tls":
        n, pairs = g["keyBlockLength"] // 8, ""
        if g["tlsVersion"] != "v1.2":
            H, pairs = "1.0", md5_pairs(lambda mac, _: (
                p_md5(mac, h(t["preMasterSecret"]), b"master secret" + h(t["clientHelloRandom"] + t["serverHelloRandom"]), 48),
                p_md5(mac, h(t["masterSecret"]), b"key expansion" + h(t["serverRandom"] + t["clientRandom"]), n)))
        yield (f"TLS-{H} {x('preMasterSecret', 'clientHelloRandom', 'serverHelloRandom', 'clientRandom', 'serverRandom')} {n}{pairs}"
               f" => {x('masterSecret', 'keyBlock')}")
    elif mode == "kdf":
        yield (f"TLS-extended-{H} {x('preMasterSecret', 'sessionHash', 'clientRandom', 'serverRandom')} {g['keyBlockLength'] // 8}"
               f" => {x('masterSecret', 'keyBlock')}")
    elif mode == "ansix9.63":
        yield f"X963-{H} {x('z')} {g['keyDataLength'] // 8} {x('sharedInfo')} => {x('keyData')}"
    elif mode == "ansix9.42" and g["kdfType"] == "DER":
        # The server puts each field directly under its tag, and leaves out the empty ones.
        fields = [h(t[k]) for k in ("partyUInfo", "partyVInfo", "suppPubInfo", "suppPrivInfo")]
        rest = b"".join(tlv(0xA0 + i, f) for i, f in enumerate(fields) if f)
        yield f"X942-{H} {x('zz')} {t['keyLen'] // 8} x{g['oid']} x{rest.hex()} => {x('derivedKey')}"
    elif mode == "ansix9.42":
        yield f"X942-{H} {x('zz')} {t['keyLen'] // 8} {x('otherInfo')} => {x('derivedKey')}"
    elif mode == "ssh":
        keys = [a + b for a in ("initialIv", "encryptionKey", "integrityKey") for b in ("Client", "Server")]
        for c, k in zip(b"ABCDEF", keys):
            yield f"SSH-{H} {x('k', 'h', 'sessionId')} x{c:x} {4 * len(t[k])} => {x(k)}"
        K = h(t["k"])[4:]
        if K[0] or K[1] > 127:  # the encoding is an mpint
            yield f"SSH-{H} {int.from_bytes(K, signed=True)} {x('h', 'sessionId')} {' '.join(str(len(t[k]) // 2) for k in keys[::2])} => {x(*keys)}"
    elif mode == "srtp":
        for w, i, p in ((0, "index", "srtp"), (48 if g["supports48BitSrtcpIndex"] else 32, "srtcpIndex", "srtcp")):
            keys = [p + k for k in ("Ke", "Ka", "Ks")]
            yield (f"SRTP {w} {x('masterKey', 'masterSalt')} {int(g['kdr'], 16)} {int(t[i], 16)} "
                   f"{' '.join(str(4 * len(t[k])) for k in keys)} => {x(*keys)}")
    elif mode == "snmp":
        yield f"SNMP-SHA-1 x{t['password'].encode().hex()} x{g['engineId']} => {x('sharedKey')}"
    elif mode == "tpm":
        yield f"TPM {x('auth', 'nonceEven', 'nonceOdd')} => {x('sKey')}"

def acvp(path, first=False):
    """With first, the first case of each group, but for long outputs of IKEv2."""
    data = json.load(open(path))
    for g in data["testGroups"]:
        if first and max(g.get("derivedKeyingMaterialLength", 0), g.get("derivedKeyingMaterialChildLength", 0)) > 2000:
            continue
        for t in g["tests"][:1 if first else None]:
            yield from ("second." + line for line in case(data["mode"].lower(), g, t))

def cavp(path):
    H = None
    for line in open(path):
        line = line.strip()
        if line.startswith("[SHA"):
            H = line[1:-1]
        elif line.startswith("Z ="):
            z = line.split("=")[1].strip()
        elif line.startswith("SharedInfo ="):
            info = line.split("=")[1].strip()
        elif line.startswith("key_data ="):
            k = line.split("=")[1].strip()
            yield f"second.X963-{H} x{z} {len(k) // 2} x{info} => x{k}"

def components(path):
    """CAVP's files for IKE and TLS, which the converter for the first text puts into the form of ACVP."""
    for H, g, t in Sp800135.cavp(path):
        g |= {"hashAlg": H, "tlsVersion": g["tlsVersion"] or "v1.2"}
        yield from ("second." + line for line in case(os.path.basename(path)[:5].rstrip(".f"), g, t))

FORMATS = {"second-app-kdf-cavp": components, "second-app-kdf": acvp, "second-app-kdf-first": lambda path: acvp(path, True), "second-x963-cavp": cavp}
