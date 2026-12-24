"""Formats for the vectors of RFC 9846."""
import hashlib, hmac, json, math, os, re, warnings
from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.asymmetric import ec, x25519
from cryptography.hazmat.primitives.ciphers.aead import AESCCM, AESGCM, ChaCha20Poly1305
from cryptography.hazmat.primitives.hashes import SHA256, SHA384
from cryptography.hazmat.primitives.kdf.hkdf import HKDFExpand
from cryptography.x509 import load_der_x509_certificate
from acvp import cases

def kdf(path):
    """The four values stand for ClientHello, ServerHello and the two Finished messages."""
    for _, g, t in cases(path):
        psk, dhe = ("x" + t[k] if k.upper() in g["runningMode"] else "fail" for k in ("psk", "dhe"))
        ch, sh, sf, cf = ("x" + t[k + "Random"] for k in ("helloClient", "helloServer", "finishedServer", "finishedClient"))
        results = ("clientEarlyTraffic", "earlyExporterMaster", "clientHandshakeTraffic", "serverHandshakeTraffic",
                   "clientApplicationTraffic", "serverApplicationTraffic", "exporterMaster", "resumptionMaster")
        yield f"schedule-{g['hmacAlg'].replace('SHA2', 'SHA')} b0001101101111 {psk} {dhe} {ch} fail fail {sh} " \
              f"{'fail ' * 4}{sf} {'fail ' * 3}{cf} => " + " ".join("x" + t[k + "Secret"] for k in results)

def wycheproof(path):
    for g in json.load(open(path))["testGroups"]:
        for t in g["tests"]:
            yield g, t

def shares(path):
    """Compressed points and the all-zero secret are refused."""
    groups = {"secp256r1": 23, "secp384r1": 24, "secp521r1": 25, "curve25519": 29, "curve448": 30}
    for g, t in wycheproof(path):
        refused = t["result"] == "invalid" or "CompressedPublic" in t["flags"] or "ZeroSharedSecret" in t["flags"]
        yield f"shared-secret {groups[g['curve']]} x{t['private']} x{t['public']} => {'fail' if refused else 'x' + t['shared']}"

def signatures(path):
    for g, t in wycheproof(path):
        k, i = g["publicKey"], ("SHA-256", "SHA-384", "SHA-512").index(g.get("sha", "SHA-256"))
        if "pk" in k:
            scheme, key = 0x807 + (k["curve"] == "edwards448"), "x" + k["pk"]
        elif "wx" in k:
            scheme, key = 0x403 + 0x100 * i, f"{int(k['wx'], 16)} {int(k['wy'], 16)}"
        else:
            scheme, key = 0x804 + i if "sLen" in g else 0x401 + 0x100 * i, f"{int(k['modulus'], 16)} {int(k['publicExponent'], 16)}"
        yield f"verify {scheme} x{t['msg']} x{t['sig']} {key} => b{int(scheme % 256 != 1)}{int(t['result'] == 'valid')}"

def ccm8(path):
    for g, t in wycheproof(path):
        if (g["keySize"], g["ivSize"], g["tagSize"]) == (128, 96, 64):
            result = "x" + t["msg"] if t["result"] == "valid" else "fail"
            yield f"aead-decrypt 18 x{t['key']} x{t['iv']} x{t['aad']} x{t['ct']}{t['tag']} => {result}"

def records(path):
    """The records of a file of Botan or OpenSSL, whose fields may be absent."""
    for text in open(path).read().split("\n\n"):
        if r := dict(re.findall(r"^([\w.]+) = ?(?:\w+:)?(.*)$", text, re.M)):
            yield r

def openssl_kdf(path):
    """Three extractions and the expansions between them make up one schedule."""
    last = None
    for r in records(path):
        H, key = r.get("Ctrl.digest", "").replace("SHA2", "SHA"), "x" + r["Ctrl.key"] if "Ctrl.key" in r else "fail"
        if "Output" not in r or "Availablein" in r:
            continue
        if r["Ctrl.mode"] == "EXPAND_ONLY":
            yield f"HKDF-Expand-Label-{H} {key} x{r['Ctrl.label']} x{r['Ctrl.data']} {len(r['Output']) // 2} => x{r['Output']}"
            continue
        if r.get("Ctrl.salt", last) != last:
            continue
        inputs, last = inputs + [key] if "Ctrl.salt" in r else [key], r["Output"]
        psk, shared = (inputs + ["fail"])[:2]
        yield f"schedule-{H} b{('1', '000001', '000000001')[len(inputs) - 1]} {psk} {shared} {'fail ' * 13}=> x{r['Output']}"

def split(data, start, end):
    """Records or messages, each with its length in the bytes from start to end."""
    while len(data) >= end:
        n = end + int.from_bytes(data[start:end], "big")
        yield data[:n]
        data = data[n:]

def botan_records(path):
    """The keys are those of section 3 of RFC 8448. Cases that turn on the state of a connection are left out."""
    keys = {("Handshake", "Client"): "xdbfaa693d1762c5b666af5d950258d01 x5bd3c71b836e0b76bb73265f",
            ("Handshake", "Server"): "x3fce516009c21727d0f2e4e86ee403bc x5d313eb2671276ee13000b30",
            ("Application", "Client"): "x17422dda596ed5d9acd890e3c63f5051 x5b78923dee08579033e523d9",
            ("Application", "Server"): "x9f02283b6c9c07efc26bb9f2ac92e356 xcf782b88dd83549aadf1e984"}
    for r in records(path):
        side, stage = r["Side"], r.get("Keys")
        if "Output" in r and stage:
            t, content = r["Record"][:2], r["Record"][2:]
            pad = max(0, int(r.get("PadTo", 0)) - len(r["Record"]) // 2)
            yield f"protect 4865 {keys[stage, side]} 0 {int(t, 16)} x{content} {pad} => x{r['Output']}"
        elif "Output" in r:
            yield from plain(bytes.fromhex(r["Output"]), side == "Client" and "CompatMode" not in r)
        elif "Records" in r and "FinishedTranscripts" not in r:
            for record, result in zip(split(bytes.fromhex(r["Input"]), 3, 5), r["Records"].split(",")):
                if record[0] == 23:
                    yield f"deprotect 4865 {keys[stage, 'Server']} 0 {x(record)} => {int(result[:2], 16)} 771 x{result[2:]}"
                else:
                    yield f"plaintext {x(record)} => {record[0]} {record[1] * 256 + record[2]} x{result[2:]} b1"
        elif re.match("Invalid auth|incomplete|protected", r["Exception"]):
            yield f"deprotect 4865 {keys[stage, 'Server']} 0 x{r['Input']} => fail"
        elif re.match("malformed|empty", r["Exception"]) and r["Input"][:2] != "17":
            yield f"PermittedRecord x{r['Input']} b0 => b1101"
        elif re.match("Received unexpected", r["Exception"]) and "CompatMode" in r:
            yield f"PermittedRecord x{r['Input']} b0 => b0111"

def botan_extension(path):
    t = {"cookie": 44, "supported_groups": 10, "supported_versions": 43, "signature_algorithms_cert": 13}
    t = t[os.path.basename(path)[:-4]]
    for r in records(path):
        content = r.get("Expected_Content", "").replace(", ", "")
        result = "fail" if r["Exception"] else "x" + content if t == 44 else \
            " ".join(str(int(n, 16)) for n in re.findall("....", content))
        yield f"extension-data {t} x{r['Buffer']} => {result}"

def botan_hello(path):
    """Hello messages that cannot be read are refused, and so are those without extensions."""
    t, name = (1, "ClientHello") if "client" in path else (2, "ServerHello")
    for r in records(path):
        body = bytes.fromhex(r["Buffer"])
        if t == 1 and not r["Exception"] and r["AdditionalData"]:
            yield f"isTLS13 {x(body)} => b{'11' if r['Message_Type'][-2:] == '13' else '00'}"
        elif re.search("corrupt|Expected|size|legacy_version|compression is not|ompression method", r["Exception"]):
            yield f"{name} {x(bytes([t]) + len(body).to_bytes(3, 'big') + body)} => fail"

def mbedtls_exporter(path):
    for h, s, label, context, n, out in re.findall(r'exporter:PSA_ALG_SHA_(\d+):"(\w+)":"(.+?)":"(.*?)":(\d+):"(\w+)"', open(path).read()):
        yield f"TLS-Exporter-SHA-{h} x{s} {x(label.encode())} {x(context.encode())} {n} => x{out}"

# Captured connections. The plaintexts and keys are recovered here, and the captured bytes are the results.
x = lambda s: "x" + s.hex() if s is not None else "fail"
SUITES = {4865: (AESGCM, 16, 32), 4866: (AESGCM, 32, 48), 4867: (ChaCha20Poly1305, 32, 32), 4868: (AESCCM, 16, 32),
          4869: (lambda k: AESCCM(k, 8), 16, 32)}

def expand(secret, label, n, context=b""):
    label = b"tls13 " + label
    info = n.to_bytes(2, "big") + bytes([len(label)]) + label + bytes([len(context)]) + context
    return HKDFExpand((SHA256 if len(secret) == 32 else SHA384)(), n, info).derive(secret)

def decrypt(suite, key, iv, n, data, ad):
    try:
        return SUITES[suite][0](key).decrypt((int.from_bytes(iv, "big") ^ n).to_bytes(12, "big"), data, ad)
    except (InvalidTag, ValueError):
        return None

def connections(path):
    """A key log, then for each connection what the two sides sent. Lines of a key log within a connection have no random value."""
    log, *rest = open(path).read().split("connection\n")
    for text in rest:
        lines = [l.split() for l in (log + text).splitlines()]
        yield [(l[0], bytes.fromhex(l[1])) for l in lines if len(l) == 2], \
              lambda label, hello, lines=lines: [bytes.fromhex(l[2]) for l in lines if l[0] == label and l[1] in ("-", hello[6:38].hex())]

def plain(record, initial):
    yield f"plaintext {x(record)} => {record[0]} {record[1] * 256 + record[2]} {x(record[5:])} b1"
    yield f"PermittedRecord {x(record)} b{int(initial)} => b1{int(not initial or record[2] == 1)}11"

def extensions(hello):
    i = 39 + hello[38]
    if hello[0] == 1:
        i += 2 + int.from_bytes(hello[i:i + 2], "big")
        i += hello[i] - 2
    return {int.from_bytes(e[:2], "big"): e[4:] for e in split(hello[i + 5:], 2, 4)}

def shared(group, key, share):
    if group == 29:
        return x25519.X25519PrivateKey.from_private_bytes(key).exchange(x25519.X25519PublicKey.from_public_bytes(share))
    if group == 23:
        key = ec.derive_private_key(int.from_bytes(key, "big"), ec.SECP256R1())
        return key.exchange(ec.ECDH(), ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), share))
    p = 2 ** 2048 - 2 ** 1984 + (sum(2 ** 2100 // math.factorial(k) for k in range(400)) >> 182) * 2 ** 64 + 560316 * 2 ** 64 - 1
    return pow(int.from_bytes(share, "big"), int.from_bytes(key, "big"), p).to_bytes(256, "big")

def main(messages):
    """The thirteen places of a main handshake."""
    client, server = (list(split(messages[s], 1, 4)) for s in ("client", "server"))
    retry = len(server) > 1 and server[1][0] == 2
    find = lambda side, types: [next((m for m in side if m[0] == t), None) for t in types]
    return [client[0], *([server[0], client[1]] if retry else [None, None]), server[retry],
            *find(server, (8, 13, 11, 15, 20)), *find(client, (5, 11, 15, 20))]

def schedule(L, psk, dhe, M):
    """The binder key for resumption and the secrets after it, as far as the messages reach."""
    H = "sha256" if L == 32 else "sha384"
    digest = lambda *m: hashlib.new(H, b"".join(filter(None, m))).digest()
    if M[1]:
        M = [bytes([254, 0, 0, L]) + digest(M[0])] + M[1:]
    early = hmac.digest(bytes(L), psk or bytes(L), H)
    hs = hmac.digest(expand(early, b"derived", L, digest()), dhe or bytes(L), H)
    ms = hmac.digest(expand(hs, b"derived", L, digest()), bytes(L), H)
    return {name: expand(s, label, L, digest(*M[:n])) for name, s, label, n in (
        ("binder", early, b"res binder", 0), ("CLIENT_HANDSHAKE_TRAFFIC_SECRET", hs, b"c hs traffic", 4),
        ("SERVER_HANDSHAKE_TRAFFIC_SECRET", hs, b"s hs traffic", 4), ("CLIENT_TRAFFIC_SECRET_0", ms, b"c ap traffic", 9),
        ("SERVER_TRAFFIC_SECRET_0", ms, b"s ap traffic", 9), ("resumption", ms, b"res master", 13))}

def public(certificate):
    warnings.simplefilter("ignore")  # on serial numbers
    n = 5 + certificate[4] + 3
    key = load_der_x509_certificate(next(split(certificate[n:], 0, 3))[3:]).public_key()
    if hasattr(key, "public_numbers"):
        k = key.public_numbers()
        return f"{k.n} {k.e}" if hasattr(k, "n") else f"{k.x} {k.y}"
    return x(key.public_bytes_raw())

def handshake(client, server, secrets, private):
    """The checks on the messages of a main handshake, from the two streams of handshake messages."""
    client, server = list(split(client, 1, 4)), list(split(server, 1, 4))
    retry = len(server) > 1 and server[1][0] == 2
    hello, reply = client[retry], server[retry]
    suite = int.from_bytes(reply[39 + reply[38]:][:2], "big")
    H = f"SHA-{8 * SUITES[suite][2]}"
    versions = extensions(hello)[43]  # Values of drafts and reserved values are higher.
    yield f"isTLS13 {x(hello[4:])} => b{int(max(versions[1::2]) == 3)}1"
    yield f"PermittedClientHello {x(hello[4:])} => b1 b1"
    yield f"PermittedServerHello {x(reply[4:])} {x(hello[4:])} => b1"
    M = [client[0], server[0], hello, reply] if retry else [hello, reply]
    for sender, name, flight in (1, "SERVER", server[retry + 1:]), (0, "CLIENT", client[retry + 1:]):
        for m in flight:
            if m[0] == 15 and M[-1][0] == 11:
                yield f"CertificateVerify-verify-{H} {m[4] * 256 + m[5]} {sender} {x(m)} {len(M)} {' '.join(map(x, M))} {public(M[-1])} => b1"
            if m[0] == 20:
                n = len(M) - (2 if M[-1][0] == 15 and M[-2][0] == 11 else M[-1][0] == 11)
                c, v = (M[n:] + [None, None])[:2]
                for s in secrets(name + "_HANDSHAKE_TRAFFIC_SECRET", hello):
                    yield f"Finished-verify-{H} {x(s)} {x(m)} {x(c)} {x(v)} {' '.join(map(x, M[:n]))} => b1"
            M.append(m)
            if m[0] == 20:
                break
    for m in server:
        if m[0] == 4:
            yield f"PermittedTickets {x(m[4:])} => b1"
    if private:
        places = main({"client": b"".join(client), "server": b"".join(server)})
        names = "CLIENT_HANDSHAKE_TRAFFIC_SECRET SERVER_HANDSHAKE_TRAFFIC_SECRET CLIENT_TRAFFIC_SECRET_0 SERVER_TRAFFIC_SECRET_0 EXPORTER_SECRET"
        yield f"client {suite} b000000110111011 fail {x(private)} {' '.join(map(x, places))} => " + \
              " ".join(x(secrets(n, hello)[0]) for n in names.split()) + f" {x(places[8])} {x(places[12])}"

def tls_capture(path):
    """The secrets come from the key log, or from the server's private key and the tickets of earlier connections."""
    tickets = {}
    for sent, secrets in connections(path):
        messages = {side: b"".join(r[5:] for s, r in sent if s == side and r[0] == 22) for side in ("client", "server")}
        M = main(messages)
        hello, reply = M[2] or M[0], M[3]
        suite = int.from_bytes(reply[39 + reply[38]:][:2], "big")
        L = SUITES[suite][2]
        if private := dict(sent).get("server-private"):
            C, S = extensions(hello), extensions(reply)
            psk, dhe = tickets[next(split(C[41][2:], 0, 2))[2:]] if 41 in S else None, None
            if 51 in S:
                group, share = S[51][0] * 256 + S[51][1], next(e[4:] for e in split(C[51][2:], 2, 4) if e[:2] == S[51][:2])
                dhe = shared(group, private, share)
                yield f"key-share {group} {x(private)} => {x(S[51])}"
                yield f"shared-secret {group} {x(private)} {x(share)} => {x(dhe)}"
            secrets = lambda name, _: [s for n, s in schedule(L, psk, dhe, main(messages)).items() if n == name]
        for side in "server", "client":
            names = [side.upper() + n for n in ("_EARLY_TRAFFIC_SECRET", "_HANDSHAKE_TRAFFIC_SECRET", "_TRAFFIC_SECRET_0")]
            current, updates, n, initial = None, 0, 0, side == "client"
            for record in (r for s, r in sent if s == side):
                if record[0] != 23:
                    yield from plain(record, initial)
                    initial = False
                    continue
                later = [s for name in names for s in secrets(name, hello) if s != current]
                updated = current and expand(current, b"traffic upd", L)
                for s in filter(None, [current, *later, updated]):
                    key, iv, n = expand(s, b"key", SUITES[suite][1]), expand(s, b"iv", 12), n * (s == current)
                    if (inner := decrypt(suite, key, iv, n, record[5:], record[:5])) is not None:
                        break
                else:
                    break
                if s != current:
                    yield f"write-keys {suite} {x(s)} => {x(key)} {x(iv)}"
                if s == updated:
                    updates, first = updates + 1, x(secrets(names[2], hello)[0]) + " "
                    yield f"traffic-secrets-SHA-{8 * L} {updates} {first * 5}=> {first * 3}{x(s)} {x(s)} {x(s)}"
                content = inner.rstrip(b"\0")
                t, content, pad = content[-1], content[:-1], len(inner) - len(content)
                yield f"protect {suite} {x(key)} {x(iv)} {n} {t} {x(content)} {pad} => {x(record)}"
                yield f"deprotect {suite} {x(key)} {x(iv)} {n} {x(record)} => {t} 771 {x(content)}"
                messages[side] += content * (t == 22)
                current, n = s, n + 1
        yield from handshake(messages["client"], messages["server"], secrets, dict(sent).get("private"))
        if private:
            M = main(messages)
            s = schedule(L, psk, dhe, M)
            yield f"schedule-SHA-{8 * L} b001000110110111 {x(psk)} {x(dhe)} {' '.join(map(x, M))} => " \
                  f"{' '.join(map(x, s.values()))} {x(M[8])} {x(M[12])}"
            if psk:
                yield f"valid-binder {suite} {x(s['binder'])} 0 {' '.join(map(x, [hello, *(M[:2] if M[1] else [])]))} => b1"
            for m in split(messages["server"], 1, 4):
                if m[0] == 4:
                    nonce = m[13:13 + m[12]]
                    tickets[next(split(m[13 + m[12]:], 0, 2))[2:]] = psk = expand(s["resumption"], b"resumption", L, nonce)
                    yield f"ticket-PSK-SHA-{8 * L} {x(s['resumption'])} {x(nonce)} => {x(psk)}"

FORMATS = {"acvp-tls13": kdf, "wycheproof-tls-shares": shares, "wycheproof-tls-signatures": signatures,
           "wycheproof-ccm8": ccm8, "openssl-tls13-kdf": openssl_kdf, "botan-tls-records": botan_records,
           "botan-tls-extension": botan_extension, "botan-tls-hello": botan_hello,
           "mbedtls-exporter": mbedtls_exporter, "tls-capture": tls_capture}
