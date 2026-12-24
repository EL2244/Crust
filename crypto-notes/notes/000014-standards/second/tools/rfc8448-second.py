#!/usr/bin/env python3
"""rfc8448-second.py rfc8448.txt | awk '!seen[$0]++' > ../vectors/Rfc9846Second/rfc8448.vec: the traces of RFC 8448."""
import os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "random"))
from tls_second import *
from cryptography import x509

text, traces, field = open(sys.argv[1]).read(), [], None
d = bytes.fromhex(re.search(r"private exponent:(.*?)prime1", text, re.S)[1])
for line in text.splitlines():
    if re.match(r"[3-8]\.  ", line):
        traces.append([])
    elif traces and (m := re.match(r"   \{(\w+)\}  (.*)", line)):
        traces[-1].append((m[1], m[2], {}))
    elif traces and traces[-1] and (m := re.fullmatch(r"      (\w[\w ]*?)(?: \(\d+ octets\))?:  (.*)", line)):
        field = m[1]
        traces[-1][-1][2][field] = bytes(32) if "zero" in m[2] else b"" if "empty" in m[2] else bytes.fromhex(m[2])
    elif traces and traces[-1] and re.fullmatch(r"         [0-9a-f ]+", line):
        traces[-1][-1][2][field] += bytes.fromhex(line)

H, SUITE, other = "SHA-256", "x1301", {"client": "server", "server": "client"}
PLACE = {"EncryptedExtensions": 4, "CertificateRequest": 5, "EndOfEarlyData": 9}
for steps in traces[:5]:
    places, keys, secrets, extracted = [None] * 13, {}, {}, {}
    for role, title, f in steps:
        if m := re.match(r"construct an? (\w+)", title):
            name, M = m[1], f[m[1]]
            if name == "ClientHello":  # The record has the message with its binders.
                M = next(g["payload"] for _, _, g in steps if g.get("payload", b"").startswith(M))
            retry = name == "ServerHello" and M[6:38] == digest(H, b"HelloRetryRequest")
            if name == "ServerHello":
                out("isRetry", x(M), "=>", b(retry))
            out(f"parse-body 32 {M[0]}", x(M[4:]), "=>", *parse(BODIES[M[0]], M[4:]))
            if M[0] not in (5, 11, 15, 20):
                words = parse(BODIES[M[0]], M[4:])
                while isinstance(words[-1], str):
                    data, kind = words.pop(), (words.pop(), 6 if retry else M[0])
                    if kind in EXTENSIONS:
                        both("extension %d %d" % kind, EXTENSIONS[kind], bytes.fromhex(data[1:]))
            if name != "NewSessionTicket":
                places[{"ClientHello": 2 if places[1] else 0, "ServerHello": 1 if retry else 3, **PLACE,
                        **{k: i + (6 if role == "server" else 10) for i, k in
                           enumerate(("Certificate", "CertificateVerify", "Finished"))}}[name]] = M
        elif f and (m := re.match(r"derive (write|read) traffic keys for (\w+)", title)):
            keys[role if m[1] == "write" else other[role], m[2]] = f["key expanded"], f["iv expanded"]
            out("trafficKeys", SUITE, x(f["PRK"]), "=>", x(f["key expanded"]), x(f["iv expanded"]))
        elif f and (m := re.match(r'extract secret "(\w+)"', title)):
            extracted[m[1]] = f
        elif "key pair" in title:
            secrets[role] = (0x17 if "P-256" in title else 0x1D), f["private key"], f["public key"]
            out("share", secrets[role][0], x(f["private key"]), "=>", x(f["public key"]))
    psk, shared = extracted["early"]["IKM"], extracted["handshake"]["IKM"]
    connection = [x(psk if any(psk) else None), x(shared), *map(x, places)]
    for role in other:
        out("receive b1", secrets[role][0], x(secrets[role][1]), x(secrets[other[role]][2]), "=>", x(shared))
    for name, f in extracted.items():
        out(f"Extract-{H}", x(f["salt"]), x(f["IKM"]), "=>", x(f["secret"]))
    writing, known = {}, {name: f["secret"].hex() for name, f in extracted.items()}
    for role, title, f in steps:
        if "info" in f:
            label = re.search(r'"tls13 (.*?)"', title)[1] if '"' in title else "finished"
            out("write-HkdfLabel 32", x(b"tls13 " + label.encode()), x(f["hash"]), "=>", x(f["info"]))
            out(f"ExpandLabel-{H}", x(f["PRK"]), x(label.encode()), x(f["hash"]), 32, "=>", x(f["expanded"]))
            if "binder" in title:
                out("Truncate", x(places[0]), "=>", x(f["ClientHello prefix"]))
                known["res binder"] = f["PRK"].hex()
                out(f"binder-{H}", x(psk), "b0", x(places[0]), "=>", x(f["finished"]))
            elif label == "finished":
                i = 6 if role == "server" else 10
                out(f"finishedKey-{H}", x(f["PRK"]), "=>", x(f["expanded"]))
                out(f"verifyData-{H}", i // 10, x(places[i]), x(places[i + 1]), *connection, "=>", x(f["finished"]))
            elif label == "resumption":
                out(f"ticketPSK-{H}", x(f["PRK"]), x(f["hash"]), "=>", x(f["expanded"]))
            elif label != "derived":
                known[label] = f["expanded"].hex()
        elif m := re.match(r"derive write traffic keys for (\w+)", title):
            writing[role] = [*keys[role, m[1]], 0]
        elif m := re.match(r"send (\w+) record", title):
            kind = {"change_cipher_spec": 20, "alert": 21, "handshake": 22, "application_data": 23}[m[1]]
            record = f["complete record"]
            if record[0] != 23:
                out("plainRecord", kind, x(f["payload"]), b(record[2] == 1), "=>", x(record))
                out("receivePlain", x(record), "=>", kind, x(f["payload"]))
                continue
            key, iv, n = writing[role]
            out("protect", SUITE, x(key), x(iv), n, kind, x(f["payload"]), 0, 16385, "=>", x(record))
            out("deprotect b1 b1", SUITE, x(key), x(iv), n, x(record), 16385, "=>", kind, x(f["payload"]))
            writing[role][2] += 1
    out(secrets_line(H, connection, known))
    for i in 6, 10:
        if places[i]:
            context = through(H, places, i - 1)
            M = covered(i == 6, digest(H, context + places[i]))
            out(f"signedString-{H}", b(i == 6), x(context), x(places[i]), "=>", x(M))
            key = x509.load_der_x509_certificate(places[i][11:-2]).public_key()
            out("checkCertificateVerify x000404030804", x(M), x(places[i + 1]), *public(key), "=>")
            if i == 6 and places[7][4] == 8:  # The salt is read from the signature, which is then made again.
                n = key.public_numbers().n
                EM = pow(int.from_bytes(places[7][8:]), 65537, n).to_bytes(128)
                mask = b"".join(digest(H, EM[95:127] + j.to_bytes(4)) for j in range(3))
                salt = bytes(u ^ v for u, v in zip(EM[63:95], mask[63:]))
                out("certificateVerify 2052", x(M), "b1", x(number(n)), x(d), x(salt), "=>", x(places[7]))
            out("checkCertificateVerify x000404030804", x(M[:-1]), x(places[i + 1]), *public(key), "=> fail 51 fail 51")
