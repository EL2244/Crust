#!/usr/bin/env python3
"""extract.py SOURCES: writes into SOURCES/extracted the files whose values are taken from program text, pages or
captured connections in the repositories that fetch-vectors.py clones."""
import gzip, os, re, struct, sys
root = sys.argv[1]
read = lambda path: open(f"{root}/{path}", "rb").read()

def cutoffs():
    """The tables give the cutoff less half the window."""
    text = re.sub(r"/\*.*?\*/", "", read("wolfSSL/wolfssl/wolfcrypt/src/random.c").decode(), flags=re.S)
    for name, a in ("aptCutoffDelta", 30), ("aptAllCutoffDelta", 38):
        table = re.search(name + r"\[\d+\] ?=\s*\{(.*?)\}", text, re.S)[1]
        for W, d in enumerate(map(int, re.findall(r"\d+", table)), 1):
            yield f"APT-cutoff {W} 1 {2 ** a} 1 1 => {W // 2 + d}"

def lrng():
    values = re.findall(r"config LRNG_(...)_CUTOFF(\w*)\s+int\s+default (\d+)", read("smuellerDD/lrng/Kconfig").decode())
    for test, permanent, C in values:
        yield f"{test}-cutoff {'512 ' * (test == 'APT')}1 {2 ** (80 if permanent else 30)} 1 1 => {C}"

def ike():
    for h in 1, 256, 384, 512:
        text = re.sub(r"//.*", "", read(f"nss-dev/nss/gtests/common/testvectors/ike-sha{h}-vectors.h").decode())
        text = re.sub(r'"\s*\n\s*"(?=[0-9a-f])', "", text)
        for kind, fields in re.findall(r"\{\d+,\s*IkeTestType::(\w+),(.*?)\}", text, re.S):
            key, gxy, _, out, *_, size, _ = (f.strip().strip('"') for f in fields.split(","))
            n = 8 * int(size)
            if kind == "ikeV1AppB":
                yield f"IKEv1-key-SHA-{h} x{key} {n} => x{out}"
                if n > 4 * len(key):
                    yield f"IKEv1-Ka-SHA-{h} x{key} {n} => x{out}"
            if kind == "ikeV1AppBQuick":
                yield f"IKEv1-KEYMAT-SHA-{h} x{key} x{gxy} x00 x x x {n} => x{out}"

def accumulated(n):
    text = read("C2SP/CCTV/ML-DSA/accumulated/README.md").decode()
    for name, digest in re.findall(rf"### (\S+)[^#]*?- {n} iterations: .(\w+)", text):
        yield f"{name}.accumulated {n.replace(' ', '')} => x{digest}"

def rounding():
    *_, digest, _, values, _ = read("C2SP/CCTV/ML-DSA/accumulated/README.md").decode().split("```")
    return f"rounding 6010000 => {' '.join(values.split())}", f"rounding-all => x{digest.strip()}"

def frames(data):
    """The frames of a pcap or pcapng file with their link types, and the key log in it."""
    data = gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data
    if data[:4] != b"\n\r\r\n":
        e = "<" if data[3] == 0xa1 else ">"
        link, i, found = struct.unpack(e + "I", data[20:24])[0], 24, []
        while i < len(data):
            n = struct.unpack(e + "I", data[i + 8:i + 12])[0]
            found.append((link, data[i + 16:i + 16 + n]))
            i += 16 + n
        return found, []
    i, links, found, log = 0, [], [], []
    while i < len(data):
        t, n = struct.unpack("<II", data[i:i + 8])
        body = data[i + 8:i + n - 4]
        if t == 1:
            links.append(struct.unpack("<H", body[:2])[0])
        elif t == 6:
            interface, *_, size, _ = struct.unpack("<5I", body[:20])
            found.append((links[interface], body[20:20 + size]))
        elif t == 10 and body[:4] == b"KSLT":
            log += body[8:8 + struct.unpack("<I", body[4:8])[0]].decode().splitlines()
        i += n
    return found, log

def flows(found):
    """For each pair of ports, the protocol and what was sent: datagrams in order, or segments by sequence number."""
    table = {}
    for link, f in found:
        f = f[{0: 4, 1: 14, 9: 2, 113: 16, 276: 20}.get(link, 0):]
        if f[0] >> 4 == 4:
            protocol, a, b, s = f[9], f[12:16], f[16:20], f[(f[0] & 15) * 4:int.from_bytes(f[2:4], "big") or len(f)]
        else:
            protocol, a, b, s = f[6], f[8:24], f[24:40], f[40:40 + int.from_bytes(f[4:6], "big")]
        if protocol in (6, 17):
            a, b = a + s[:2], b + s[2:4]
            client, sent = table.setdefault((protocol, min(a, b), max(a, b)), (a, []))
            side = "client" if a == client else "server"
            sent.append((side, s[8:]) if protocol == 17 else (side, int.from_bytes(s[4:8], "big"), s[(s[12] >> 4) * 4:]))
    return [(protocol, sent) for (protocol, *_), (_, sent) in table.items()]

def records(sent):
    for side in "client", "server":
        segments = sorted({n: s for who, n, s in sent if who == side and s}.items())
        stream = b""
        for n, s in segments:
            stream += s[segments[0][0] + len(stream) - n:]
        while len(stream) >= (n := 5 + int.from_bytes(stream[3:5], "big")):
            yield side, stream[:n]
            stream = stream[n:]

def connections(path, quic):
    """The key log, and the connections in QUIC version 1 up to 20,000 bytes each, or those in TLS."""
    found, log = frames(read(path))
    kept = []
    for protocol, sent in flows(found):
        if protocol == 6 and not quic:
            kept.append([f"{side} {r.hex()}" for side, r in records(sent)])
        elif protocol == 17 and quic and sent[0][1][0] >= 0xc0 and sent[0][1][1:5] == b"\0\0\0\1":
            n = sum(sum(len(s) for _, s in sent[:i + 1]) <= 20000 for i in range(len(sent)))
            kept.append([f"{side} {s.hex()}" for side, s in sent[:n]])
    return log, kept

def captures(*files, quic=False):
    """Each file comes with its key log, a line for every connection, the connections kept and a number of lines."""
    logs, lines = [], []
    for path, keys, first, keep, most in files:
        log, kept = connections(path, quic)
        logs += (read(keys).decode().splitlines() if keys else []) + log
        for i, c in enumerate(kept, 1):
            lines += ["connection", *first, *c][:most and most + 1] * (not keep or i in keep)
    return [*dict.fromkeys(l.strip() for l in logs if re.match(r"\w*SECRET\w* \w+ \w+", l)), *lines]

def wireshark_quic():
    names = "quic_decrypt_coverage quic_pn_reorder quic-double-retry quic_0rtt_server_cid quic-with-secrets " \
            "quic_migration_zero_length_cid quic-fragmented-handshakes"
    return captures(*((f"wireshark/wireshark/test/captures/{n}.pcapng" + ".gz" * ("with" not in n), None, [],
                       (1, 2, 5, 7) * ("coverage" in n), 12 * ("with" in n) or None) for n in names.split()), quic=True)

def wolfssl():
    """The private keys stand at fixed places in their files. The bytes of that for X25519 are reversed."""
    key = lambda name: read(f"wolfSSL/wolfssl/certs/statickeys/{name}.der")
    dh, ecc, x = key("dh-ffdhe2048")[-29:], key("ecc-secp256r1")[7:39], key("x25519")[:-33:-1]
    return captures(*((f"wolfSSL/wolfssl/scripts/sniffer-tls13-{n}.pcap", None, [f"server-private {k.hex()}"], keep, None)
                      for n, k, keep in (("dh-resume", dh, (1, 2)), ("ecc-resume", ecc, (3, 4)),
                                         ("x25519-resume", x, ()), ("hrr", ecc, ()))))

scapy, test = "secdev/scapy/doc/notebooks/tls/raw_data/tls_nss_example", "wireshark/wireshark/test"
FILES = {"cutoffs": cutoffs, "lrng": lrng, "ike": ike, "wolfssl": wolfssl, "wireshark-quic": wireshark_quic,
         "100": lambda: accumulated("100"), "10000": lambda: accumulated("10 000"), "rounding": rounding,
         "wireshark": lambda: captures((f"{test}/captures/tls13-rfc8446.pcap", f"{test}/keys/tls13-rfc8446.keys", [], (), None)),
         "scapy": lambda: captures((f"{scapy}.pcap", f"{scapy}.keys.txt", [], (2,), None))}
os.makedirs(f"{root}/extracted", exist_ok=True)
for name, lines in FILES.items():
    open(f"{root}/extracted/{name}", "w").writelines(l + "\n" for l in lines())
