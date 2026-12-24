#!/usr/bin/env python3
"""Usage: pip install pyOpenSSL==26.4.0 && ./vectors.py a.pem > ../pyopenssl.vec (the secrets are new in each run)
a.pem has a key and its certificate: openssl req -x509 -newkey ed25519 -noenc -subj /CN=a -keyout a.pem -out a.pem
Exporters of pyOpenSSL, with the secret that it logs."""
import os, sys
from OpenSSL import SSL

for suite, name in (b"TLS_AES_128_GCM_SHA256", "SHA-256"), (b"TLS_AES_256_GCM_SHA384", "SHA-384"):
    log, contexts = {}, [SSL.Context(SSL.TLS_METHOD) for _ in "cs"]
    contexts[0].set_tls13_ciphersuites(suite)
    contexts[0].set_keylog_callback(lambda _, line: log.update([line.split()[::2]]))
    contexts[1].use_certificate_file(sys.argv[1])
    contexts[1].use_privatekey_file(sys.argv[1])
    c, s = (SSL.Connection(x, None) for x in contexts)
    c.set_connect_state()
    s.set_accept_state()
    for a, b in (c, s), (s, c), (c, s):
        try:
            a.do_handshake()
        except SSL.WantReadError:
            pass
        b.bio_write(a.bio_read(9999))
    for label, context, n in (b"EXPORTER-a", None, 32), (b"EXPORTER-a", b"", 32), (b"E", os.urandom(1), 1), \
            (b"EXPORTER-Channel-Binding", os.urandom(300), 100), (b"E" * 249, os.urandom(32), 64):
        print(f"TLS-Exporter-{name} x{log[b'EXPORTER_SECRET'].decode()} x{label.hex()}",
              "fail" if context is None else "x" + context.hex(), n, "=> x" + c.export_keying_material(label, n, context).hex())
