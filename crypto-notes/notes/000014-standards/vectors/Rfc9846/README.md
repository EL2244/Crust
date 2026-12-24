# Vectors for RFC 9846

| Files | Origin |
|---|---|
| `text.vec` | The examples, constants and tables of the text, and lines on both sides of its requirements |
| `hello.vec` | Lines on both sides of further requirements in 2 to 4.3, written from the text, and one exchange with the keys of RFC 7748 |
| `rfc8448.vec` | The five traces of RFC 8448. The salts of its RSA signatures are recovered with the public key |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c: the key schedule |
| `openssl.vec` | Lines of `tools/random/Rfc9846.py 9846 110`: handshakes with OpenSSL 3.5.9, and signatures from the Python package cryptography 50.0.2. The server's secrets are new in each run, so a rerun gives other lines |
| `pyopenssl.vec` | Exporters, computed by `pyopenssl/` with pyOpenSSL 26.4.0 (OpenSSL 4.0.3) |
| `captures/illustrated*.txt` | The records, the key log and the client's key of both editions of *The Illustrated TLS 1.3 Connection*, from syncsynchalt/illustrated-tls13 at commit 67adca03a49e |
| `captures/wolfssl.txt` | Eleven connections of wolfSSL's `scripts/sniffer-tls13-{dh-resume,ecc-resume,x25519-resume,hrr}.pcap` with the server's keys from `certs/statickeys`, at commit 72c249542e39, not sampled here: three groups and three suites, client certificates, resumption and a HelloRetryRequest. The X25519 key is given with its bytes reversed |
| `captures/wireshark.txt`, `scapy.txt` | `tls13-rfc8446.pcap` from Wireshark at commit 81a166b3fcbf, with early data, and `tls_nss_example.pcap` from Scapy at commit 996b3d6e5629, with their key logs, not sampled here |
| `../Rfc9001/captures/` | The handshakes in QUIC connections |
| `botan/` | Botan's `src/tests/data` at commit a473354ff73b: the record layer, Hello messages and extensions. Cases that turn on the state of a connection or on earlier versions are left out |
| `openssl/` | OpenSSL's `evpkdf_tls13_kdf.txt` at commit 170c90a99158: ACVP's key schedules with intermediate values |
| `mbedtls/` | Exporters from Mbed TLS's `test_suite_ssl.data` at commit 597f3930559b. The one with an empty label is left out |
| `tls-attacker.vec` | The records under CCM and CCM_8 in TLS-Attacker's `RecordAEADCipherTest` at commit 5ab7d3d6a0a8, with its IV of 4 bytes filled with zeros |
| `limits.vec` | The limits on lengths and the refusals, written from the text |

Wycheproof's vectors for ECDH, X25519, X448, ECDSA, EdDSA, RSA signatures and CCM are read from the folders of other documents.

The files in `captures/` give the records in hexadecimal. The converter recovers secrets that no key log gives, keys and plaintexts, and the captured records, Finished messages, signatures and binders are the expected results.

No outside source here has a binder whose PSK and cipher suite differ in the hash function.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); Botan (BSD-2-Clause); OpenSSL (Apache-2.0); illustrated-tls13 (MIT); Mbed TLS (Apache-2.0 OR GPL-2.0-or-later); TLS-Attacker (Apache-2.0).
