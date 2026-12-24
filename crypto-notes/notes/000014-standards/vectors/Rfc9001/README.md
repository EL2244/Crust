# Vectors for RFC 9001

| Files | Origin |
|---|---|
| `text.vec` | Appendix A, the example in 5.4.2, the constants in 5.8, the example in A.3 of RFC 9000, and lines on both sides of the requirements |
| `aioquic.vec` | `tools/random/Rfc9001.py 9001 24` with the Python package aioquic 1.7.2 |
| `captures/illustrated.txt` | The datagrams, the key log and the client's key of *The Illustrated QUIC Connection*, from syncsynchalt/illustrated-quic at commit 31dcbbed01c7 |
| `captures/openssl.txt` | The packets of real connections and their secrets in OpenSSL's `test/quic_record_test.c` at commit 170c90a99158: three suites, and key updates |
| `captures/wireshark.txt` | Connections with key logs from Wireshark's `test/captures` at commit 81a166b3fcbf, not sampled here: `quic_decrypt_coverage` (four of thirteen), `quic_pn_reorder`, `quic-double-retry`, `quic_0rtt_server_cid`, `quic-with-secrets` (twelve datagrams), `quic_migration_zero_length_cid`, `quic-fragmented-handshakes` |
| `captures/zeek.txt` | The first datagrams of connections from Zeek's `testing/btest/Traces/quic` at commit cb5b30b4b73c: quic-go with Retry and with 0-RTT, Chromium, curl and Firefox. They have no key log, so Initial and Retry packets are read |
| `limits.vec` | The limits on lengths and on usage, written from the text |

The files in `captures/` give the UDP payloads in hexadecimal. The converter recovers keys, headers and payloads, and the captured packets are the expected results.

No outside source here has a packet protected with AEAD_AES_128_CCM. Those lines are computed from the text.

Terms of the sources: the documents cited (their own terms); OpenSSL (Apache-2.0); Zeek (BSD-3-Clause, two captures by the permission in its attribution.txt); illustrated-quic (MIT).
