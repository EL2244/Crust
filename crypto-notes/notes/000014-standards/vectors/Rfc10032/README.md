# Vectors for RFC 10032

| Files | Origin |
|---|---|
| `appendixA.txt` | Appendix A of the RFC |
| `wycheproof/` | Wycheproof's vectors for AEGIS-128L and AEGIS-256, at commit 3fa63dd0344a |
| `text.vec` | The constants, parameters, tables and limits in the text |
| `libaegis.vec` | All six algorithms with both tags, their streams and MACs, computed by `outside/aegis.rs` with the Rust crate aegis 0.9.20 |
| `zig.vec` | The same but for the streams, computed by `outside/aegis.zig` with Zig 0.17.1 |
| `libsodium/` | The values in `test/default/aead_aegis128l.c` and `aead_aegis256.c` of libsodium at commit 640f9c142f6f |

No outside source here has strings that are not whole bytes, degrees other than 1, 2 and 4, or the constructions of 9.1.2. For these there is only `tools/random/Rfc10032.py`, which follows the same text.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); libsodium (ISC).
