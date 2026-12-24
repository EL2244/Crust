# Vectors for RFC 7664

| Files | Origin |
|---|---|
| `text.vec` | Sections 3.2, 3.3, 3.4 and 4 |
| `rfc8492.vec` | The commits and the premaster secret in Appendix A of RFC 8492, which runs this exchange in TLS on brainpoolP256r1 |
| `erratum5727.vec` | The same from erratum 5727 of RFC 8492 (reported), with the seed and the value that is reduced to it |
| `hostap.json` | Values from the tests of SAE and EAP-pwd, the forms of this exchange in IEEE 802.11 and RFC 5931, in [hostap](https://github.com/zephyrproject-rtos/hostap) at commit 84a4c843792f: an exchange on P-256, and commits of full length that are accepted or refused, on P-256 and in two groups modulo a prime. The converter finds the password element as below, and checks the secret against the keys in the file. The loop of Figure 1 gives the same element with the functions of SAE, whose seed is not reduced. |

The value that RFC 8492 prints as PE.x is not the x-coordinate of a point on the curve, which is what the erratum reports. In the two files from RFC 8492 the password element is computed from the server's mask and element. The client's element and the secret agree with it, and so does the PE.x of the erratum.

RFC 7664 has no vectors and fixes no hash function, KDF or encoding. The random vectors come from a second rendering of the text, in Python.

Terms of the sources: the documents cited (their own terms); hostap (BSD-3-Clause).
