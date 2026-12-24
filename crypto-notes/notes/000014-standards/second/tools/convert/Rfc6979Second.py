"""Formats for the second text of RFC 6979."""
import re

P256 = (2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1, 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 4,
        0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
        0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
        0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)

def cctv(path):
    text = open(path).read()
    values = lambda *names: " ".join(str(int(re.search(rf"^{n} = (\w+)$", text, re.M)[1], 16)) for n in names)
    m = re.search(r'message = "(.*)"', text)[1].encode().hex()
    yield f"prime-SHA-256 {' '.join(map(str, P256))} {values('q', 'x')} x{m} => {values('Ux', 'Uy', 'k', 'r', 's')}"

FORMATS = {"second-cctv-rfc6979": cctv}
