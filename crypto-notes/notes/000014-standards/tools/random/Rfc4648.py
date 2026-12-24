#!/usr/bin/env python3
"""Rfc4648.py SEED COUNT: the five encodings on random inputs, against Python's base64, which ignores pad bits."""
import base64, binascii, random, sys
rng = random.Random(int(sys.argv[1]))
x = lambda s: "fail" if s is None else "x" + s.hex()
swap = bytes.maketrans(b"-_+/", b"+/-_")
CODES = {"BASE64": (base64.b64encode, lambda s: binascii.a2b_base64(s, strict_mode=True)),
         "BASE64URL-PADDED": (base64.urlsafe_b64encode, lambda s: binascii.a2b_base64(s.translate(swap), strict_mode=True)),
         "BASE32": (base64.b32encode, base64.b32decode), "BASE32-HEX": (base64.b32hexencode, base64.b32hexdecode),
         "BASE16": (base64.b16encode, base64.b16decode)}
PRINTABLE = bytes(range(32, 127))

for name, (encode, decode) in CODES.items():
    def both(s):
        try:
            X = decode(s)
        except binascii.Error:
            X = None
        if X is not None and len(encode(X)) != len(s):  # Python admits a whole quantum of pad characters
            X = None
        print(f"{name}.decode 0 {x(s)} => {x(X)}\n{name}.decode 1 {x(s)} => {x(X if X is not None and encode(X) == s else None)}")
    print(f"{name} {x(bytes(range(256)))} => {x(encode(bytes(range(256))))}")
    both(encode(bytes(range(256))))
    for c in PRINTABLE:
        both(bytes([c]) * 8)
    for n in range(int(sys.argv[2])):
        s = encode(X := rng.randbytes(n))
        print(f"{name} {x(X)} => {x(s)}")
        data, i = s.rstrip(b"="), rng.randrange(len(s) + 1)
        for t in s, data, s + b"=", s[:-1], s + s, s + b"=" * 8, s[:i] + b"=" + s[i:], s[:i] + b"\n" + s[i:], data[:-1] + s[len(data):], \
                data[:-1] + b"=" + s[len(data):], *(data[:-1] + bytes([c]) + s[len(data):] for c in b"BC9"):
            both(t)
