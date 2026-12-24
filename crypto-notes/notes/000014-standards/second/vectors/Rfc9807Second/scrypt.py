#!/usr/bin/env python3
"""Usage: ./scrypt.py > scrypt.vec (Python 3.13)
The KSF of the third configuration in section 7, from hashlib."""
import hashlib
msg = bytes(range(32))
out = hashlib.scrypt(msg, salt=bytes(16), n=32768, r=8, p=1, dklen=32, maxmem=2 ** 26)
print(f"recommended-Stretch 2 x{msg.hex()} => x{out.hex()}")
