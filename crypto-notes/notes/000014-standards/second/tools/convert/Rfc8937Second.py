import hashlib
from Fips180 import FORMATS as HKDF

def wrapper(lines):
    """A vector for HKDF whose IKM is as long as a digest is one for the wrapper, which refuses if L < n - L'."""
    for line in lines:
        op, salt, ikm, info, n, *rest = line.split()
        L = hashlib.new(op[5:].replace("SHA-", "sha").replace("SHA3-", "sha3_").replace("/", "_")).digest_size
        if n.isdigit() and len(ikm) == 2 * L + 1:
            yield f"concatenated{op[4:]} {salt} {info} {n} {ikm} => {rest[-1] if L >= int(n) - len(info) // 2 else 'fail'}"

FORMATS = {f"second-wrapper-{name}": lambda path, read=read: wrapper(read(path)) for name, read in
           {"lines": lambda path: open(path).read().splitlines(), "wycheproof": HKDF["wycheproof-hkdf"]}.items()}
