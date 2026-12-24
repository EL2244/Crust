from Fips180 import FORMATS as HMAC

def bits(x, op):
    """Bytes as bits, in the order of the hash function."""
    return "b" + "".join(f"{b:08b}"[::-1 if "SHA3" in op else 1] for b in bytes.fromhex(x))

def extraction(lines):
    """A vector for HMAC is one for method 3 of 6.3: the key is the salt, and the text is cut into K1, K2 and D1."""
    for line in lines:
        op, key, text, *rest = line.split()
        tag = rest[1] if rest[-1] == "1" else rest[-1]
        if op.startswith("HMAC-SHA") and tag != "fail":
            s, k = bits(text[1:], op)[1:], bits(tag[1:], op)
            a, b = len(s) // 3, 2 * len(s) // 3
            yield f"extract{op[4:]} {len(k) - 1} {key} 2 1 b{s[:a]} b{s[a:b]} b{s[b:]} => {k}"

FORMATS = {f"second-extraction-{name}": lambda path, read=read: extraction(read(path)) for name, read in
           {"lines": lambda path: open(path).read().splitlines(), "rfc": HMAC["rfc-hmac"],
            "wycheproof": HMAC["wycheproof-hmac"], "acvp": HMAC["acvp-hmac"]}.items()}
