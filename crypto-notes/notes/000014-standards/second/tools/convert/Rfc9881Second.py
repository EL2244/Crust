import hashlib
import Pkix

def second(lines, family):
    """The lines of the first texts of RFC 8410, 9881, 9909 and 9935 that the second texts have operations for."""
    def out(path):
        for op, *a in map(str.split, lines(path)):
            x = bytes.fromhex(a[0][1:]) if op != "usage" and a[0][0] == "x" else None
            if op == "verify":
                yield " ".join(["issuedBy", *a])
            elif op in ("public", "private") and a[-1] == "fail":
                yield f"{op}? {a[0]} => fail"
            elif op == "key-pair" and family in ("mldsa", "mlkem"):
                algorithm, key = Pkix.parts(bytes.fromhex(a[-1][1:]))
                level = Pkix.FAMILIES[family].index(algorithm[4:].hex())
                digest = hashlib.shake_256(Pkix.contents(key)[1:]).hexdigest(32)
                yield f"accept 1 {a[0]}{' x' + '00' * 32 if family == 'mlkem' else ''} => {level} x{digest}"
            elif op == "elements" and len(Pkix.parts(x)) == 3:
                yield f"private? {a[0]} => {Pkix.parts(x)[1][-1]} {' '.join(a[2:])} fail"
            elif op == "shared":
                yield " ".join(["agree", *a])
    return out

FORMATS = {"second-" + name: second(lines, name.split("-")[1]) for name, lines in Pkix.FORMATS.items()}
