"""Tests the LMS observation against OpenJDK's stock HSS/LMS verifier. The output is kept in stock.out."""
import random, subprocess, tempfile
from ref import H, U, I, V, cut, Tree, climb
def run(id, q, i, x, a, b):
    for j in range(a, b): x = H(id, U(q), U(i, 2), U(j, 1), x)
    return x
def digits(id, q, C, m): d = H(id, U(q), b"\x81\x81", C, m); return d + U(32*255 - sum(d), 2)
class LMS:
    """SHA-256 with w = 8 bits and height 20. The first 32 leaves are real, and the other subtrees are filler."""
    def __init__(s):
        s.id, s.seed, s.filler = random.randbytes(16), random.randbytes(32), random.randbytes(15*32); f = lambda a, d: H(s.id, U(a), b"\x83\x83", d)
        s.K = [H(s.id, U(q), b"\x80\x80", s.values(q, [255]*34)) for q in range(32)]
        s.tree = Tree([H(s.id, U(2**20 + q), b"\x82\x82", K) for q, K in enumerate(s.K)], f, 2**15)
        s.pk = U(8) + U(4) + s.id + climb(s.tree.root, 2**15, s.filler, f)
    def values(s, q, d): return b"".join(run(s.id, q, i, H(s.id, U(q), U(i, 2), b"\xff", s.seed), 0, d[i]) for i in range(34))
    def sign(s, q, m):
        C = random.randbytes(32)
        return U(q) + U(4) + C + s.values(q, digits(s.id, q, C, m)) + U(8) + s.tree.path(q) + s.filler
def extract(pk, m, sig):
    """All that a VRF verifier adds to the stock one: the leaf's number and its one-time public key."""
    id, q = pk[8:24], I(sig[:4]); d = digits(id, q, sig[8:40], m)
    return q, H(id, U(q), b"\x80\x80", *(run(id, q, i, x, d[i], 255) for i, x in enumerate(cut(sig[40:1128], 32))))
def output(pk, q, K, m): return H(pk[8:24], U(q), b"\x84\x84", pk[24:], K, V(m))
JAVA = """import java.security.*; import java.security.spec.*; import java.util.*;
class V { public static void main(String[] a) throws Exception { var in = new Scanner(System.in); var h = HexFormat.of();
  while (in.hasNext()) { var v = Signature.getInstance("HSS/LMS");
    v.initVerify(KeyFactory.getInstance("HSS/LMS").generatePublic(new X509EncodedKeySpec(h.parseHex(in.next()))));
    v.update(h.parseHex(in.next())); System.out.println(v.verify(h.parseHex(in.next()))); } } }"""
def accepted(cases):
    der = lambda tag, b: bytes([tag, len(b)]) + b
    spki = lambda pk: der(48, der(48, der(6, bytes.fromhex("2a864886f70d0109100311"))) + der(3, b"\0" + der(4, pk)))
    with tempfile.TemporaryDirectory() as d:
        open(d + "/V.java", "w").write(JAVA)
        r = subprocess.run(["java", "-Xmx200m", "-XX:+UseSerialGC", d + "/V.java"], capture_output=True, text=True,
                           input="\n".join(f"{spki(pk).hex()} {m.hex()} {sig.hex()}" for pk, m, sig in cases))
    assert r.returncode == 0, r.stderr
    return r.stdout.count("true")
random.seed(1); k = LMS(); sigs = [(U(i), k.sign(3, U(i))) for i in range(50)]
good, bad = accepted((U(1) + k.pk, m, U(0) + s) for m, s in sigs), accepted((U(1) + k.pk, m + b'!', U(0) + s) for m, s in sigs)
values, shown = len({extract(k.pk, m, s) for m, s in sigs}), any(k.K[3] in k.sign(q, b'm') for q in range(32) if q != 3)
one = len({output(k.pk, *extract(k.pk, m, s), b"input") for m, s in sigs})
print(f"LMS, {len(sigs[0][1])} B: {good} of 50 signatures by one leaf accepted, {bad} on a wrong message; {values} value of K and {one} output on one input; K appears in another leaf's signature: {shown}")
lows = [(low.pk, low.sign(3, b"m")) for low in (LMS() for _ in range(10))]
two, many = accepted((U(2) + k.pk, b'm', U(1) + k.sign(0, pk) + pk + s) for pk, s in lows), len({extract(pk, b'm', s) for pk, s in lows})
ten = len({output(k.pk, *extract(pk, b'm', s), b"input") for pk, s in lows})
print(f"HSS, two levels: {two} of 10 accepted for one key, index and message; {many} values of K and {ten} outputs on one input")
assert (good, bad, values, one, shown, two, many, ten) == (50, 0, 1, 1, False, 10, 10, 10)
