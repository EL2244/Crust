#!/usr/bin/env python3
"""Fips180.py SEED COUNT: vectors on random inputs from hashlib, from Python's integers and, if it is installed,
from Perl's Digest::SHA, which takes any number of bits and starts from any hash value."""
import hashlib, math, random, subprocess, sys
rng = random.Random(int(sys.argv[1]))
NAMES = {"1": "1", "224": "224", "256": "256", "384": "384", "512": "512", "512/224": "512_224", "512/256": "512_256"}
PERL = r"""use Digest::SHA; $| = 1;
while (<STDIN>) { ($alg, $m, $n, $H) = split; $s = Digest::SHA->new($alg);
  if ($H) { ($t = $s->getstate) =~ s/^H:.*$/H:$H/m; $s->putstate($t) or die }
  $s->add_bits(pack("H*", substr($m, 1)), $n); ($t) = $s->getstate =~ /^H:(.*)$/m; $t =~ s/://g;
  print $t, " ", $s->hexdigest, "\n" }"""
try:
    subprocess.run(["perl", "-MDigest::SHA", "-e1"], check=True, capture_output=True)
    perl = subprocess.Popen(["perl", "-e", PERL], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
except (OSError, subprocess.CalledProcessError):
    perl = None

def sha(alg, m, n, H=""):
    """The hash value after the whole blocks of the first n bits of m, and the digest, starting from H."""
    w = 16 if int(alg) > 256 else 8
    print(alg, "x" + m.hex(), n, ":".join(H.ljust(8 * w, "0")[w * i:w * i + w] for i in range(8)) if H else "",
          file=perl.stdin, flush=True)
    return perl.stdout.readline().split()

def left(t, digest):
    return format(int(digest, 16) >> 4 * len(digest) - t << -t % 8, f"0{(t + 7) // 8 * 2}x")

bits = lambda v, n: format(v, f"0{n}b") if n else ""
for _ in range(int(sys.argv[2])):
    size = rng.choice([rng.randrange(400), rng.choice([56, 64, 112, 128]) + 64 * rng.randrange(3) + rng.randrange(-2, 2)])
    m = rng.randbytes(size + 1)
    for op, name in NAMES.items():
        print(f"SHA-{op} x{m.hex()} {8 * size} => x{hashlib.new('sha' + name, m[:size]).hexdigest()}")
        if perl:
            n = rng.choice([8 * size + rng.randrange(8), rng.choice([447, 448, 449, 511, 895, 896, 897, 1023])])
            long = rng.randbytes(n // 8 + 1)
            print(f"SHA-{op} x{long.hex()} {n} => x{sha(op.replace('/', ''), long, n)[1]}")
    if perl:
        for op, k, B in (("1", 20, 64), ("1-alternate", 20, 64), ("256", 32, 64), ("512", 64, 128)):
            H, M = rng.randbytes(k).hex(), rng.randbytes(B)
            print(f"SHA-{op}-block x{H} x{M.hex()} => x{sha(op.split('-')[0], M, 8 * B, H)[0][:2 * k]}")
        t = rng.choice([rng.randrange(1, 384), rng.randrange(385, 512), 1, 9, 10, 99, 100, 383, 385, 511])
        start = sha("512", b"", 0)[0]
        iv = sha("512", b"SHA-512/%d" % t, 8 * len(f"SHA-512/{t}"), f"{int(start, 16) ^ int('a5' * 64, 16):0128x}")[1]
        print(f"SHA-512/t-IV {t} => x{iv}")
        print(f"SHA-512/t {t} x{m.hex()} {8 * size + 3} => x{left(t, sha('512', m, 8 * size + 3, iv)[1])}")
    w = rng.choice([32, 64, rng.randrange(1, 70)])
    x, y, z, n = *(rng.getrandbits(w) for _ in "xyz"), rng.choice([0, w - 1, rng.randrange(w)])
    s = bits(x, w)
    print(f"word b{s} => {x}\nSHR {w} {n} {x} => {int('0' * n + s[:w - n], 2)}")
    print(f"ROTR {w} {n} {x} => {int(s[w - n:] + s[:w - n], 2)}\nROTL {w} {n} {x} => {int(s[n:] + s[:n], 2)}")
    print(*(f"{op} {w} {w} {x} => fail" for op in ("SHR", "ROTR", "ROTL")), sep="\n")
    each = lambda f: int("".join(str(f(*map(int, c))) for c in zip(bits(x, w), bits(y, w), bits(z, w))), 2)
    print(f"Ch {w} {x} {y} {z} => {each(lambda a, b, c: b if a else c)}")
    print(f"Parity {w} {x} {y} {z} => {each(lambda a, b, c: (a + b + c) % 2)}")
    print(f"Maj {w} {x} {y} {z} => {each(lambda a, b, c: (a + b + c) // 2)}")
    R = lambda w, x, n: (x >> n | x << w - n) % 2 ** w
    sigma = {32: lambda x: (R(32, x, 2) ^ R(32, x, 13) ^ R(32, x, 22), R(32, x, 6) ^ R(32, x, 11) ^ R(32, x, 25),
                            R(32, x, 7) ^ R(32, x, 18) ^ x >> 3, R(32, x, 17) ^ R(32, x, 19) ^ x >> 10),
             64: lambda x: (R(64, x, 28) ^ R(64, x, 34) ^ R(64, x, 39), R(64, x, 14) ^ R(64, x, 18) ^ R(64, x, 41),
                            R(64, x, 1) ^ R(64, x, 8) ^ x >> 7, R(64, x, 19) ^ R(64, x, 61) ^ x >> 6)}
    for op, w, T in (("1", 32, 80), ("256", 32, 64), ("512", 64, 80)):
        W = [rng.getrandbits(w) for _ in range(16)]
        for t in range(16, T):
            W.append(R(32, W[t - 3] ^ W[t - 8] ^ W[t - 14] ^ W[t - 16], 31) if op == "1" else
                     (sigma[w](W[t - 2])[3] + W[t - 7] + sigma[w](W[t - 15])[2] + W[t - 16]) % 2 ** w)
        words = lambda n: "x" + "".join(f"{v:0{w // 4}x}" for v in W[:n])
        print(f"SHA-{op}-schedule {words(16)} {T} => {words(T)}")
        if op != "1":
            print(f"sigma-{op} {W[0]} =>", *sigma[w](W[0]))
    t, (x, y, z) = rng.randrange(80), (rng.getrandbits(32) for _ in "xyz")
    f = (x & y | ~x & z, x ^ y ^ z, x & y | x & z | y & z, x ^ y ^ z)[t // 20]
    print(f"SHA-1-f-K {t} {x} {y} {z} => {f} {math.isqrt((2, 3, 5, 10)[t // 20] << 60)}")
    for B in (512, 1024):
        n = rng.choice([rng.randrange(2 * B), B - B // 8 + rng.randrange(-2, 2), B + rng.randrange(-2, 2)])
        M = bits(rng.getrandbits(n), n)
        k = next(k for k in range(B) if (n + 1 + k + B // 8) % B == 0)
        print(f"pad{B} b{M} => b{M}1{'0' * k}{bits(n, B // 8)}")
        print(f"parse{B} b{M} =>", *(f"x{int(M[B * i:B * i + B], 2):0{B // 4}x}" for i in range(n // B)))
