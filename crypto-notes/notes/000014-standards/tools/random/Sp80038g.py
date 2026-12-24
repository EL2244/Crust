#!/usr/bin/env python3
"""Sp80038g.py SEED COUNT: vectors on random inputs, drawn by Python's Mersenne Twister. The component functions are compared with Python's integers
and with CBC in the package cryptography. If BCPROV is the path of Bouncy Castle's bcprov jar, FF1 and FF3 are
compared with it. Its engine for FF3 takes a tweak of 56 bits, which it expands, so tweaks of 64 bits go to an
internal function, which is given the reversed key."""
import os, random, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "convert"))
from Sp80038g import both
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
rng = random.Random(int(sys.argv[1]))
show = lambda s: " ".join(map(str, s))
JAVA = """
package org.bouncycastle.crypto.fpe;
import java.util.*; import org.bouncycastle.crypto.*; import org.bouncycastle.crypto.engines.AESEngine;
import org.bouncycastle.crypto.params.*; import org.bouncycastle.crypto.util.RadixConverter;
import org.bouncycastle.util.encoders.Hex;
public class Run { public static void main(String[] a) { Scanner in = new Scanner(System.in); while (in.hasNext()) {
  String mode = in.next(); byte[] key = Hex.decode(in.next()), tweak = Hex.decode(in.next().substring(1));
  int radix = in.nextInt(), n = in.nextInt(), w = radix > 256 ? 2 : 1;
  short[] x = new short[n], y = new short[n]; byte[] p = new byte[w * n], c = new byte[w * n];
  for (int i = 0; i < n; i++) { x[i] = (short) in.nextInt(); p[w * i] = (byte) (x[i] >> 8); p[w * i + w - 1] = (byte) x[i]; }
  if (mode.equals("FF3") && tweak.length == 8) {
    BlockCipher aes = AESEngine.newInstance(); aes.init(true, new KeyParameter(org.bouncycastle.util.Arrays.reverse(key)));
    y = SP80038G.encryptFF3w(aes, new RadixConverter(radix, n), tweak, x, 0, n);
  } else {
    FPEEngine e = mode.equals("FF1") ? new FPEFF1Engine() : new FPEFF3_1Engine();
    e.init(true, new FPEParameters(new KeyParameter(key), radix, tweak)); e.processBlock(p, 0, w * n, c, 0);
    for (int i = 0; i < n; i++) y[i] = (short) ((w - 1) * (c[w * i] << 8) | c[w * i + w - 1] & 255);
    if (mode.equals("FF3")) tweak = SP80038G.calculateTweak64_FF3_1(tweak);
  }
  System.out.print("x" + Hex.toHexString(tweak)); for (short s : y) System.out.print(" " + (s & 65535)); System.out.println();
} } }
"""

def floor_log(radix, x):
    return next(k for k in range(x.bit_length() + 1) if radix**(k + 1) > x)

cases = []
for _ in range(int(sys.argv[2])):
    radix = rng.choice([2, 3, 10, 255, 256, 257, 2**16 - 1, 2**16, rng.randrange(2, 100), rng.randrange(2, 2**16)])
    X = [rng.randrange(radix) for _ in range(rng.randrange(12))]
    x = sum(d * radix**i for i, d in enumerate(reversed(X)))
    print(f"NUM_radix {radix} {show(X)} => {x}\nSTR {radix} {len(X)} {x} => {show(X)}")
    print(f"STR {radix} {len(X)} {radix**len(X)} => fail\nREV {radix} {show(X)} => {show(X[::-1])}")
    i, j = sorted(rng.randrange(len(X) + 2) for _ in "ij")
    print(f"substring {i} {j} {show(X)} => {show(X[i - 1:j]) if 1 <= i and j <= len(X) else 'fail'}")
    for v in x, 2**len(X) - 1, 2**len(X), 2**len(X) + 1, radix**len(X) - 1, radix**len(X):
        print(f"ceilLOG {v} => {next(k for k in range(200) if 2**k >= v) if v else 'fail'}")
        print(f"floorLog {radix} {v} => {floor_log(radix, v) if v else 'fail'}")
    s = rng.randbytes(rng.randrange(40))
    print(f"NUM x{s.hex()} => {int.from_bytes(s)}\nREVB x{s.hex()} => x{s[::-1].hex()}\nBYTELEN x{s.hex()} => {len(s)}")
    print(f"bytes {int.from_bytes(s)} {len(s)} => b{''.join(format(b, '08b') for b in s)}\nbytes {256**len(s)} {len(s)} => fail")
    key, s = rng.randbytes(rng.choice([16, 24, 32])), rng.randbytes(16 * rng.randrange(1, 5))
    print(f"PRF x{key.hex()} x{s.hex()} => x{Cipher(algorithms.AES(key), modes.CBC(bytes(16))).encryptor().update(s)[-16:].hex()}")
    least, most = max(2, floor_log(radix, 10**6 - 1) + 1), 2 * floor_log(radix, 2**96)
    # Wycheproof has the cases of FF1 with radix 2^16.
    for mode, n, t in [("FF1", rng.randrange(least, 80), rng.randrange(40))] * (radix < 2**16) + \
                      [("FF3", rng.choice([least, most - 1, most, rng.randint(least, most)]), t) for t in (7, 8)]:
        cases.append((mode, key.hex(), rng.randbytes(t).hex(), radix, [rng.randrange(radix) for _ in range(n)]))

def feistel(radix, r, u, v, X):
    """Figure 1 on the numbers that the parts represent, with the round function of Run/Sp80038g.lean."""
    number = lambda X: sum(d * radix**i for i, d in enumerate(reversed(X)))
    string = lambda x, m: [x // radix**i % radix for i in reversed(range(m))]
    a, b = number(X[:u]), number(X[u:])
    for i in range(r):
        a, b = b, (a + (b + 1) * (i + 7)) % radix**(u, v)[i % 2]
    return string(a, (u, v)[r % 2]) + string(b, (v, u)[r % 2])

for _ in range(int(sys.argv[2])):
    radix, r, u, v = rng.randrange(2, 300), rng.randrange(11), rng.randrange(1, 6), rng.randrange(1, 6)
    X = [rng.randrange(radix) for _ in range(u + v)]
    Y = feistel(radix, r, u, v, X)
    print(f"Feistel.Encryption {radix} {r} {u} {v} {show(X)} => {show(Y)}")
    print(f"Feistel.Decryption {radix} {r} {u} {v} {show(Y)} => {show(X)}")

# A tweak and a message whose lengths need a second byte in P.
for radix, n, t in (10, 20, 300), (2, 600, 0):
    cases.append(("FF1", rng.randbytes(16).hex(), rng.randbytes(t).hex(), radix, [rng.randrange(radix) for _ in range(n)]))

if jar := os.environ.get("BCPROV"):
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(["unzip", "-q", jar, "org/*", "-d", d], check=True)
        open(f"{d}/Run.java", "w").write(JAVA)
        subprocess.run(["javac", "-cp", d, "-d", d, f"{d}/Run.java"], check=True, capture_output=True)
        out = subprocess.run(["java", "-cp", d, "org.bouncycastle.crypto.fpe.Run"], check=True, capture_output=True, text=True,
                             input="".join(f"{m} {k} x{t} {r} {len(X)} {show(X)}\n" for m, k, t, r, X in cases)).stdout
    for (mode, key, tweak, radix, X), line in zip(cases, out.splitlines(), strict=True):
        tweak, *Y = line.split()
        print(*both(mode, key, tweak[1:], [radix, len(X), len(X)] + [len(tweak) // 2] * (mode == "FF1"), X, Y), sep="\n")
