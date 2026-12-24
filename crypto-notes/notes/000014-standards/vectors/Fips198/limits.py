#!/usr/bin/env python3
"""Usage: ./limits.py > limits.vec (Perl's Digest::SHA 6.04)
HMAC on strings of bits by the steps of Table 1, over the small function of the runner and over SHA-1 and SHA-2."""
import subprocess
bits = lambda s: "".join(f"{c:08b}" for c in s)
x = lambda t: "x" + int("0" + t + "0" * (-len(t) % 8), 2).to_bytes(-(-len(t) // 8)).hex()
small = lambda L: lambda m: format(int("1" + m, 2) % (2 ** (8 * L) - 5), f"0{8 * L}b")
sha = lambda n: lambda m: bits(subprocess.check_output(
    ["perl", "-MDigest::SHA", "-e", "print Digest::SHA->new(shift)->add_bits(shift)->digest", str(n), m]))
K0 = lambda H, B, K: (H(K) if len(K) > 8 * B else K).ljust(8 * B, "0")
def MAC(H, B, K, text):
    pad = lambda c: "".join("01"[u != v] for u, v in zip(K0(H, B, K), bits([c] * B)))
    return H(pad(0x5c) + H(pad(0x36) + text))
S = bits(range(7, 47))

print("# The limits on lengths in 2.3, on a small function, and keys and texts that end within a byte.")
for B, L in (8, 3), (8, 8), (8, 9), (6, 1), (6, 2):
    top = 2 ** B
    for k, t in (0, 0), (8 * B - 1, 5), (8 * B, top - 8 * B - 1), (8 * B + 1, top - 8 * B), (top - 1, 1), (top, 1):
        valid = L <= B and k < top and 8 * B + max(t, 8 * L) < top
        print(f"MAC-small-{B}-{L} {x(S)} {k} {x(S)} {t} {8 * L} =>", x(MAC(small(L), B, S[:k], S[:t])) if valid else "fail")
    print(f"K0-small-{B}-{L} x 0 =>", x("0" * 8 * B) if L <= B else "fail")
print("# The example in step 3 of Table 1.")
print(f"K0-SHA-256 {x(S[:160])} 160 => {x(S[:160] + '0' * 352)}")
print("# Texts that end within a byte, with each hash computed by Perl's Digest::SHA.")
for n, B in (1, 64), (256, 64), (512, 128):
    for t, cut in (1, 1), (13, 13), (319, 28):
        mac = MAC(sha(n), B, S[:160], S[:t])
        for m in len(mac), cut:
            print(f"MAC-SHA-{n} {x(S[:160])} 160 {x(S)} {t} {m} => {x(mac[:m])}")
print("# A key of 9B bits.")
K = bits(range(72))
print(f"K0-SHA-256 {x(K)} {len(K)} => {x(K0(sha(256), 64, K))}")
