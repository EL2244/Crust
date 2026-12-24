#!/usr/bin/env python3
"""rfc8554-second-edges.py N > ../vectors/RfcNSecond/text.vec, for N = 8554 or 9858: the examples and tables in the
text, and the refusals that it names."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "random"))
from Rfc8554Second import *

say = lambda *a: print("second." + " ".join(map(str, a)))
new = sys.argv[1] == "9858"
for t in list(range(26)) + [2**32 - 1]:
    known = 1 <= t <= (16 if new else 4)
    H, n, w, ls, p = ots(t) if known else [None] * 5
    say("LMOTS.Params", t, "x616263 =>", *([n, w, p, ls, 4 + n * (p + 1), x(H(b"abc"))] if known else ["fail"]))
    known = 5 <= t <= (24 if new else 9)
    say("LMS.Params", t, "x616263 =>", *([*lms(t)[1:], x(lms(t)[0](b"abc"))] if known else ["fail"]))
if new:
    say("SHA-256/192 x616263 => xba7816bf8f01cfea414140de5dae2223b00361a396177a9c")
    for n, w, p, ls in (24, 1, 200, 8), (24, 2, 101, 6), (24, 4, 51, 4), (24, 8, 26, 0):
        say("B", n, w, "=>", 192 // w, p - 192 // w, ls, p)
    for heights, w, long, short in (
            ([15], 4, 2672, 1624), ([15], 8, 1616, 1024), ([20], 4, 2832, 1744), ([20], 8, 1776, 1144),
            ([15, 10], 4, 5236, 3172), ([15, 10], 8, 3124, 1972), ([15, 15], 4, 5396, 3292), ([15, 15], 8, 3284, 2092),
            ([20, 10], 4, 5396, 3292), ([20, 10], 8, 3284, 2092), ([20, 15], 4, 5556, 3412), ([20, 15], 8, 3444, 2212)):
        for family, size in enumerate((long, short, long, short)):
            say("SigSize", *(f"{5 * family + 4 + h // 5} {4 * family + 3 + w // 8}" for h in heights), "=>", size)
    # The two hash functions of a key may differ, and so may those of the levels.
    I, msg = bytes(16), b"m"
    pub = [lms_public(t, o, I, bytes(lms(t)[1])) for t, o in ((SMALL, 16), (10, 12))]
    sig = lms_sign(SMALL, 16, I, bytes(32), 0, pub[1], bytes(24)) + pub[1] + lms_sign(10, 12, I, bytes(24), 31, msg, bytes(32))
    say("verify", x(be(1, 4) + pub[1]), x(msg), x(be(0, 4) + sig[-1252:]), "=> 1")
    say("HSS.verify", x(be(2, 4) + pub[0]), x(msg), x(be(1, 4) + sig), "=> 1")
    sys.exit()

for line in """byte x02040608 0 => x02
byte x02040608 3 => x08
byte x02040608 4 => fail
bytes x02040608 1 2 => x0406
coef x1234 7 1 => 0
coef x1234 0 4 => 1
coef x1234 3 4 => 4
coef x1234 4 4 => fail
coef x1234 0 3 => fail
u8str 255 => xff
u8str 256 => fail
u16str 32896 => x8080
u16str 258 => x0102
u16str 65536 => fail
u32str 16909060 => x01020304
u32str 4294967295 => xffffffff
u32str 4294967296 => fail
strTou32 x01020304 => 16909060
strTou32 xffffffff => 4294967295
B 32 1 => 256 9 7 265
B 32 2 => 128 5 6 133
B 32 4 => 64 3 4 67
B 32 8 => 32 2 0 34
SigSize 7 4 => 1616
SigSize 8 4 => 1776
SigSize 9 4 => 1936
SigSize 7 4 6 4 => 3124
SigSize 7 4 7 4 => 3284
SigSize 8 4 6 4 => 3284
SigSize 8 4 7 4 => 3444
SigSize 9 4 6 4 => 3444
SigSize 9 4 7 4 => 3604
HSS.session 0 => fail
HSS.session 9 => fail""".splitlines():
    say(line)

I, S, C, msg = bytes(range(16)), bytes(32), bytes(32), b"m"
put = lambda s, k, v: s[:k] + be(v, 4) + s[k + 4:]
xs = leaf(4, I, S, 0)
pub, sig = be(4, 4) + I + be(0, 4) + ots_k(4, I, 0, xs), ots_sign(4, I, 0, xs, msg, C)
say("LMOTS.keys 4", x(I), 0, x(b"".join(xs)[:-1]), "=> fail")
say("LMOTS.sign 4", x(I), 0, x(b"".join(xs)), x(msg), "fail => fail")
for K, s in ((pub[:3], sig[:9]), (pub[:4], sig[:9]), (pub, sig[:3]), (pub, sig[:4]), (pub[:-1], sig), (pub + b"\0", sig), (pub, sig[:-1]),
             (pub, sig + b"\0"), (put(pub, 0, 0), put(sig, 0, 0)), (pub, put(sig, 0, 3)), (put(pub, 20, 1), sig)):
    say("LMOTS.verify", x(K), x(msg), x(s), "=> 0")
say("LMS.publicKey", SMALL, 4, "fail", x(S), "=> fail")
say("LMS.publicKey", SMALL, 4, x(I), "fail => fail")
say("LMS.sign", SMALL, 4, x(I), x(S), 0, x(msg), "fail => fail")
t = SMALL + 1
pub, sig = lms_public(t, 4, I, S), lms_sign(t, 4, I, S, 1, msg, C)
# A tree whose leaf has the number 2^h + q for q = 2^h, the first that step 2i refuses.
H, K2 = HASH[0], ots_k(4, I, 1, leaf(4, I, S, 1))
over = be(SMALL, 4) + be(4, 4) + I + H(I + be(2, 4) + b"\x82\x82" + K2)
for K, s in ((pub[:7], sig[:9]), (pub[:8], sig[:9]), (pub, sig[:7]), (pub, sig[:8]), (pub[:-1], sig), (pub + b"\0", sig), (pub, sig[:-1]),
             (pub, sig + b"\0"), (pub, sig[:1131]), (pub, sig[:1132]), (put(pub, 4, 3), sig), (put(pub, 4, 0), put(sig, 4, 0)),
             (pub, put(sig, 1128, t + 1)), (put(pub, 0, 4), put(sig, 1128, 4)), (pub, put(sig, 0, 0)), (pub, put(sig, 0, 3)),
             (over, put(sig[:-32], 1128, SMALL))):
    say("LMS.verify", x(K), x(msg), x(s), "=> 0")
for s in sig[:3], sig[:7], sig[:39], sig[:1127], sig[:1131], sig[:-1], put(sig, 4, 0), put(sig, 1128, 4):
    say("lms_signature", x(s), "=> fail")
for K in pub[:3], pub[:7], pub[:23], pub[:-1], put(pub, 0, 4):
    say("lms_public_key", x(K), "=> fail")
# Chains of L levels, with a registered parameter set.
pub = lms_public(5, 4, I, S)
link, last = lms_sign(5, 4, I, S, 0, pub, C) + pub, lms_sign(5, 4, I, S, 1, msg, C)
for L in 1, 2, 8, 9:
    say("HSS.verify", x(be(L, 4) + pub), x(msg), x(be(L - 1, 4) + link * (L - 1) + last), "=>", int(L <= 8))
two = be(1, 4) + link + last
for K, s in ((be(2, 4)[:3], two[:9]), (be(2, 4) + pub, two[:3]), (be(0, 4) + pub, be(2**32 - 1, 4) + last), (be(0, 4) + pub, be(0, 4) + last),
             (be(1, 4) + pub, two), (be(2, 4) + pub, be(0, 4) + last), (be(1, 4) + pub, be(0, 4) + last + b"\0"),
             (be(1, 4) + pub + b"\0", be(0, 4) + last), (be(2, 4) + pub, be(1, 4) + last + pub + last),
             (be(2, 4) + pub, be(1, 4) + link + link[:-56])):
    say("HSS.verify", x(K), x(msg), x(s), "=> 0")
# An exhausted key refuses to sign, and a key whose lower level alone is exhausted renews it.
keys = f"1 0 {x(I)} {x(S)} 2 0 {x(C)} 1 1 {x(I)} {x(S)} 2 1 {x(C)}"
say(f"HSS.session 1 {SMALL} 3 1 0 {x(I)} {x(S)} 2 0 {x(C)} 3 0 0 1 4 x =>", x(be(1, 4) + lms_public(SMALL, 3, I, S)), "fail")
say(f"HSS.session 2 {SMALL} 3 {SMALL} 3 {keys} 3 0 1 1 4 x =>", x(be(2, 4) + lms_public(SMALL, 3, I, S)), "fail")
