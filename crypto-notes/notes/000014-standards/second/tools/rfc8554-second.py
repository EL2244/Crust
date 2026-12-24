#!/usr/bin/env python3
"""rfc8554-second.py rfcN.txt short|long > ../vectors/RfcNSecond/rfc-short|long.vec: the test cases of RFC 8554
(Appendix F) or RFC 9858 (Appendix A). Each signature is verified. Where the private key is given, the one-time
signature is made again, and in the set long so are the public key and the whole signature, for heights up to 10."""
import re, sys

text, part = open(sys.argv[1]).read(), sys.argv[2]
text = text[text.rindex("Test Cases"):]
cases, fields = [], []
for line in text.splitlines():
    if m := re.fullmatch(r"\s+(?:([A-Za-z][\w\-\[\] ]*?)\s+)?([0-9a-f]{2,})\s*(?:[#|].*)?", line):
        if m[1] in ("SEED", "levels") and (not cases or any(k == "Nspk" for k, _ in fields)):
            cases.append(fields := [])
        if m[1]:
            fields.append([m[1], m[2]])
        else:
            fields[-1][1] += m[2]
HEIGHT = lambda t: 5 * ((t - 5) % 5 + 1)
for fields in cases:
    at = lambda name: [i for i, (k, _) in enumerate(fields) if k == name]
    join = lambda a, b: "x" + "".join(v for _, v in fields[a:b])
    value = lambda i: fields[i][1]
    (k,), (m,), (s,) = at("levels"), at("Message"), at("Nspk")
    pub, msg, sig = join(k, m), join(m, s), join(s, None)
    L = int(value(k), 16)
    if part == "short":
        print(f"second.HSS.verify {pub} {msg} {sig} => 1")
    seeds = [(f"x{value(i + 1)}", f"x{value(i)}") for i in at("SEED")]
    if not seeds:
        continue
    # The leaf number, typecodes and randomizer of each level, from the signature.
    qs = at("q")
    ends = [next(j for j in at("LMS type") if j > i) for i in qs]
    types = [(int(value(e), 16), int(value(i + 1), 16)) for i, e in zip(qs, ends)]
    if part == "short":
        i, e, (t, o), (I, SEED) = qs[-1], ends[-1], types[-1], seeds[-1]
        print(f"second.A.sign {t} {o} {I} {SEED} {int(value(i), 16)} {msg} x{value(i + 2)} => {join(i + 1, e)}")
    if part == "short" or max(HEIGHT(t) for t, _ in types) > 10:
        continue
    (t, o), (I, SEED) = types[0], seeds[0]
    print(f"second.LMS.publicKey {t} {o} {I} {SEED} => x{pub[9:]} x{pub[57:]} 0")
    # Algorithm 7, and then Algorithm 8 from the state in which each level is about to use its leaf. With two
    # levels, the lower one is first marked as exhausted, so that the upper one signs it again with that leaf.
    q = [int(value(i), 16) for i in qs]
    run = [str(L)] + [f"{t} {o}" for t, o in types] + [f"1 {d} {I} {S}" for d, (I, S) in enumerate(seeds)]
    run += [f"2 {d} x{value(i + 2)}" for d, i in enumerate(qs)] + ["3"]
    if L == 1:
        print("second.HSS.whole", *run, f"0 0 {q[0]} 4 {msg} => {pub} {sig} {q[0] + 1}")
    else:
        import importlib.util, os
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "random", "Rfc8554Second.py")
        spec = importlib.util.spec_from_file_location("lms", path); lms = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(lms)
        (t, o), (I, SEED), C = types[1], seeds[1], value(qs[1] + 2)
        first = lms.lms_sign(t, o, bytes.fromhex(I[1:]), bytes.fromhex(SEED[1:]), 0, b"", bytes.fromhex(C))
        print("second.HSS.whole", *run, f"0 0 {q[0]} 0 1 {2 ** HEIGHT(t)} 4 x 0 1 {q[1]} 4 {msg} => {pub}",
              f"{join(s, qs[1])}{first.hex()} {q[0] + 1} 1 {sig} {q[0] + 1} {q[1] + 1}")
