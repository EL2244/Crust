#!/usr/bin/env python3
"""rfc9591-second.py rfc9591.txt > ../vectors/Rfc9591Second/rfc.vec: the parameters of section 6, and Appendix E."""
import re, sys

text = open(sys.argv[1]).read()
flat = lambda s: "".join(s.split())
def part(a, b):
    i = text.rindex("\n" + a)
    return text[i:text.index("\n" + b, i + 1)]

sections = {}
for s in range(1, 6):
    t = part(f"6.{s}.  ", f"6.{s + 1}.  ")
    order = flat(re.search(r"Order\(\):  Return ([-+^ \w\n]+?)[.(]", t)[1])
    p = int(order, 16) if "x" in order else (lambda e, c: 2**int(e) + int(c))(*re.fullmatch(r"2\^(\d+)(.\d+)", order).groups())
    Ne, Ns = re.search(r"Ne = (\d+) and Ns = (\d+)", t).groups()
    Nh = re.search(r"Hash \(H\):.*?\s(\d+)\s+bytes", t, re.S)[1]
    h = re.search(r"\[(\d)\]\[z\]B", t)
    context = flat(re.search(r'parameter is\s+"(.*?)"', t, re.S)[1])
    sections[re.search(r"FROST\(.*\)", t)[0]] = s, "little" if "little-endian" in t else "big"
    print(f"parameters {s} => {p} {Ne} {Ns} {Nh} {h[1] if h else 1} {-(-3 * (p - 1).bit_length() // 16)} x{context.encode().hex()}")
print("evaluate 1 5 3 2 1 => 38")

for n in range(1, 6):
    t = part(f"E.{n}.  ", f"E.{n + 1}.  " if n < 5 else "Acknowledg")
    s, endian = sections[re.search(r"FROST\(.*\)", t)[0]]
    v = {k: flat(h) for k, h in re.findall(r"^ +([\w \[\]]+): ([0-9a-f,]+(?:\n +[0-9a-f]+$)*)", t, re.M)}
    x, k = lambda a: "x" + v[a], lambda a: int.from_bytes(bytes.fromhex(v[a]), endian)
    ids, low, high = v["participant_list"].split(","), v["MIN_PARTICIPANTS"], v["MAX_PARTICIPANTS"]
    each = lambda f, l=ids: " ".join(str(f(i)) for i in l)
    PK, msg, sk, Ne = x("group_public_key"), x("message"), k("group_secret_key"), len(v["group_public_key"])
    comm = lambda i: f"{x(f'P{i} hiding_nonce_commitment')} {x(f'P{i} binding_nonce_commitment')}"
    session = f"{s} {PK} {msg} {len(ids)} {each(lambda i: f'{i} {comm(i)}')}"
    share = lambda i: k(f"P{i} participant_share")
    print(f"# E.{n}\nbase {s} {sk} => {PK}\nadmits {s} {low} {high} {each(str)} => b1")
    for i in range(1, int(high) + 1):
        print(f"evaluate {s} {i} {sk} {k('share_polynomial_coefficients[1]')} => {share(i)}")
    print(f"combine {s} {low} {high} {each(lambda i: f'{i} {share(i)}')} => {sk}")
    print(f"factors {session} => {each(lambda i: f'''{i} {k(f'P{i} binding_factor')}''')}")
    for i in ids:
        P = lambda a, f=x: f(f"P{i} {a}")
        d, e, width = P("hiding_nonce", k), P("binding_nonce", k), len(v[f"P{i} sig_share"])
        print(f"commit {s} {i} {share(i)} {P('hiding_nonce_randomness')} {P('binding_nonce_randomness')} => {d} {e} {comm(i)}")
        print(f"transcript {session} => {P('binding_factor_input')[:-width]}")
        print(f"serializeScalar {s} {i} => x{P('binding_factor_input')[-width:]}")
        print(f"sign {session} {i} {share(i)} {d} {e} => {P('sig_share', k)}")
        print(f"respond {session} {i} {share(i)} {d} {e} => {P('sig_share')} b0")
    R, z = "x" + v["sig"][:Ne], int.from_bytes(bytes.fromhex(v["sig"][Ne:]), endian)
    print(f"aggregate {session} {each(lambda i: k(f'P{i} sig_share'))} => {R} {z}")
    print(f"publish {session} {each(lambda i: x(f'P{i} sig_share'))} => {x('sig')}")
    print(f"verify {s} {PK} {msg} {x('sig')} => b1\nschnorrVerify {s} {msg} {R} {z} {PK} => b1")
