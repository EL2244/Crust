#!/usr/bin/env python3
"""rfc9474-second.py rfc9474.txt > ../vectors/Rfc9474Second/rfc.vec: the example of section 3 and Appendix A."""
import re, sys

text = open(sys.argv[1]).read()
print("slice x010203040506 1 5 => x0203040506")
for name, body in re.findall(r"A\.\d\. +(RSABSSA\S+) Test Vector\s+(p = .*?sig = [0-9a-f\s]+?)\s+(?=A\.|Ack)", text, re.S):
    v = {k: "".join(h.split()) for k, h in re.findall(r"(\w+) =((?:\s*[0-9a-f]+$)*)", body, re.M)}
    p, q, n, e, d, inv = (int(v[k], 16) for k in ("p", "q", "n", "e", "d", "inv"))
    V, r, bits = "x" + name.encode().hex(), pow(inv, -1, n), n.bit_length()
    x = lambda k: "x" + v[k]
    print(f"# {name}")
    print(f"size {n} => {bits} {len(v['sig']) // 2}")
    print(f"prepare {V} {x('msg')} {x('msg_prefix')} => {x('prepared_msg')}")
    print(f"encode {V} {bits - 1} {x('prepared_msg')} {x('salt')} => {x('encoded_msg')}")
    print(f"blind {V} {n} {e} {x('prepared_msg')} {x('salt')} {r} => {x('blinded_msg')} {inv}")
    print(f"blindSign {n} {e} {n} {d} {x('blinded_msg')} => {x('blind_sig')}")
    print(f"blindSign {n} {e} {p} {q} {d % (p - 1)} {d % (q - 1)} {pow(q, -1, p)} {x('blinded_msg')} => {x('blind_sig')}")
    print(f"finalize {V} {n} {e} {x('prepared_msg')} {x('blind_sig')} {inv} => {x('sig')}")
    print(f"protocol {V} {n} {e} {d} {x('msg')} {x('msg_prefix') if v['msg_prefix'] else 'fail'} {x('salt')} {r} => "
          f"{x('prepared_msg')} {x('sig')}")
    print(f"accept {V} {n} {e} {x('prepared_msg')} {x('sig')} => {x('msg')}")
