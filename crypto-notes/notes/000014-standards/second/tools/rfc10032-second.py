#!/usr/bin/env python3
"""rfc10032-second.py rfc10032.txt > ../vectors/Rfc10032Second/rfc.vec: the vectors of Appendix A of RFC 10032."""
import re, sys

text = open(sys.argv[1]).read()
text = text[text.rindex("\nAppendix A."):text.rindex("\nAcknowledgments")]
IDS = {("128", "L"): 32, ("256", ""): 33, ("128", "X2"): 34, ("128", "X4"): 35, ("256", "X2"): 36, ("256", "X4"): 37}
fields = lambda s: {k: "x" + re.sub(r"\s", "", v) for k, v in re.findall(r"\n   (\S+) *:((?:[ \n]+[0-9a-f]{2,}(?=\n))*)", s)}
state = lambda f, n, D: "x" + "".join(f[f"V[{j},{i}]" if D else f"S{j}"][1:] for i in range(D or 1) for j in range(n))

for title, body in re.findall(r"^(A\.[\d.]+  .*)\n((?:\n|   .*\n)*)", text, re.M):
    print("#", title)
    if m := re.search(r"AEGIS(?:MAC)?-(128|256)(L|X\d|) ", title):
        family, kind = m.groups()
        D, n = int(kind[1:] or 0), {"128": 8, "256": 6}[family]
    before, _, after = body.partition("After")
    f, g = fields(before + "\n"), fields(after + "\n")
    if "AESRound" in title:
        print("second.AESRound", f["in"], f["rk"], "=>", f["out"])
    elif "Update" in title:
        print("second.Update", family, D, state(f, n, D), *(f[k] for k in f if k[0] == "M"), "=>", state(g, n, D))
    elif "Initial" in title:
        print("second.ctx", D, "=>", *(f[f"ctx[{i}]"] for i in range(D)))
        print("second.Init", family, D, f["key"], f["nonce"], "=>", state(g, n, D))
    for t in (128, 256) if "tag128" in f else ():
        tag, X, kn = f[f"tag{t}"], f"{family} {D} {t}", f"{f['key']} {f['nonce']}"
        if "data" in f:
            print("second.Mac", X, f["data"], kn, "=>", tag)
            if D:
                print("second.tags", X, f["data"], kn, "=>", f[f"tags{t}"])
            continue
        msg, combined = f.get("msg", "fail"), f["ct"] + tag[1:]
        assert ("MUST return" in body) == (msg == "fail")
        if msg != "fail":
            print("second.Encrypt", X, msg, f["ad"], kn, "=>", f["ct"], tag)
            print("second.encrypt", IDS[family, kind], t, kn, msg, f["ad"], "=>", combined)
            if f["ad"] == "x" and set(msg) <= set("x0"):
                n_bits = 4 * len(msg[1:])
                print("second.Stream", X, n_bits, kn, "=>", "b" + "".join(f"{int(c, 16):04b}" for c in f["ct"][1:]))
        print("second.Decrypt", X, f["ct"], tag, f["ad"], kn, "=>", msg)
        print("second.decrypt", IDS[family, kind], t, kn, combined, f["ad"], "=>", msg)
