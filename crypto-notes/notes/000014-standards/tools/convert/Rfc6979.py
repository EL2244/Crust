import json, re

def number(s):
    return int(re.sub(r"\s", "", s), 16)

def rfc6979_text(path):
    """A.2 of the text of the RFC."""
    text = re.sub(r"\nPornin .*\n\W*RFC 6979 .*\n", "\n", open(path).read())
    return key_pairs(re.split(r"\nA\.2\.\d+\.  ", text.split("\nA.3.  Sample Code")[0])[1:])

def cctv(path):
    """One key pair in the form of A.2."""
    return key_pairs([open(path).read().split("```")[1].replace("\n", "\n ")])

def key_pairs(parts):
    for part in parts:
        head, *signatures = part.split("With ")
        field = lambda s, name: number(re.search(rf"\n +{name} = ((?:[0-9A-F]+\s+)+)", s + "\n")[1])
        curve = re.search(r"curve: NIST (\S+)", head)
        group, args = (curve[1], "") if curve else ("DSA", "{} {} {} ".format(*(field(head, n) for n in "pqg")))
        x = field(head, "x")
        yield f"public-{group} {args}{x} => " + " ".join(str(field(head, n)) for n in (("Ux", "Uy") if curve else "y"))
        if curve:
            qlen = int(re.search(r"qlen = (\d+)", head)[1])
            yield f"qlen {field(head, 'q')} => {qlen} {-(-qlen // 8) * 8}"
        for s in signatures:
            H, m = re.match(r'(\S+), message = "(.+)"', s).groups()
            yield f"sign-{group}-{H} {args}{x} x{m.encode().hex()} => " + " ".join(str(field(s, n)) for n in "krs")

def acvp_detecdsa(path):
    """Groups that randomize the message (SP 800-106) are left out."""
    for g in json.load(open(path))["testGroups"]:
        if "conformance" not in g:
            op, d = f"sign-{g['curve']}-{g['hashAlg'].replace('SHA2', 'SHA')}", int(g["d"], 16)
            for t in g["tests"]:
                yield f"{op} {d} x{t['message'].lower()} => " + " ".join(str(int(t[n], 16)) for n in "krs")

def cavp_siggen(path):
    """The files SigGen.txt, which give k, with one public key in three."""
    text = re.sub(r"\[(?:mod = L=\d+, N=\d+|([PKB])-(\d+)), ?SHA-(\d+)\]", r"[curve = \1_\2]\n[H = \3]", open(path).read())
    fields = {}
    for name, value in re.findall(r"^\[?(\w+) = (\w+)", text, re.M):
        fields[name.upper()] = value
        if name == "S":
            n = lambda names: " ".join(str(int(fields[c], 16)) for c in names.split())
            group, args, x, y = (("DSA", n("P Q G") + " ", n("X"), n("Y")) if "P" in fields else
                                 (fields["CURVE"].replace("_", "-"), "", n("D"), n("QX QY")))
            if int(x) % 3 == 0:
                yield f"public-{group} {args}{x} => {y}"
            yield f"plain-{group}-SHA-{fields['H']} {args}{x} x{fields['MSG']} {n('K')} => {n('R S')}"

FORMATS = {"rfc6979-text": rfc6979_text, "cctv-rfc6979": cctv, "acvp-detecdsa": acvp_detecdsa,
           "cavp-siggen-k": cavp_siggen}
