import json, os, re
from common import botan, rsp

def cavp_sha3(path):
    name = os.path.basename(path)
    op = re.match(r"SHA3_\d+|SHAKE\d+", name)[0].replace("_", "-")
    records = rsp(path)
    if "Monte" not in name:
        for r in records:
            n = r.get("Len") or r["Input Length"]
            if op.startswith("SHA3"):
                yield f"{op} x{r['Msg']} {n} => x{r['MD']}"
            else:
                yield f"{op} x{r['Msg']} {n} {r['Outputlen']} => x{r['Output']}"
    elif op.startswith("SHA3"):
        seed = next(records)["Seed"]
        for r in records:
            yield f"{op}-monte x{seed} => x{r['MD']}"
            seed = r["MD"]
    else:
        r = next(records)
        lo, hi = (int(r[f"{m} Output Length (bits)"]) // 8 for m in ("Minimum", "Maximum"))
        seed, length = r["Msg"], hi
        for r in records:
            yield f"{op}-monte x{seed} {length} {lo} {hi} => x{r['Output']}"
            seed, length = r["Output"], lo + int(r["Output"][-4:], 16) % (hi - lo + 1)

def nist_sha3_example(path):
    """An example with intermediate values: the state after each step mapping, and the digest."""
    text = open(path).read()
    hexa = lambda s: "x" + "".join(re.findall(r"\b[0-9A-F]{2}\b", s)).lower()
    state = None
    for title, body in re.findall(r"^(Xor'd state \(in bytes\)|After \w+|Round #\d+)\s*$((?:\s*(?:[0-9A-F]{2}\b|-+$))*)", text, re.M):
        if title.startswith("Round"):
            ir = title[7:]
            continue
        step = title[6:].lower()
        if step in ("theta", "rho", "pi", "chi", "iota"):
            yield f"{step} 1600 {state}{' ' + ir if step == 'iota' else ''} => {hexa(body)}"
        state = hexa(body)
    bits = "".join(re.findall(r"\b[01]\b", re.search(r"Msg as bit string(.*?)About", text, re.S)[1]))
    message = int(bits[::-1], 2).to_bytes((len(bits) + 7) // 8, "little").hex()
    yield f"{re.search(r'SHA3-\d+', text)[0]} x{message} {len(bits)} => {hexa(text.split('Hash val is')[1])}"

def keccak_kat(path):
    for r in rsp(path):
        yield f"SHAKE256 x{r['Msg']} {r['Len']} {4 * len(r['Squeezed'])} => x{r['Squeezed']}"

def xkcp_function(name):
    """The operation, and whether it takes the length of the output."""
    if m := re.search(r"SHA3-\d+|SHAKE\d+", name):
        return m[0], "SHAKE" in m[0]
    return "KECCAK {} {}".format(*re.search(r"r(\d+)c(\d+)", name).groups()), True

def xkcp_kat(path, every=1):
    op, xof = xkcp_function(os.path.basename(path))
    for r in list(rsp(path))[::every]:
        out = r.get("MD") or r["Squeezed"]
        yield f"{op} x{r['Msg']} {r['Len']}{f' {4 * len(out)}' * xof} => x{out}"

def xkcp_steps(path):
    """The round constants, and the state after each step mapping, printed as lanes."""
    text = open(path).read()
    b = int(re.search(r"F-(\d+)", path)[1])
    lanes = lambda s: "x" + "".join(bytes.fromhex(lane)[::-1].hex() for lane in s.split())
    for ir, rc in re.findall(r"RC\[(\d+)\]\[0\]\[0\] = (\w+)", text):
        yield f"iota {b} x{'0' * (b // 4)} {int(ir)} => {lanes(rc).ljust(b // 4 + 1, '0')}"
    for title, body in re.findall(r"^([A-Z-][^\n]*)\n((?:[0-9A-F ]+\n)*)", text, re.M):
        if title.startswith("Input"):
            first = state = "x" + body.replace(" ", "").strip()
        elif title.startswith("--- Round"):
            ir = title.split()[2]
        elif title.startswith("After"):
            step = title[6:-1]
            yield f"{step} {b} {state}{f' {ir}' * (step == 'iota')} => {lanes(body)}"
            state = lanes(body)
        elif title.startswith("State"):
            yield f"KECCAK-f {b} {first} => x{body.replace(' ', '').strip()}"

def xkcp_sponge(path):
    """Each call of the permutation, and the output as far as it is printed."""
    op, xof = xkcp_function(os.path.basename(path))
    for example in open(path).read().split("+++ Example")[1:]:
        field = lambda title: [x.replace(" ", "") for x in re.findall(title + r"[^\n]*:\n(.*)", example)]
        for a, b in zip(field("Input of permutation"), field("State after permutation")):
            yield f"KECCAK-f 1600 x{a} => x{b}"
        [message], [bits], out = field("Input message .last"), field("Input message .in bits"), "".join(field("Squeezed"))
        yield f"{op} x{message} {len(bits)}{f' {4 * len(out)}' * xof} => x{out}"

def rooterberg_raw(path):
    for t in json.load(open(path))["tests"]:
        yield f"RawSHAKE{path[-8:-5]} x{t['ikm']} {4 * len(t['ikm'])} {8 * t['size']} => x{t['okm']}"

FORMATS = {"rooterberg-raw": rooterberg_raw, "cavp-sha3": cavp_sha3, "nist-sha3-example": nist_sha3_example, "keccak-kat": keccak_kat,
           "xkcp-kat": xkcp_kat, "xkcp-kat-some": lambda path: xkcp_kat(path, 45), "xkcp-steps": xkcp_steps,
           "xkcp-sponge": xkcp_sponge, "botan-keccak": lambda path: (
               f"KECCAK {2 * int(h[-4:-1])} x{r['In']} {4 * len(r['In'])} {h[-4:-1]} => x{r['Out']}" for h, r in botan(path))}
