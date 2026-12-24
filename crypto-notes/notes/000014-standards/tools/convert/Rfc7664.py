import hmac, json, os, re
from Crypto.PublicKey.ECC import EccPoint, _curves

P256 = _curves["p256"]
p, q = int(P256.p), int(P256.order)
# The second Oakley group of RFC 2409.
MODP = int("FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DD"
           "EF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED"
           "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF", 16)
GROUPS = {"1300": (f"0 {p} {p - 3} {int(P256.b)} {int(P256.Gx)} {int(P256.Gy)} {q}", 32, 3),
          "0200": (f"1 {MODP} 2 {MODP // 2}", 128, 2)}
bits = lambda x: "b" + "".join(f"{byte:08b}" for byte in x)

def numbers(commit):
    """The group, and the scalar and the element, or None if the lengths are not those of the group."""
    group, size, n = GROUPS.get(commit[:4], ("", 0, 0))
    if len(commit) == 4 + 2 * size * n:
        return group, [int(commit[i:i + 2 * size], 16) for i in range(4, len(commit), 2 * size)]

def hostap(path):
    v = json.load(open(path))
    A1 = dict(reversed(re.findall(r"^(\w) = (\w+)", open(os.path.join(os.path.dirname(path), "../Sp80056a/cavp/RFC5114.txt")).read(), re.M)))
    GROUPS["1600"] = (f"1 {int(A1['P'], 16)} {int(A1['G'], 16)} {int(A1['Q'], 16)}", 128, 2)
    e, text = v["exchange"], lambda l: " ".join(map(str, l))
    private, mask = int(e["local_rand"], 16), int(e["local_mask"], 16)
    (group, own), (_, peer) = numbers(e["local_commit"]), numbers(e["peer_commit"])
    PE = -EccPoint(*own[1:]) * pow(mask, -1, q)
    ss = int(((PE * peer[0] + EccPoint(*peer[1:])) * private).x)
    # The file gives the keys that IEEE 802.11 derives from ss.
    seed, context = hmac.digest(bytes(32), ss.to_bytes(32, "big"), "sha256"), ((own[0] + peer[0]) % q).to_bytes(32, "big")
    keys = [hmac.digest(seed, bytes([i, 0]) + b"SAE KCK and PMK" + context + bytes([0, 2]), "sha256").hex() for i in (1, 2)]
    assert keys == [e["kck"], e["pmk"]]
    start = {group: f"{text(map(int, PE.xy))} {private} {text(own)}", GROUPS["0200"][0]: "4 3 5 4",
             GROUPS["1600"][0]: f"{int(A1['G'], 16)} 3 5 {int(A1['G'], 16)}"}
    names = text(map(bits, [bytes.fromhex(e["addr1"]), bytes.fromhex(e["addr2"]), e["pw"].encode()]))
    yield f"ECC-PE-SAE {names} x{b'SAE Hunting and Pecking'.hex()} 40 {group[2:]} => {text(map(int, PE.xy))}"
    yield f"commit {group} {text(map(int, PE.xy))} 1 {private} {mask} => {private} {text(own)}"
    yield f"sharedSecret {group} {start[group]} {text(peer)} => {ss}"
    for c in v["commits"]:
        if found := numbers(c["commit"]):
            group, (scalar, *element) = found
            valid = c["accepted"] or "scalar (" in c["note"]
            yield f"validate {group} {text(element)} => {text(element) if valid else 'b'}"
            if not c["accepted"]:
                yield f"sharedSecret {group} {start[group]} {scalar} {text(element)} => fail"

FORMATS = {"hostap-sae": hostap}
