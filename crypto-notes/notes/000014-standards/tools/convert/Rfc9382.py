import json
from Crypto.PublicKey import ECC
from Crypto.Signature import eddsa

def kerberos(path):
    """RFC 9588 has the same points and shares. It compresses points, and puts the cofactor into x and y, not into K."""
    for v in json.load(open(path)):
        w, x, y, T, S, K = (bytes.fromhex(v[n]) for n in "wxyTSK")
        if v["group"] == "edwards25519":
            order, row = int(ECC._curves["ed25519"].order), "edwards25519-SHA256-HMAC"
            w, x, y = (int.from_bytes(n, "little") % order for n in (w, x, y))
            P = eddsa.import_public_key(K).pointQ * 8
            K = ECC.construct(curve="ed25519", point_x=P.x, point_y=P.y).export_key(format="raw")
        else:
            curve, row = ECC._curves[v["group"]], v["group"].replace("-", "") + "-SHA512-HMAC"
            w, x, y = (int.from_bytes(n, "big") % int(curve.order) for n in (w, x, y))
            T, S, K = (ECC.import_key(P, curve_name=v["group"]).export_key(format="SEC1") for P in (T, S, K))
        yield f"shares-{row} {w} {x} {y} => x{T.hex()} x{S.hex()} x{K.hex()} x{K.hex()}"

FORMATS = {"kerberos-spake": kerberos}
