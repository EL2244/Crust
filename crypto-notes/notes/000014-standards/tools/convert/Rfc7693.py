import json, os
from common import botan, evp, rsp

def pyca_blake2(path):
    """Unkeyed digests of the largest size."""
    op, nn = {"blake2b.txt": ("BLAKE2b", 64), "blake2s.txt": ("BLAKE2s", 32)}[os.path.basename(path)]
    for r in rsp(path):
        yield f"{op} {nn} x x{r['Msg'][:int(r['Len']) // 4]} => x{r['MD']}"

def blake2_kat(path):
    """The parallel and extendable variants are not in the RFC."""
    for t in json.load(open(path)):
        if t["hash"] in ("blake2b", "blake2s"):
            yield f"BLAKE2{t['hash'][-1]} {len(t['out']) // 2} x{t['key']} x{t['in']} => x{t['out']}"

def botan_blake2(path):
    for name, r in botan(path):
        yield f"{name[:7]} {int(name[8:-1]) // 8} x{r.get('Key', '')} x{r['In']} => x{r['Out']}"

def openssl_blake2(path):
    """Salt and personalization are not in the RFC."""
    for r in evp(path):
        if (name := r.get("MAC") or r.get("Digest")) and not {"Salt", "Custom"} & set(r):
            nn = r.get("size") or (len(r["Output"]) // 2 if "Output" in r else r["OutputSize"])
            yield (f"BLAKE2{name[6].lower()} {nn} x{r.get('Key', '')} x{r.get('Input', '')} => "
                   + ("fail" if "Result" in r else "x" + r["Output"]))

FORMATS = {"pyca-blake2": pyca_blake2, "blake2-kat": blake2_kat, "botan-blake2": botan_blake2,
           "openssl-blake2": openssl_blake2}
