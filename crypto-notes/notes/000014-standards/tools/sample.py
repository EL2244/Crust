#!/usr/bin/env python3
"""sample.py DOC: writes vectors/DOC/sample/, lines drawn from each of the files that only the folder VECTORS has.
The files of the sources in BY_HASH are named by hash only."""
import os, random, re, subprocess, sys, tempfile
here, doc = os.path.dirname(os.path.abspath(__file__)), sys.argv[1]
BY_HASH = "rooterberg|mlswg|nss|wolfssl|wireshark|scapy|lrng|accumulated|cctv-rfc6979"
sample = f"{here}/../vectors/{doc}/sample"
os.makedirs(sample, exist_ok=True)
for part, budget in ("short", 150000), ("long", 60000), ("fast", 20000):
    with tempfile.TemporaryDirectory() as whole, tempfile.TemporaryDirectory() as kept:
        subprocess.run([f"{here}/vectors.sh", doc, whole, part], check=True)
        subprocess.run([f"{here}/vectors.sh", doc, kept, part], check=True, env={**os.environ, "VECTORS": ""})
        files = sorted(f for f in set(os.listdir(whole)) - set(os.listdir(kept)) if not re.search(f"-({BY_HASH})[-.]", f))
        lines = []
        for f in files:
            these, share = open(f"{whole}/{f}").readlines(), budget // len(files)
            small = [l for l in these if len(l) <= share // 2] or [min(these, key=len)]
            stride = -(-sum(map(len, small)) // share)
            lines += random.Random(0).sample(small, -(-len(small) // stride))
    if lines:
        open(f"{sample}/{part}.vec", "w").writelines(lines)
    elif os.path.exists(f"{sample}/{part}.vec"):
        os.remove(f"{sample}/{part}.vec")
