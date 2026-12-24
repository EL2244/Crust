#!/usr/bin/env python3
"""fetch-vectors.py DIR: fills DIR, the folder for VECTORS, with the files that each complete.sha256 lists. They are
found by their hashes in public sources, which need git, pip and some GB, and stay in DIR/sources. FROM=A:B:… names folders that hold them."""
import glob, hashlib, json, os, shutil, subprocess, sys
ROOT, out = os.path.dirname(os.path.dirname(os.path.realpath(__file__))), sys.argv[1]
GIT = {"usnistgov/ACVP-Server": "c719d09ba78c58c8a2083f0967c23fafb2e088bc",
       "C2SP/wycheproof": "3fa63dd0344a",
       "C2SP/wycheproof.git": "a3d5d1423f2592d6646836a45a21a1b209da9f4d",  # a second copy, for later files
       "mlswg/mls-implementations": "66e31c515528f7e69c4ad440fcedb733f4b0bf33",
       "C2SP/CCTV": "b88c4b206254ac543df240097e0f1fcc6a664821",
       "google/boringssl": "32e34941919374448d6e1d25a30267f400abe75e",
       "IETF-Hackathon/pqc-certificates": "9504311933997c3875f9c26616939a8693c28751",
       "digicert/pkilint": "1e057c22e31edaab87c92302d0948b0489036c52",
       "zmap/zlint": "8ee844c396d3bd5efb36390a0744ba6d25fe1327",
       "ZcashFoundation/frost": "0966bd1529aa062ad3b621af99e277f976b1c0f0",
       "randombit/botan": "a473354ff73bbbf7daa2090ec56dc8a084e91bfb",
       "hyperledger/besu-native": "be1d9669c0183615728cdf9bdd8e87b62a327806",
       "paulmillr/noble-curves": "e7cbec65a639b0c037c1832002ccc3de43e39c3e",
       "paulmillr/noble-hashes": "494876cb25c94453156acd2c0d97baa32b7abc97",
       "openssl/openssl": "170c90a991587f28dbe518709c9bd57876647099",
       "nss-dev/nss": "5192d65b7ad0403fba067a10327a33f70ac107e7",
       "bcgit/bc-csharp": "b9c0074fb1b1b210182bba31d236664ea9ca37a8",
       "usnistgov/SP800-90B_EntropyAssessment": "87c104d0ed4cbc96103e7b8b38d6f2c7e0a6b289",
       "smuellerDD/jitterentropy-library": "4e8fe9964d8e97967145d2b833efe420dd275e9e",
       "bleichenbacher-daniel/Rooterberg": "d446fbab802cb8289de36f715231b638066a0fa8",
       "damaki/libkeccak": "4b7174fccbf5461998b18395aaeecc68bb25798d",
       "XKCP/XKCP": "79847d2922fff4470ca640dfa9de4fd9ea8be43a",
       "ascon/ascon-c": "446347f21b209f3921c65ece70027c366cbe1693",
       "P-H-C/phc-winner-argon2": "f57e61e19229e23c4445b85494dbf7c07de721cb",
       "open-quantum-safe/liboqs": "b1cbbb105ca2e1822ccbf8e981cd7a966ec23244",
       "BLAKE2/BLAKE2": "ed1974ea83433eba7b2d95c5dcd9ac33cb847913",
       "Mbed-TLS/TF-PSA-Crypto": "9cf5b1cd131dbf7bc10783cae43498d873cfc310",
       "wolfSSL/wolfssl": "72c249542e391c9abe6ff5b35b1af87e927fba01",
       "wireshark/wireshark": "81a166b3fcbfb3d0ca80cf91bee5480d8b84a2df",
       "secdev/scapy": "996b3d6e56294bfc4cea591ee0e5f2a54a89cb06",
       "smuellerDD/lrng": "ee8cd40e7a655e3bb5d1e27becbceb9d514b0d80",
}
# Of these ACVP files, every n-th test of a group and the first test of each outcome.
EVERY = {"ACVP-AES-KW-1.0": 3, "ACVP-AES-KWP-1.0": 3, "kdf-components-IKEv1-1.0": 4, "kdf-components-ikev2-1.0": 4}

def sample(path, n):
    data = json.load(open(path, encoding="utf-8-sig"))
    for group in data["testGroups"]:
        seen, kept = set(), []
        for i, t in enumerate(group["tests"]):
            outcome = t.get("testPassed"), t.get("reason")
            kept += [t] * (i % n == 0 or outcome not in seen)
            seen.add(outcome)
        group["tests"] = kept
    json.dump(data, open(os.path.dirname(path) + "/sample.json", "w"), indent=2)

tmp = f"{out}/sources"
if "FROM" not in os.environ and not os.path.exists(f"{tmp}/cv"):
    for repo, commit in GIT.items():
        subprocess.run(f"git clone -q https://github.com/{repo} {tmp}/{repo} && git -C {tmp}/{repo} checkout -q {commit}",
                       shell=True, check=True)
    subprocess.run(["pip", "install", "-q", "--target", f"{tmp}/cv", "cryptography_vectors==50.0.2"], check=True)
    for folder, n in EVERY.items():
        sample(f"{tmp}/usnistgov/ACVP-Server/gen-val/json-files/{folder}/internalProjection.json", n)
    subprocess.run([sys.executable, f"{ROOT}/tools/extract.py", tmp], check=True)
found = {hashlib.sha256(open(f"{d}/{f}", "rb").read()).hexdigest(): f"{d}/{f}"
         for root in os.environ.get("FROM", tmp).split(":") for d, _, files in os.walk(root, followlinks=True)
         if "/.git" not in d for f in files if os.path.isfile(f"{d}/{f}")}
missing = []
for listing in glob.glob(f"{ROOT}/vectors/*/complete.sha256") + glob.glob(f"{ROOT}/second/vectors/*/complete.sha256"):
    for digest, path in map(str.split, open(listing)):
        to = f"{out}/{listing.split('/')[-2]}/{path}"
        os.makedirs(os.path.dirname(to), exist_ok=True)
        shutil.copy(found[digest], to) if digest in found else missing.append(to)
sys.exit("not found: " + " ".join(missing) if missing else 0)
