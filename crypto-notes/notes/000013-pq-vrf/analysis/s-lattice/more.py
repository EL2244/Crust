"""Runs cleanroom/more_vectors.json on the design's ref.py and vrf.c."""
import sys, json, subprocess, ctypes as C; D, O = "../../designs/d-lattice", "build"; sys.dont_write_bytecode = True; sys.path.insert(0, D)
import ref
subprocess.run(f"clang -w -O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -shared -fPIC -Wl,-Bsymbolic -I{O} {D}/vrf.c -o {O}/f.so -lcrypto -lgmp -lm", shell=True, check=True)
c = C.CDLL(O + "/f.so"); c.setup(); X = bytes.fromhex; t = json.load(open(D + "/cleanroom/more_vectors.json"))["1"]; p = ref.VRF("1"); sk, pk = p.keygen(X(t["seed"])); L = lambda b: C.c_long(len(b))
csk, cpk, key, pr, y = map(C.create_string_buffer, (400000, len(pk), 128, 999, 32)); c.keygen(csk, cpk, X(t["seed"])); assert cpk.raw == pk and c.parse(key, pk); a = b = 0
for v in t["proofs"]: x = X(v["x"]); a += p.prove(sk, x, X(v["rnd"])) == X(v["proof"]); n = c.prove(pr, csk, key, x, L(x), X(v["rnd"])); b += pr.raw[:n] == X(v["proof"])
print(f"proofs reproduced: Python {a}, C {b}, of {len(t['proofs'])}"); assert a == b == len(t["proofs"]); a = b = 0
for v in t["edges"]:
    k, x, proof = pk, X(v["x"]), X(v["proof"])
    if "seed" in v: k = p.keygen(X(v["seed"]))[1]; k = k[:v["pk_offset"]] + X(v["pk_patch"]) + k[v["pk_offset"]+6:]
    a += p.verify(k, x, proof) is None; b += not (c.parse(key, k) and c.verify(y, key, x, L(x), proof, L(proof)))
print(f"edges refused: Python {a}, C {b}, of {len(t['edges'])}"); assert a == b == len(t["edges"])
