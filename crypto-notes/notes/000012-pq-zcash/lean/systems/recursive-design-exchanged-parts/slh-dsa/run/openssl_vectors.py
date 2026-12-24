#!/usr/bin/env python3
"""Writes SlhCircuit/OpensslVectors.lean: deterministic SLH-DSA-SHA2-128f signatures made by OpenSSL 3.5 or later.
Usage: python3 openssl_vectors.py > ../SlhCircuit/OpensslVectors.lean"""
import hashlib, os, subprocess, tempfile

def sign(tag, ctx, msg):
    with tempfile.TemporaryDirectory() as d:
        k, m, s = (os.path.join(d, x) for x in "kms")
        seed = hashlib.sha384(tag).hexdigest()
        run = lambda *a: subprocess.run((os.environ.get("OPENSSL", "openssl"),) + a, check=True, capture_output=True).stdout
        run("genpkey", "-algorithm", "SLH-DSA-SHA2-128f", "-pkeyopt", "hexseed:" + seed, "-out", k)
        pk = run("pkey", "-in", k, "-pubout", "-outform", "DER")[-32:]
        open(m, "wb").write(msg)
        opt = ("-pkeyopt", "hexcontext-string:" + ctx.hex()) if ctx else ()
        run("pkeyutl", "-sign", "-rawin", "-inkey", k, "-in", m, "-out", s, "-pkeyopt", "deterministic:1", *opt)
        return pk, open(s, "rb").read()

print('''import SlhCircuit.Sha256SlhSpec
/-! A test of `verify` against OpenSSL, run as compiled code. Written by run/openssl_vectors.py. -/
namespace SlhRows.OpensslVectors
def bits (s : String) : B := s.toList.flatMap fun c => nb 4 (if c.isDigit then c.toNat - 48 else c.toNat - 87)
def flip (l : B) (i : Nat) : B := l.modify i (!·)
/-- The signature passes. With faults, it fails after a bit is changed in the message, the key's root, the randomizer, a FORS path or the last chain, or a byte is added to the context. -/
def test (faults : Bool) (pk ctx msg sig : String) : Bool := let k := bits pk; let c := bits ctx; let m := bits msg; let s := bits sig
  verify m s c k && (!faults || !verify (flip m 0) s c k && !verify m s c (flip k 200) && !verify m s (c ++ nb 8 0) k &&
    [0, 300, 128 * 1064 + 7].all fun i => !verify m (flip s i) c k)''')
for tag, ctx, msg in [(b"one", b"pq-slh", hashlib.sha256(b"message").digest()), (b"two", b"", b"abc"), (b"three", bytes(range(255)), bytes(range(200)))]:
    pk, sig = sign(tag, ctx, msg)
    print(f'#guard test {str(tag == b"one").lower()} "{pk.hex()}" "{ctx.hex()}" "{msg.hex()}"\n  "{sig.hex()}"')
print("end SlhRows.OpensslVectors")
