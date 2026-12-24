#!/usr/bin/env python3
"""Prints test vectors from the unmodified lean.c. It needs clang and AVX-512.

    python3 generate.py [multiple] > lean-c.txt

lean.c is built as a shared library with 'static' defined away, so that ctypes can call it.
Local variables are zeroed, because its static ones rely on that.
"""
import contextlib, ctypes, hashlib, os, pathlib, subprocess, sys, tempfile

DESIGN = pathlib.Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(DESIGN))
import bench

# The name, trees, challenge bits, commitment bytes and number of vectors of each parameter set.
SETS = [("recommended", 9, 112, 17, 6), ("fast", 14, 117, 19, 3), ("slow", 7, 109, 17, 1)]
FLAGS = """-DASCON=1 -DWITNESS=840 -DDEGREE=9
           -Dstatic= -ftrivial-auto-var-init=zero -shared -fPIC -Wl,-Bsymbolic"""


@contextlib.contextmanager
def c_output_discarded():
    sys.stdout.flush()
    saved = os.dup(1)
    os.dup2(os.open(os.devnull, os.O_WRONLY), 1)
    yield
    ctypes.CDLL(None).fflush(None)
    os.dup2(saved, 1)


def load(directory, tau, b, com):
    "Has bench.py write the residue tables, and runs main once to read them into lean.c's globals."
    bench.TMP = directory
    bench.run("ascon", 840, 9, [b // tau + (i < b % tau) for i in range(tau)], com, 1, 0)
    library = f"{directory}/lean-{tau}.so"
    subprocess.check_call(bench.BUILD + FLAGS.split() + [DESIGN / "lean.c", "-o", library])
    lean = ctypes.CDLL(library)
    table = f"{directory}/gadget-{tau}-{b}-{com}".encode()
    with c_output_discarded():
        lean.main(4, (ctypes.c_char_p * 4)(b"lean", table, b"1", b"0"))
    return lean


def vector(lean, secret_key, x):
    buffer = ctypes.create_string_buffer
    statement = buffer(secret_key[:16] + bytes(40) + x, 128)
    key, witness, output, proof = buffer(secret_key[16:], 24), buffer(256), buffer(32), buffer(16384)
    lean.keygen(statement, key)
    lean.evaluate(statement, witness, output, key)
    lean.prove(proof, statement, witness)
    size = ctypes.c_int.in_dll(lean, "size").value
    return dict(secret_key=secret_key, public_key=statement.raw[:56], input=x, output=output.raw, proof=proof.raw[:size])


multiple = int(sys.argv[1]) if sys.argv[1:] else 1
with tempfile.TemporaryDirectory() as directory:
    for name, tau, b, com, count in SETS:
        lean = load(directory, tau, b, com)
        for i in range(count * multiple):
            coins = {1: bytes(65), 2: b"\xff" * 65}.get(i) or hashlib.shake_256(f"{name} {i}".encode()).digest(65)
            print(f"params = {name}")
            for field, value in vector(lean, coins[:33], coins[33:]).items():
                print(f"{field} = {value.hex()}")
            print()
