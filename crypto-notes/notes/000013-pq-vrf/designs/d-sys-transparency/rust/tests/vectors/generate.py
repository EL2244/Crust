#!/usr/bin/env python3
"""Writes the vectors in this folder from the design's ref.py and prover.c.

The only change to the reference is that os.urandom returns a fixed stream. The 136-bit keys
come from the patch in analysis/s-sys-transparency/long_keys.py. Every proof is accepted by the
Python verifier before it is written. This needs numpy, cryptography, clang and AVX-512.
"""
import os
import random
import sys
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DESIGN = HERE.parents[2]
LONG_KEYS = DESIGN.parents[1] / "analysis/s-sys-transparency/long_keys.py"

# Between them, these reach every case of Python's repr of bytes.
INPUTS = [b"alice@example.com", b"o'brien", bytes(range(256))]


def stream(state):
    """The same bytes as TestRng in tests/reference.rs."""

    def read(count):
        nonlocal state
        out = bytearray()
        for _ in range(count):
            state = (state * 6364136223846793005 + 1442695040888963407) % 2**64  # Knuth's MMIX constants
            out.append(state >> 56)
        return bytes(out)

    return read


def write(name, vectors):
    (HERE / name).write_text("".join(f"{k} = {v.hex()}\n" for k, v in vectors.items()))


def scheme_vectors(ref):
    proofs, prove = [], ref.Padded.prove

    def recording_prove(*args):
        proofs.append(prove(*args))
        return proofs[-1]

    ref.Padded.prove = recording_prove
    out, keys = {}, []
    for name, parity in ("odd", 1), ("even", 0):
        os.urandom = stream(parity)
        key = ref.Ascon(parity)
        keys.append(key)
        seed, image = key.pk
        out[f"{name}.public_key"] = seed.to_bytes(16, "little") + image.to_bytes(40, "little")
        ref.knowledge(key)
        out[f"{name}.key_proof"] = proofs.pop()
        assert ref.lookup(key, INPUTS)[0]
        out[f"{name}.labels"] = key.labels(INPUTS).tobytes()
        out[f"{name}.direct_proof"] = proofs.pop()

    os.urandom = stream(2)
    names = [i.to_bytes(4, "little") for i in range(2**18)]
    rows = np.hstack([key.labels(names) for key in keys])
    assert ref.list_proof(ref.Ascon.rotation(keys[0].pk, keys[1].pk), rows, keys)[0]
    out["rotation_proof"] = proofs.pop()
    return out


def sumcheck_vectors(ref):
    """prover.c's bare messages for an irregular circuit, on rows that do not satisfy it."""
    choose = random.Random(0)

    def build(row, key):
        wires = row + key
        for _ in range(600):
            a, b = choose.sample(wires, 2)
            wires.append(a & b if choose.random() < 0.4 else a ^ b)
        return wires[-40:]

    circuit = ref.C.Circuit(64, 8, build)
    key = [0xB2 >> i & 1 for i in range(8)]
    out = {
        "gates": np.array([n[:3] for n in circuit.nodes if n[0] >= ref.C.XOR], "<u2").tobytes(),
        "outputs": np.array(circuit.out, "<u2").tobytes(),
    }
    for log_rows in 15, 16:
        rows = ref.arr([ref.H(64, "row", i) for i in range(2**log_rows)], 8)
        transcript, messages = ref.Transcript(0), []

        def ask(*sent):
            messages.extend(sent)
            return transcript.coin(*sent)

        ref.run_prover(circuit, ref.columns(rows), log_rows, key, ask)
        out[f"messages.{log_rows}"] = ref.arr(messages, 16).tobytes()
    return out


def main():
    sys.path.insert(0, str(DESIGN))
    import ref

    write("sumcheck.txt", sumcheck_vectors(ref))
    write("key128.txt", scheme_vectors(ref))

    patch, scope = LONG_KEYS.read_text(), {"__file__": str(LONG_KEYS)}
    exec(patch[: patch.index("\nprint(")], scope)
    scope["K"].library = ref.library
    write("key136.txt", scheme_vectors(scope["K"]))


if __name__ == "__main__":
    main()
