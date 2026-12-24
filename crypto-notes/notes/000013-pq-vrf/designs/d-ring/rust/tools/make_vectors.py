#!/usr/bin/env python3
"""Writes tests/vectors.txt from the unmodified C in ../c, which needs clang and AVX-512.

The C is compiled with getrandom redirected to a pipe, so that this script chooses its coins.
"""
import ctypes
import os
import struct
import sys
from pathlib import Path

CRATE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(CRATE.parent / "c"))
import run

RING_SIZE, PROOF_BYTES, COINS_FD = 1024, 4428, 99
FLAGS = f"-shared -fPIC -D_SYS_RANDOM_H -include unistd.h -Dgetrandom(p,n,f)=read({COINS_FD},p,n)"
# The member, and the lengths of the input and the message. Some end a hash at a block boundary.
CASES = [(0, 0, 0), (4, 32, 7), (777, 166, 1), (1023, 127, 400)]

read_end, coin_pipe = os.pipe()
os.dup2(read_end, COINS_FD)


def test_bytes(seed, length):
    """The same generator as in tests/common/mod.rs, with Knuth's MMIX constants."""
    out = bytearray()
    for _ in range(length):
        seed = (seed * 6364136223846793005 + 1442695040888963407) % 2**64
        out.append(seed >> 56)
    return bytes(out)


class Prototype:
    def __init__(self, suite):
        self.c = ctypes.CDLL(run.build("ascon-" + suite, "vectors.so", "ringvrf.c", FLAGS))
        self.c.vrf_init()
        self.public_keys = [self.public_key(member) for member in range(RING_SIZE)]
        self.ring = ctypes.create_string_buffer(48 * RING_SIZE + 32)
        self.c.ring_load(self.ring, b"".join(self.public_keys))

    def public_key(self, member):
        pk, sk = ctypes.create_string_buffer(40), ctypes.create_string_buffer(20)
        os.write(coin_pipe, test_bytes(member, 20))
        self.c.vrf_keygen(pk, sk)
        return pk.raw

    def prove(self, member, x, message, coins):
        """Returns a proof and the output that the C verifier gives for it."""
        ring_at, x_at, message_at = (ctypes.cast(b, ctypes.c_void_p).value for b in (self.ring, x, message))
        statement = struct.pack("5Q", ring_at, x_at, len(x), message_at, len(message))
        proof, output = ctypes.create_string_buffer(PROOF_BYTES), ctypes.create_string_buffer(32)
        os.write(coin_pipe, coins)
        assert self.c.vrf_prove(proof, test_bytes(member, 20), statement)
        assert self.c.vrf_verify(output, statement, proof, ctypes.c_size_t(PROOF_BYTES))
        return proof.raw, output.raw


def record(**fields):
    return "".join(f"{name}={v.hex() if isinstance(v, bytes) else v}\n" for name, v in fields.items())


def records(suite):
    c = Prototype(suite)
    for member, input_length, message_length in CASES:
        x, message = test_bytes(2000 + member, input_length), test_bytes(4000 + member, message_length)
        coins = test_bytes(6000 + member, 60)
        proof, output = c.prove(member, x, message, coins)
        yield record(suite=suite, member=member, public_key=c.public_keys[member], input=x,
                     message=message, coins=coins, output=output, proof=proof)
    total = 0
    for member in range(RING_SIZE):
        proof, _ = c.prove(member, test_bytes(2000 + member, member), b"", test_bytes(8000 + member, 60))
        total ^= int.from_bytes(proof, "little")
    yield record(suite=suite, xor_of_all_proofs=total.to_bytes(PROOF_BYTES, "little"))


(CRATE / "tests/vectors.txt").write_text("\n".join([*records("aes"), *records("shake")]))
