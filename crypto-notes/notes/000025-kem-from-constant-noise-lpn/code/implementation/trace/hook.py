"""Instruments x86-64 assembly: python3 hook.py < in.s > out.s

The outcome of every conditional jump, the target of every jump through a register, and the
address of every memory operand are mixed into the running hashes of main.c. Addresses at a fixed
distance from the instruction or the stack pointer are skipped. Instructions that could leak in
some other way are counted on the error stream.
"""
import re
import sys
from collections import Counter

MEMORY = re.compile(r"(?<![:\w])(-?[\w.$+\-]*\((%\w+)?(,%\w+)?(,\d)?\))")
NOT_COVERED = re.compile(r"rep|i?div|pdep|pext|.*gather|.*scatter|.*compress|.*expand|loop|jrcxz")


def hook(kind, load):
    """Code that mixes a value into a hash, and leaves registers, flags and red zone unchanged."""
    return f"""\
\tleaq -128(%rsp), %rsp
\tpushfq
\tpushq %rax
\t{load}, %rax
\txorq {kind}_hash(%rip), %rax
\timulq $0x5bd1e995, %rax, %rax
\trolq $29, %rax
\tmovq %rax, {kind}_hash(%rip)
\tincq {kind}_count(%rip)
\tpopq %rax
\tpopfq
\tleaq 128(%rsp), %rsp
"""


not_covered = Counter()
for number, line in enumerate(sys.stdin):
    words = line.split()
    if words[:1] == [".prefalign"]:  # unknown to the GNU assembler
        continue
    before = after = ""
    if line.startswith("\t") and words and words[0][0] not in ".#":
        operation = words[0]
        if NOT_COVERED.match(operation):
            not_covered[operation] += 1
        if operation.startswith("j") and not operation.startswith("jmp"):
            before = hook("jump", f"movq ${2 * number}")
            after = hook("jump", f"movq ${2 * number + 1}")
        elif len(words) > 1 and words[1].startswith("*%"):
            before = hook("jump", "movq " + words[1][1:])
        elif not operation.startswith(("lea", "nop")):
            for operand, base, index, _ in MEMORY.findall(line):
                if "{%k" in line:
                    not_covered["masked access"] += 1
                if base != "%rip" and (base != "%rsp" or index) and "mm" not in index:
                    before += hook("address", "leaq " + operand)
    sys.stdout.write(before + line + after)
print("not covered:", dict(not_covered), file=sys.stderr)
