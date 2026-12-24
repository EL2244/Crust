# The model on bytes

These tests give the model an instruction as bytes and compare one step of [the machine that fetches from its memory](../../lean/Isa/Fetch.lean) with one step of a processor, or of another model driven by a small program, its *stepper* ([records](../../results/bytes.txt)). They cover decoder and meaning together, on the instructions that use only general registers, the four flags and the lower 128 bits of the vector registers (xmm0 to xmm15, v0 to v31). Wider instructions are covered in two steps by [the parts `decoder` and `more`](../README.md).

The *listed* encodings, in [x64.txt](x64.txt) and [a64.txt](a64.txt), are those of compiled code in notes 000001, 000002 and 000007. Each runs from 32 random and edge states. The *sweep* tries all legacy prefixes, REX bytes and opcodes, the fields of VEX and EVEX that select an instruction, and every value of bits 10 to 31 of an AArch64 word, with the other fields sampled. From what the decoders accept, 400,000 cases are drawn evenly over the *kinds* of instruction (mnemonic and shape of operands). Because the sample depends on the number of processes (`JOBS`), the counts vary slightly between machines.

The comparison covers registers, the flags the model defines, changed bytes and the next address, and the bytes touched when the other side reports them, as the stepper for s2n-bignum does. A case is not compared if the model raises an exception, the access leaves the 8 kB of data, or the target of a jump lies outside the address space. Each run on a processor or QEMU is followed by a control, in which the model reads an encoding with one bit changed. Runs on s2n-bignum's models have no control.

One run fails, as recorded. Our stepper for s2n-bignum gives no result for `vpternlog` with a table that ignores a source above xmm15, since it does not set that source.

## Running

`./run.sh WORK` builds the cases and runs them on this processor. `./run.sh WORK pack ARCH` writes an archive in which `./run.sh work cpu` needs neither Lean nor, if it was packed on that architecture, a compiler.

A stepper reads cases and prints results in the format of [front.h](step/front.h), or of [hol.ml](step/hol.ml) if it reports the bytes touched. `./run.sh WORK other ARCH NAME ABSENT COMMAND` compares them; ABSENT is the stepper's answer to an instruction that it lacks. WORK and DIR are absolute paths.

| Model | Build | ARCH NAME ABSENT COMMAND |
|---|---|---|
| QEMU | `x86_64-linux-gnu-gcc -O1 -static-pie -o WORK/cpu-x64 step/cpu-x64.c`<br>`aarch64-linux-gnu-gcc -O1 -static-pie -o WORK/cpu-a64 step/cpu-a64.c` | `x64 QEMU "fault 4" "qemu-x86_64 -cpu max WORK/cpu-x64"`<br>`a64 QEMU "fault 4" "qemu-aarch64 -cpu max,sve=off,sme=off,pauth=off WORK/cpu-a64"` |
| s2n-bignum | `step/build-hol.sh DIR` | `./run.sh WORK hol x64 DIR hol a64 DIR` runs a part of the cases |

[build-hol.sh](step/build-hol.sh) pins the commits; [REQUIREMENTS.md](../../REQUIREMENTS.md) lists the packages. The stepper for AArch64 processors needs pages of 4 kB. The decoder reads `rdvl` for vectors of 128 bits, so it is left out on processors with longer ones.
