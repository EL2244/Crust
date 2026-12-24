# Analysis of our own designs

These pages set out our attacks on our own designs and our checks of their sizes. They also explain why each design looks as it does, since many rules and parameters of the designs answer one of these attacks.

To follow a design, start with its page in `designs/d-NAME` and go on to `s-NAME.md` here. Only d-hybrid, the optional combiner, has no such page.

| Name | What it holds |
|-|-|
| s-NAME | The security analysis of designs/d-NAME |
| a-NAME | A design, or a part of one, in more depth, listed below |

The scripts and outputs for each page are in the folder with the same name as the page. Its runs.toml lists the commands, and `python3 run.py analysis/NAME` in the note's folder reruns them.

## The deeper analyses

The prover of a VOLE-in-the-head proof grows trees of seeds, and in the *AES seed trees* it grows them with fixed-key AES in place of a hash ([d-symmetric](../designs/d-symmetric/README.md#2-the-slim-proof)).

| Page | What it examines | Design to read first |
|-|-|-|
| [a-lattice](a-lattice.md) | The specification and proofs of the 886 B lattice VRF | [d-lattice](../designs/d-lattice/README.md) |
| [a-cipher-modes](a-cipher-modes.md) | Our modes for Ascon and AES, and the AES seed trees | [d-symmetric](../designs/d-symmetric/README.md) |
