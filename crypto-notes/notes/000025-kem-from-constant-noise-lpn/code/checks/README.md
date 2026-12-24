# The numerical steps of the proofs

The proofs end in finite sums and recurrences, which these programs evaluate. They take the lemmas of the paper, and its counts of bit operations, as given. The arithmetic is floating point, without intervals, except where the table says that it is exact.

    sh all.sh

This runs everything and compares the results with those stored in `out/`. It needs a C compiler and Python 3 with numpy and scipy, and takes about two minutes of processor time.

| Program | What it evaluates |
|-|-|
| `simulation_constants.py` | The bad events, the cost of a run of the simulation, and the costs of the two solvers in the security theorem |
| `lpn_constants.py` | The thresholds, the probability of success and the cost in the reduction from LPN |
| `sd_constants.py` | The same for the reduction from syndrome decoding, at each of the 20,736 steps of its hybrid argument |
| `compress_bound.c` | The length of a compressed matrix, and the statistical distance of its noise from independent noise |
| `failure_mean.py` | The bound on decryption failures. It also checks exactly that the decoder's rule is monotone, and counts the candidates |

Three more files belong with the specification.

| File | What it is |
|-|-|
| `compress.tree` | The tree that defines the compression. The paper gives its SHA-256 digest, which is also in `out/compress_tree.sha256`. `all.sh` checks the file against the digest and against the copies in the Rust crate and in the Lean definitions |
| `compress_tree.c` | The program that generates the tree |
| `reference_encaps.c` | Key generation and encapsulation in plain C. It shares no code with the [Rust crate](../implementation) and prints the same test vector. It has no decoder and is not constant-time |
