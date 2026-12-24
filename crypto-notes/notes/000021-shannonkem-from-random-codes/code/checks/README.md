# The numerical steps of the proofs

The theorems of the paper are concrete, so their proofs end in inequalities between numbers. The programs here check these inequalities for the three parameter sets.

    ./run.sh

This needs only Python 3 and takes about a minute. The scripts also recompute the main constants, assumed costs and margins, and compare them with [printed.txt](printed.txt), which lists them as the paper prints them.

| Section of the paper | Script |
|:-|:-|
| Alekhnovich's exchange; The reduction | [reduction.py](reduction.py) |
| Every byte | [specification.py](specification.py) |
| Our implementation | [implementation.py](implementation.py) |
| Decryption failures | [failures.py](failures.py) |
| Circuit sizes | [circuits.py](circuits.py) |
| The faster search for the errors | [classical.py](classical.py), and a spot check of one lemma in [search.py](search.py) |
| Proof of the classical theorem | [classical.py](classical.py) |
| Tools for the quantum reductions; From an attacker to a distinguisher | [planting.py](planting.py) |
| The hash chain | [chain.py](chain.py) |
| The cost of answering queries in superposition | [lookup.py](lookup.py) |
| General quantum attackers | [forward.py](forward.py) |
| One hybrid step, from a longer code | [longer.py](longer.py) |
| Attackers that can be run backwards | [rewind.py](rewind.py) |
| Many ciphertexts (two sections) | [many.py](many.py) |

The classical theorem is checked in exact arithmetic, the failure bound with directed rounding, and the quantum theorems in ordinary floating point. The larger computations are repeated by a second program, called `second`, in the folder that has the script's name.

## The longer computations

The scripts read the saved outputs of the following programs, most of them in C or C++. The first lines of each say how to run it. The saved outputs are from x86-64: `failures/bound.cpp` builds only there, and the programs that use `long double` give other low digits on other processors.

- [failures/run.sh](failures/run.sh) computes the failure bound for each class of keys, which is the bulk of that proof.
- `first.c` in [longer](longer/), [rewind](rewind/) and [many](many/) searches for the parameters of the quantum solver and writes them to `choices.txt`. One need not trust the search, because each run of the checks has `second.py` test the conditions on these parameters and evaluate the bound again. In `many`, the file `cells.in` lists the six cases to evaluate: two theorems for each of the three parameter sets.
- [lookup/circuit.c](lookup/circuit.c) and [longer/host.cc](longer/host.cc) build circuits of the quantum solver, count their gates and layers, and test them on basis states.
- [implementation/events.c](implementation/events.c) bounds the probability that key generation has to leave its fast path.

## The parameter sets

[sets.py](sets.py) reads ShannonKEM-1, -3 and -5 from [sets](sets/), where they are called `level1`, `level3` and `level5`. The first line of a file `*.set` holds k, t<sub>A</sub>, t<sub>B</sub>, ℓ<sub>A</sub>, ℓ<sub>B</sub>, m, R and lg L. Each of the two levels of the message code then has a line of parameters, followed by the rows of its table C(n, x). The last three lines are the classes of keys in the failure bound, each written as B<sub>1</sub> − 2k − ℓ<sub>A</sub>t, 0, B<sub>2</sub>, B<sub>3</sub>.
