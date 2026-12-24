# Public-key encryption from three XORs and an AND gate, in Lean

If Goldreich's function with the predicate x₁ + x₂ + x₃ + x₄x₅ is one-way, then there is public-key encryption secure against chosen-ciphertext attacks. If it is subexponentially hard to invert, then there is also indistinguishability obfuscation. If it resists quantum circuits, then there are schemes that resist them too, with classical decryption queries.

    def MainTheorem : Prop := ∀ d, 0 < d → GivesPublicKeys (HardToInvert triSumAnd (outputs d))
    theorem main_theorem : MainTheorem

The proofs are in Lean 4.34.1 with Mathlib, and are complete down to the running times of the algorithms. They assume no result from the literature, and use no axioms but Lean's standard three. Paths below are under `ThreeXors/`.

## What is proved

**To trust the main theorem,** read `Paper/Definitions.lean` and `Paper/Statements.lean`, which have 84 lines between them. Circuits, Turing machines, probability, one-wayness and the chosen-ciphertext game are those of the shared library. As in the paper, messages have one bit, and the positions of an output may repeat. The step to longer messages is cited there and is not formalized. For distinct positions, see `from_one_wayness` in [`pke-from-noisy-3xor`](../../000029-pke-from-noisy-3xor/lean).

| Paper | Stated in | Theorem |
|:-|:-|:-|
| Main theorem (10.2) | `Paper/Statements` | `Paper.main_theorem` |
| Theorem 1.1, for any balanced predicate and any exponent above 1 | `Paper/Statements` | `Paper.for_any_predicate` |
| Theorems 11.1 to 11.3, with Remark 15.16 | `Paper/StatementsInFull` | `Paper.theorems_in_full` |
| Theorem 1.1 against quantum circuits | `Paper/QuantumStatements` | `Paper.quantum_theorem` |
| Corollary 30.4 and Proposition 30.12 | `Paper/QuantumStatements` | `Paper.quantum_theorems_in_full` |
| Theorem 29.11 and Proposition 29.12: one construction for every hard problem | `Paper/General/Statements` | `Paper.general_construction` |
| Section 29.6: the function's only role is to give the hypothesis of that construction | `Paper/General/Statements` | `Paper.same_schemes_for_every_function`, `one_wayness_gives_hypothesis`, `local_generators_give_hypothesis`, `halves_meet` |
| Propositions 18.25 and 18.26, Theorem 18.27 and Lemma 29.13: ways to make pads | `Paper/General/PadStatements` | `Paper.forms_give_pads`, `identity_gives_pads`, `decomposition_gives_pads`, `matrix_gives_pads` |
| Theorems 17.2 and 17.4, and Proposition 29.14: local generators give pads | `Paper/General/PadStatements` | `Paper.generators_give_matrix`, `decompositions_exist`, `generators_give_pads` |
| Section 2: pads and labels give a three-line scheme | `KinderWorld/Statements` | `KinderWorld.independent_noise`, `scheme_works`, `pads_and_labels_give_encryption` |
| Section 3: the function gives the labels of Section 2 | `KinderWorld/Statements` | `KinderWorld.goldreich_gives_labels` |

Section 2 takes the definition of its scheme from the project [`pke-from-lpn-beyond-alekhnovich`](../../000053-pke-from-lpn-beyond-alekhnovich/lean). `Paper/Sanity`, `Paper/QuantumSanity` and `Paper/OtherAssumptions` test the statements, as do `Sanity`, `TreeSanity` and `PadSanity` in `Paper/General`, and `Sanity` in `KinderWorld`. For example, guessing does not invert the function, Gaussian elimination does once the AND gate is removed, the conclusion implies one-way functions, the quantum attackers can mount every classical attack, and the assumptions of Theorem 11.3 follow from one-wayness (`Paper.one_wayness_gives_other_assumptions`, a form of Corollaries 15.5(a) and 16.7). Against quantum circuits, this is proved for the generators (`Paper.quantum_one_wayness_gives_generators`) but not for the hint problem.

## Why it is true

**Start with `KinderWorld.lean`.** It has the whole idea, a circuit garbled inside a sum of random products, and can be read in one sitting. It assumes pads and labels. The labels of Section 3 are built in `ThreeObjects/HintProblem/LabelsFromNeighboringPositions.lean`, and the pads of Section 4 in `Pads.lean`.

The real proof is about a hundred thousand lines long. `InFull.lean` puts it together for Theorems 11.1 to 11.3, and so for the main theorem. `MainTheorem.lean` does so again for the main theorem alone, and is easier to follow. Each file below is short, states the steps of one part, and has their proofs in a folder beside it.

| File | What it shows |
|:-|:-|
| `ThinTables` | Thin codes have small dimension, and a product is blind to the intersection of two windows. |
| `ThreeObjects` | The function gives a lookup matrix, a shallow weak pseudorandom function and a hard hint problem. |
| `Pads` | A lookup matrix gives pads. |
| `IndependentFactors` | Garbling proves the two claims. |
| `Compression` | A truth table is a majority of thin tables, and noise hides how they were computed. |
| `PublicKeys` | Compression and a generator give encryption and obfuscation (`exists_encryption_of_compression` and `obfuscation_of_compression_scheme`, for any efficient compression scheme). The paper cites most of this from note 000033. |
| `GeneralTheorem` | So a local generator and a hard hint problem give public keys. |
| `ExplicitGeneralTheorem` | The same with the paper's own tree, for every setting at once. The theorems of `Paper/General` rest on it. |
| `PuncturedKeys` | The scheme has the one indistinguishability to which `PostQuantum` reduces the chosen-ciphertext game. |
| `PostQuantum` | The answers of a quantum attacker can be fixed and offered to classical circuits as extra gates. |

Some of these steps restate lemmas that the proof applies further down, where they are combined with the choice of constants and the bounds on running time. The comments in the folders refer to the paper's results by number, so a search for `Lemma 16.4`, say, finds its counterpart.

The proof uses working definitions of its own, in which every input is one string of bits. They sit in the top-level files and folders named `Definitions` and `Statements`. The working machine takes its programs and its steps from Mathlib's stack machine `Turing.TM2`. `Paper/Translation` and the library [`bridges`](../../000017-index-of-encryption-and-complexity-notes/lean/bridges) carry the working definitions over to those above, so a reader can skip them.

The paper says that its classical proof works, by inspection, for attackers with extra gates. Here a command, defined in [`Lift.lean`](ThreeXors/Quantum/ExtraGates/Lift.lean) and called in [`Lifted.lean`](ThreeXors/PostQuantum/ExtraGates/Lifted.lean), copies that proof with the gates as a parameter, in the form of `PuncturedKeys`. `check.py` replays the copies in the kernel, so the command does not have to be trusted.

## Where the Lean and the paper differ

- The plan is the same, but the constants differ, and the lemmas are variants of the written ones. The paper's appendix lists the differences. In particular the lower bound on the size of the keys, which is about the written constants, is not formalized.
- The theorems say that schemes exist, and do not describe them. The general construction does say that one family of schemes, correct without any assumption, serves every hard problem, and that for Goldreich's function the setting to use (Definition 29.3) depends on the locality and the number of outputs but not on the predicate. The schemes multiply random codewords and never evaluate the function. This is a property of the construction inside the proof, and no statement about the maps can express it. The family has a machine for each map, and its encryption reaches 2^m − 2 bits of security where the paper has 2^m.
- The conditions for pads have 256 where the paper has 34. Theorem 17.4 has the exponent 3/10 in place of 1/5.
- The quantum theorem is proved for quantum circuits, with classical advice or a pure state as advice, and not for the abstract classes of Theorem 30.3. Its schemes may depend on the set of gates, the kind of advice and the probability of inverting. A size counts gates, queries and ancillas together, where the paper bounds each. On the other hand, the set of gates may be infinite, and the probability may be any constant below 1/2.
- In Theorems 11.3 and 17.2 and Proposition 29.14 an index map writes positions in binary, where the paper has indicator bits.
- Section 2 assumes its pads and labels, as in the paper, and a little less about their samplers. `KinderWorld/Consistent` derives both assumptions from LPN. The labels that Goldreich's function gives are drawn from a distribution that comes from the minimax theorem, with no sampler, and are lengthened by a generator that the conclusion of the main theorem implies.

The folders `AnyPredicate` and `StandardLpn` hold steps of the proofs of other notes, and no result of this one, though the proofs here import a few files of `AnyPredicate`. The few `alias` lines in the project are also there for other notes.

## Words in the technical files

The comments use the paper's words, but some names in the code do not.

| In the code | In the paper |
|:-|:-|
| level L, `lv L` | size 2^L and advantage 2^-L |
| `law`; `≈[s, ε]` | distribution; indistinguishable by size s with advantage ε |
| computed, or a leading `U` | computable in polynomial time |
| a final `St` | an intermediate result, or its proof |
| (Matrix); (Function) | a pseudorandom lookup matrix; (Shallow) |
| text; word; mark | encoding; thin input table; argument of the noise |
| block; block system; chart | noise; noise system; noise specification |
| lane; plane; leg | noise factor; noise product; main cofactor |
| `CutLaw`; `Helped` | generator family; generalized weak pseudorandom function |
| debt; ledger; letter | unknown term; a setting with a naming; aggregate |
| floor; player | segment of the tree; factor of a product |
| `Bin`; `Tg` | category; bin |
| tower | layers of quadratic polynomials |
| `Lock` | hard planted distribution |
| the namespaces `AnyPredicate`; `NoisyPredicate` | balanced predicates; arbitrary predicates, with or without noise |

To check these proofs, run `python3 check.py pke-from-three-xors` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
