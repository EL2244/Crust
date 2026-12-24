# The Lean proofs

The papers are formalized in Lean 4 with Mathlib. Each paper keeps its proofs in a separate `lean` folder. A README in that folder says what is proved, how the paper's numbered statements map to Lean names, and what is assumed or left out. This folder holds the checker and the libraries that several papers use.

| Folder | Contents |
|:-|:-|
| [shared](shared/Shared) | Standard definitions and textbook theorems that Mathlib lacks: machines and circuits, cryptography, quantum computing, proof systems, algebra, codes and finite probability |
| [common](common), [block-ciphers](block-ciphers) | Constructions and lemmas that several papers on encryption share |
| [bridges](bridges) | Translations from the working definitions of those proofs to the standard ones |

`common` holds the working model in which note 000018 and the papers built on it carry out their long proofs, so some lemmas occur both there and in `shared`. No statement imports `common`.

## What you have to trust

Each result is a named proposition in a paper's `Statements`. Given Lean's kernel and Mathlib, it is enough to read that proposition and the definitions that it uses. These are in the modules that the paper's `project.json` lists as trusted, and in `shared`. Statements may also import trusted modules of `block-ciphers` or of another paper. Two of the shared definitions come up most often, and both are proved equivalent to Mathlib's:

- A [`Law`](shared/Shared/Probability/Definitions.lean) is a probability distribution with finite support ([comparison](shared/Shared/Probability/PMF.lean)).
- [`PolyTime`](shared/Shared/Complexity/Definitions/PolyTime.lean) means polynomial time on a Turing machine ([comparison](shared/Shared/Complexity/Machines/StackEquivalence.lean)).

No axioms are used besides Lean's usual three. A hardness assumption enters as a hypothesis of the statement. In the papers that use a deep published theorem without proving it again, that theorem enters the same way, and the READMEs of those papers name it. Heuristic estimates and measurements are not formalized.

### How the shared models are to be read

The folder [Sanity](shared/Shared/Sanity) tests the shared definitions: known objects satisfy them, other known objects fail them, and degenerate cases have stated values. The conventions below change what a statement means, and each is linked to a theorem that shows it or tests the definition.

**Machines and classes**

- A machine reads [codes](shared/Shared/Complexity/Definitions/Encoding.lean). Numbers are in unary unless wrapped in `Binary` ([`polyTime_unary_binary`](shared/Shared/Sanity/MachineTime.lean)), and a function on a finite type is its table, so a string `Fin n → Bool` takes about `n ^ 2` bits ([`codeLength_table`, `codeLength_vector`](shared/Shared/Sanity/MachineModel.lean)).
- [`Coded`](shared/Shared/Complexity/Definitions/Encoding.lean) asks only that a code be injective, so a code can hide work ([`exists_coded_polyDecidable`](shared/Shared/Sanity/MachineTime.lean)), and the instances that a paper defines are part of its statements. A subtype as input is a promise ([`polyDecidable_of_promise`](shared/Shared/Sanity/MachineTime.lean)).
- The length of an argument counts in a machine's time and is known to it, while the length of a result has to be computed ([`polyTime_length_of_argument`, `polyTime_length_of_result`](shared/Shared/Sanity/MachineTime.lean)).
- Polynomial time agrees with that of Mathlib's stack machines on the same codes ([`polyTime_iff_tm2_dependent`](shared/Shared/Sanity/MachineTime.lean)). Exact time and space refer to the multitape [`TuringMachine`](shared/Shared/Complexity/Definitions/TuringMachine.lean), and [`NTIME T`](shared/Shared/Complexity/Definitions/Classes.lean) is meant for time-constructible `T`: for other bounds it can hold undecidable languages ([`NTIME_needs_constructible`](shared/Shared/Sanity/ClassesTime.lean)).
- A [word RAM](shared/Shared/Complexity/Definitions/WordRAM.lean) multiplies, divides and shifts in one step ([`op_toNat`](shared/Shared/Sanity/WordRAMWords.lean)). A freely chosen word length is advice ([`word_length_is_advice`](shared/Shared/Sanity/WordRAMWords.lean)), so a [`Machine`](shared/Shared/Complexity/Definitions/WordMachine.lean) takes it from the length and the largest entry of the input.
- [`UsesSpace`](shared/Shared/Complexity/Definitions/WordRAM.lean) measures the largest address that ever holds a nonzero word, and leaves out registers, input and output ([`space_can_exceed_time`, `usesSpace_zero`](shared/Shared/Sanity/WordRAMCosts.lean)).

**Circuits**

- The size of a [circuit](shared/Shared/Complexity/Definitions/Circuit.lean) is its number of gates. Inputs, constants and outputs are free ([`inSize_zero_iff`, `shared_gate_counts_once`, `inSize_parity_iff`](shared/Shared/Sanity/CircuitSize.lean)).
- A [`Bits`](shared/Shared/Complexity/Definitions/Bits.lean) instance is part of a statement. An instance that drops information can make different laws indistinguishable, and one that lists `f x` makes `f` free; a function is a table, not an oracle ([`indist_of_empty_encoding`, `free_from_rich_encoding`, `lookup_cost`](shared/Shared/Sanity/CircuitEncodings.lean)).
- [Circuit classes](shared/Shared/Complexity/Definitions/CircuitClasses.lean) ask for their bounds at all large lengths. Outside `SIZE s` means hard at infinitely many lengths, and outside `io (SIZE s)` at all large lengths ([`mem_io_SIZE_iff`](shared/Shared/Sanity/CircuitClasses.lean)).

**Security**

- Unless a statement says otherwise, [attackers](shared/Shared/Cryptography/Definitions/Attackers.lean) are circuits, whose size is a function of `n`, and honest parties are machines without advice.
- Security can hold merely because an input of superpolynomial length is too long to be read ([`indistinguishable_long_shares`](shared/Shared/Sanity/AttackerCircuits.lean)), and encryption at a fixed polynomial size exists unconditionally ([`encryptionExists_atSize_pow`](shared/Shared/Sanity/EncryptionChosenPlaintext.lean)).
- The [levels](shared/Shared/Cryptography/Definitions/Levels.lean) `Polynomially` and `Subexponentially` do not fix the scale of `n`. In a statement of existence, a bound such as `n` or `√n` on the number of messages adds nothing ([`keyAgreementIn_of_root`](shared/Shared/Sanity/KeyAgreement.lean)).
- A particular polynomial bound therefore has a meaning for a named construction, or where `n` is tied to the assumption. Encryption secure at size 2ⁿ exists exactly if subexponentially secure encryption does ([`encryptionExists_atSize_two_pow_iff`](shared/Shared/Sanity/EncryptionChosenPlaintext.lean)).
- [`InfinitelyOften`](shared/Shared/Cryptography/Definitions/Levels.lean) means that a claim holds along one infinite set of lengths, and two such claims need not hold together ([`infinitelyOften_iff_subsequence`, `infinitelyOften_even_odd`](shared/Shared/Sanity/AttackerLevels.lean)).
- [`Samplable` and `PPT`](shared/Shared/Cryptography/Definitions/Algorithms.lean) are exact and use fair coins, so a uniform residue modulo an odd prime, or a uniform permutation of three or more points, cannot be drawn exactly ([`card_eq_two_pow_of_samplable_unif`](shared/Shared/Sanity/AttackerMachines.lean)). [`QSamplable`](shared/Shared/Quantum/Definitions/Efficient.lean) with the standard gates cannot draw a uniform residue modulo 3 either ([`not_qSamplable_unif_three`](shared/Shared/Sanity/QuantumAmplitudes.lean)).
- An attacker has to write an element of its output type. If it cannot, hardness is empty ([`uniformlyOneWay_of_not_polyTime`](shared/Shared/Sanity/AttackerMachines.lean), [`qUnpredictable_of_long_answer`](shared/Shared/Sanity/QuantumCircuitSize.lean)).
- [`EncryptionExists`](shared/Shared/Cryptography/Definitions/Encryption.lean) and [`KeyAgreementIn`](shared/Shared/Cryptography/Definitions/KeyAgreement.lean) concern one bit. `Correct` and `Hides` fix the message before the key, so for long messages `Hides` is weaker than `CPA`, and `Correct` says nothing about a message chosen for the key ([`marked_hides`, `marked_not_cpa`, `spoiled_correct`, `spoiled_fails`](shared/Shared/Sanity/EncryptionChosenPlaintext.lean)).
- [`PRF`, `Pseudorandom` and `CollisionResistant`](shared/Shared/Cryptography/Definitions/Pseudorandomness.lean) say nothing about key length, stretch, compression or efficiency, so a statement bounds these itself ([`prf_table`](shared/Shared/Sanity/PrimitiveFunctions.lean)).
- A search problem such as [`SearchHard`](shared/Shared/Cryptography/Definitions/NoisyEquations.lean) asks for the planted secret, and is hard for every size when the sample says too little about it ([`lpn_search_few_equations`](shared/Shared/Sanity/PrimitiveNoisyEquations.lean)).

**Oracles**

- A [`QueryAlg`](shared/Shared/Cryptography/Definitions/Queries.lean) is a decision tree, so computation is free ([`hasQueries_iff_hasDecisionTree`](shared/Shared/Sanity/IdealQueries.lean)). `AtMost` and `CostsAtMost` are worst-case bounds, a repeated query counts again, and there is no limit on queries of cost 0 ([`repeatQuery_atMost_iff`, `costsAtMost_zero`](shared/Shared/Sanity/IdealQueries.lean)).
- Ideal oracles are uniform laws on finite sets ([`toPMF_randomOracle`](shared/Shared/Sanity/IdealOracles.lean)). The eavesdropper on an [`OracleProtocol`](shared/Shared/Cryptography/Definitions/OracleProtocols.lean) has no advice about the oracle, and the parties' `Budget` counts only distinct queries ([`sameQuery_hidden`, `asking_budget`](shared/Shared/Sanity/KeyAgreementWithOracle.lean)).
- In [`Indifferentiable`](shared/Shared/Cryptography/Definitions/Indifferentiability.lean) the simulator may depend on `q`, and its queries are bounded but not its time. The notion says more than statistical closeness of the construction to the ideal function only if the simulator cannot read all of that function ([`indifferentiable_of_close`](shared/Shared/Sanity/IdealIndifferentiability.lean)).

**Quantum computation**

- The size of a [circuit](shared/Shared/Quantum/Definitions/Circuits.lean) counts gates and ancillas. A gate is any matrix and costs 1, so statements need gates that are unitary ([`gates_need_not_be_unitary`](shared/Shared/Sanity/QuantumCircuits.lean)) and fixed before the input length ([`one_large_gate_computes_anything`](shared/Shared/Sanity/QuantumCircuitSize.lean)).
- An oracle gate comes without control ([`prob_phase`](shared/Shared/Sanity/QuantumCircuits.lean)) or inverse unless these are supplied. The gates of `toffoliHadamard` are real, so their circuits cannot tell a state from its complex conjugate ([`toffoliHadamard_misses_conjugation`](shared/Shared/Sanity/QuantumAmplitudes.lean)).
- A [`QueryAlgorithm`](shared/Shared/Quantum/Definitions/Queries.lean) has free unitaries and workspace, so a count of queries says nothing of time or memory ([`parity_needs_half`](shared/Shared/Sanity/QuantumQueryDegrees.lean) is a known bound in the model).
- [`PostQuantumCCA`](shared/Shared/Quantum/Definitions/PublicKey.lean) has classical decryption queries ([`question_is_measured`](shared/Shared/Sanity/QuantumSecurityGames.lean)).

**Proof systems**

- [Resolution](shared/Shared/ProofSystems/Resolution.lean) allows weakening, which does not change size or width ([`resolution_iff_plain`](shared/Shared/Sanity/ProofSystemsResolution.lean)). [Resolution over parities](shared/Shared/ProofSystems/ParityResolution.lean) has the semantic rule. Compared with Itsykson and Sokolov's rules of resolution and weakening, that rule saves at most a factor of four in size ([`resLin_of_parity`](shared/Shared/Sanity/ProofSystemsResolution.lean)).
- [Cutting planes](shared/Shared/ProofSystems/CuttingPlanes.lean) and [Lovász–Schrijver](shared/Shared/ProofSystems/LovaszSchrijver.lean) proofs are measured in lines, and [sums of squares](shared/Shared/ProofSystems/Algebraic.lean) in monomials. These measures ignore the size of coefficients and, in a sum of squares, the multipliers of the Boolean axioms ([`contradiction_of_pos`, `sumOfSquares_example`](shared/Shared/Sanity/ProofSystemsPolynomials.lean)).
- For Frege systems, [`depth` and `alternations`](shared/Shared/ProofSystems/FregeDepth.lean) can differ by any amount on a formula. A lower bound on size for all systems at depth `d + 2` gives one for `d` alternations, up to a square ([`depth_gap`, `depth_simulates_alternations`](shared/Shared/Sanity/ProofSystemsFrege.lean)).

**Probability and algebra**

- The probabilities of a [`Law`](shared/Shared/Probability/Definitions.lean) are arbitrary reals, and a law need not be a function of finitely many fair coins ([`coin_injOn`, `law_ne_coin_third`](shared/Shared/Sanity/ProbabilityLaws.lean)). Conditioning on an impossible event returns the law unchanged ([`cond_null`](shared/Shared/Sanity/ProbabilityLaws.lean)).
- [Entropies](shared/Shared/Probability/Entropy/Definitions.lean) are in bits and `klDiv` in nats. `klDiv` and `chiSq` have their usual values only if the first support lies in the second ([`divergences_without_inclusion`](shared/Shared/Sanity/ProbabilityEntropy.lean)). The width of a [Gaussian](shared/Shared/Probability/Gaussian/Definitions.lean) is Regev's parameter divided by √(2π) ([`gaussianWeight_regev`](shared/Shared/Sanity/ProbabilityGaussians.lean)).
- A code with fewer than two words meets [`DistanceAtLeast`](shared/Shared/Algebra/Codes/Defs.lean) for every distance ([`minDist_eq_top_iff`, `zero_code`](shared/Shared/Sanity/AlgebraCodes.lean)), and [`HasDegreeLE`](shared/Shared/Algebra/MvPolynomial/Defs.lean) bounds the degree of a function, not of a formula ([`degree_of_function`](shared/Shared/Sanity/AlgebraCodes.lean)).
- Some definitions in Mathlib's namespaces are our own additions, such as [`SimpleGraph.IsPlanar`](shared/Shared/Algebra/Graphs/PlanarDefs.lean) ([`isPlanar_top_iff`](shared/Shared/Sanity/AlgebraGraphs.lean)) and [`Matrix.opNorm`](shared/Shared/LinearAlgebra/Definitions/Spectral.lean) ([`norms_example`](shared/Shared/Sanity/AlgebraMatrices.lean)).

## Checking a paper

You need Linux, Python 3.9 or later, git, curl, and [elan](https://github.com/leanprover/elan), which installs the Lean version named in `lean-toolchain`. Fetch Mathlib at this commit with its compiled modules:

    git clone https://github.com/leanprover-community/mathlib4
    cd mathlib4
    git checkout d13f23b723b8a846827a245b89c10fc7d3f11612
    lake exe cache get

Then run the following in the present folder, giving the name of the paper's folder without its number:

    MATHLIB=/path/to/mathlib4 python3 check.py two-relators-undecidable

The script

1. compiles the paper's proofs and everything of ours that they import, none of which may contain `sorry`, an axiom or compiled evaluation;
2. compiles its definitions and statements again in an empty folder, with all of ours that they import;
3. replays in Lean's kernel, on top of Mathlib, every declaration of ours that the theorems depend on and all other theorems of the paper, and checks that each theorem proves its own named statement from `propext`, `Classical.choice` and `Quot.sound` alone;
4. checks that every proposition in the statement files is proved or occurs under one that is, that no statement rests on an opaque constant, or on a macro outside the tactic modules that `shared` lists, and that `project.json` lists under `read` each notation, and each definition or alias that hides a name or an instance of Mathlib;
5. plants a wrong proof, a theorem restated as `True` and an ill-typed definition, all of which must be rejected.

It prints `PASS` for each theorem. It prints `PROOF-ONLY` for a lemma whose statement stands beside its proof, with the number of declarations under that statement that are not in trusted modules. It exits with status 0 only if everything passed. `build.py` takes the same argument and only compiles.

Run on a library, as in `python3 check.py shared`, the script compiles all modules and replays all theorems, among them the comparisons with Mathlib and the tests in `Sanity`. `python3 selftest.py` plants 61 faults in a small paper, one at a time, and expects the checker to refuse every one.

Compiling a Lean file runs the tactics and commands that it defines. The script allows these only in the modules that `project.json` lists under `programs`, searches them for access to files and processes, and fails if Lean, Mathlib or the sources change during the check. Such a search cannot be complete, so check in a sandbox any sources that you have not read. The replay reads the files that Lean compiled and runs Lean's own kernel. It refuses the forged terms of `selftest.py`, but the stronger defence against a hostile proof is an export read by [other kernels](../../../tools/lean/README.md#other-kernels).

`JOBS=n` sets the number of processes, which is 4 by default. They share about 7 GB of memory for Mathlib, and each needs 1 to 5 GB more. Loading Mathlib costs 10 to 20 seconds for each file, so a typical paper and its share of the libraries take about an hour of processor time, and the largest take many hours. An interrupted build resumes where it stopped. With `JOBS=8` a replay takes up to 9 GB, except for note 000025 (16 GB), notes 000021 and 000024 (24 GB) and the two large groups of note 000088 (31 GB each). `check.py NAME GROUP` checks one group of `project.json` at a time.

For `lake build` and for reading the proofs in an editor, the folder above has a [lakefile](../lakefile.toml) with one library for each paper, and each paper's `lean` folder has a short one that refers to it. Run `lake exe cache get` once in the folder above, which fetches Mathlib with its compiled modules. Then `lake build` builds all libraries in the folder above, and `lake build NAME` builds one of them from either place.
