# Soundness

The theorems of this note relate games defined in other notes to one another and to VCVio's experiments. Lean's kernel accepts them from its three standard axioms. Apart from general lemmas and examples, each states that programs, budgets or notions correspond, that two advantages are equal, that one is at most the other, or that a bound of a note holds for VCVio's adversaries.

* **The standard games** of the layer are VCVio's experiments wherever VCVio has one, for all of its adversaries over coins and an oracle.
* **The games of a note** are equal to a standard game, contain one, or have no counterpart. The page for the note says which, and under what conditions.
* **Not shown** is that VCVio's experiments are the right ones, or, but for parts of ML-DSA-65 in note 000001, that the schemes of the notes are those of VCVio. Running time is not compared.

## Claims

### Terms

| Word | Meaning |
| --- | --- |
| proved | A named theorem that Lean's kernel accepts from its three standard axioms. |
| tested | Run on some inputs. |
| by reading | Two definitions are set side by side, with no theorem. |
| trusted | A tool, library or text whose fault would void a claim. |

T1, T2, … number the [trusted items](#trusted-base). The [README](README.md#how-it-is-built) explains the layer, programs with dice and what it means for a game to contain another. Lean names lie in the namespace `Games`; [claims.txt](claims.txt) lists all claimed theorems by module.

### The layer

| Claim | Word | Rests on | Theorem |
| --- | --- | --- | --- |
| Programs with dice are VCVio's programs over its uniform coins (`unifSpec`) and an oracle, with the same laws and query bounds | proved | T1–T3 | `VCVio.toDice_bijective`, `VCVio.dice_toDice`, `VCVio.budgets_iff`, `VCVio.atMost_iff` |
| EUF-CMA, SUF-CMA and forgery from the key alone are VCVio's experiments, under its random oracle, any stateful oracle or a runtime that draws named laws | proved | T1–T4 | `VCVio.euf_eq`, `suf_eq`, `nma_eq`, `runs_rom`, `runs_stateful`, `runs_drawn` |
| IND-CCA and one-time IND-CPA of encryption are VCVio's experiments under its random oracle, and IND-CCA of a KEM under any stateful oracle | proved | T1–T3 | `VCVio.cca_rom`, `cpa_rom`, `cca_eq` |
| The games for a PRF, a hard relation, collisions, noisy learning, short solutions and SelfTargetMSIS are VCVio's | proved | T1–T3 | `VCVio.prfReal_eq`, `prfIdeal_eq`, `hardRelation_eq`, `collision_eq`, `lwe_eq`, `sis_eq`, `selfTarget_eq` |
| The [general lemmas](README.md#general-lemmas) on coins, many keys, hybrids, lazy sampling, rational laws and rational amplitudes | proved | T1, T2 | the files linked there |

### The notes

| Claim | Word | Rests on | Where |
| --- | --- | --- | --- |
| Each relation that a page states with a Lean name or file, under the conditions given there | proved | T1–T5; for ML-DSA, [bounded streams](#loop-bounds) | the pages in [the table of the README](README.md#what-is-related) |
| The classical forgery bounds of notes 000001, 000006, 000007, 000008 and 000012 that the pages name hold for VCVio's advantage | proved | T1–T5 and the theorems of these notes; for ML-DSA, [bounded streams](#loop-bounds) | `VCVio.N000001.mldsa_ends`, `VCVio.N000006.faest_bound`, `N000007.bound_ofVCVio`, `VCVio.N000008.pre_bound`, `VCVio.N000012.walks`, `ladders`, `stateless`, `ledger`, `wide` |
| The quantum models of notes 000001, 000006, 000007 and 000012 agree with that of note 000005, in the directions and at the costs on the pages | proved | T1, T2, T4, T5 | the sections on quantum programs of these pages |
| `advKem` and the clauses of `Moulin.won` in the machine part of note 000001, and the games of note 000009 against its paper | by reading | | [Machine.md](Games/N000001/Machine.md), [the page for note 000009](Games/N000009/README.md#the-two-games-of-the-note) |

## Chain

| From | To | Word |
| --- | --- | --- |
| The textbook definitions | VCVio's experiments | trusted (T3) |
| VCVio's experiments | The games of the layer | proved |
| The games of the layer | The games of a note | proved, where the page of the note says so |
| The games of a note | Its bounds, code and binaries | the subject of that note |

## Assumptions

The note assumes no hard problem. The hypotheses of a theorem, which the pages state, are conditions on schemes and adversaries. These recur:

* the adversary rolls fair dice, and the laws of keys, noise and oracle answers are laws that dice can draw;
* the answers of a random oracle lie in a finite type;
* no coin of the scheme stops the run, or the scheme is compared with the one that then returns a fixed value;
* where coins are fixed, the proof chooses them, so the adversary that results is non-uniform.

A bound that is restated keeps the assumptions that its note gives for it.

## Trusted base

* **T1, the kernel.** Lean 4.34.1 with `propext`, `Classical.choice` and `Quot.sound`, and the Mathlib definitions that the statements use, at the pinned commit. None of the proofs, including those imported from the notes, contains `sorry` or `native_decide`. The check replays in Lean's kernel the modules of this note and whatever they import from other notes, leaving out Mathlib and VCVio. Two other kernels, con-leche and nanoda, recheck each claimed theorem along with everything it depends on, including these libraries. They read the proofs through Lean's exporter, with [a few lines changed](../../tools/lean/README.md#other-kernels).
* **T2, the statements and translations.** A statement relates two games through maps between types of programs, which have to be read. [claims.lock](claims.lock) holds a hash of each statement and of the definitions under it, here and in the notes; the check fails if either changes.
* **T3, VCVio's definitions** at the pinned release: programs, their probabilities, query bounds, the random oracle and the experiments. The pin in [lake-manifest.json](lake-manifest.json) fixes their text, since the lock covers only their names.
* **T4, definitions for which VCVio has no counterpart.** The runtime that draws named laws (`VCVio.drawn`), signers with a state, the honest network, the two experiments of indifferentiability, and the quantum model of [note 000005](../000005-pq-voprf/).
* **T5, the build.** [build.py](build.py) chooses, for every module name, this folder or else the first folder of its world that has it, with the options that [worlds.toml](worlds.toml) gives. The compiled file of a deleted module stays in `.build`, where an import can still find it; a run that starts without this folder rules that out. The folder [names/](names/) gives common names to definitions of two notes.

One opaque constant, `String.Internal.append`, lies under a statement, in the message of a failed list access, and no value depends on it.

### Loop bounds

Programs are trees; running one is a recursion on the tree that counts no steps. In this note's definitions, [basis.txt](basis.txt) classes each recursion on a number, which is a number of outcomes, faces, coefficients, queries, trials or draws that the statement names. Recursions in the imported definitions are left to the lists of the notes that hold them; the check does not test that these lists class them all. Where a note shows that a bound on steps suffices, the theorem is checked in that note. Fuel occurs in the samplers of ML-DSA that read a bounded stream. Note 000001 lists SampleInBall in both parts (`Common.sampleInBall`; `OnLists.sampleInBall` with its loop `sibLoop`) and ExpandA in the machine part (`OnLists.rejNTTPoly`), and its pages on [the games](../000001-threshold-ml-dsa/lean/BOUNDS.md) and [the machine part](../000001-threshold-ml-dsa/machine/README.md#basis-of-the-theorems) treat the bounds. The `OnLists` samplers are defined in note 000007 and also lie under the statements on that note. The same is true of its bounds on ExpandS and on the number of signing attempts; its [list](../000007-verified-ml-dsa/lean/basis.txt) classes the lengths of the streams and the attempts as counts that belong to the algorithm. Whenever a scheme has bounded loops (as in notes 000007 and 000012 and the machine part of note 000001), both sides of a relation use that same scheme.

## Limitations

The [README](README.md#limits) lists what is outside the comparison. Three more points bear on how far a theorem can be read.

* **One direction.** That a game contains a standard one makes a bound on it a bound on the standard game. It says nothing about what the larger game adds, for example corruption or presignatures.
* **Solvers.** A restated bound has the note's reductions on its right side. Except where the page says so, they are not shown to be VCVio's adversaries.
* **Stored results.** The record of `full` hashes only files of this note. The records of `mutants` also hash the files imported from other notes, except those that only the worlds `n7-44`, `n7-87`, `m1-quorum-87`, `m1-chained-44` and `m1-chained-65` use. `quick` does not notice a change to one of those.

## Evidence that the statements have content

| Statement | Evidence | Word |
| --- | --- | --- |
| The forgery games tell schemes and adversaries apart | A replayed signature loses both games, a forger that does not ask for signatures plays the key-only game, and a scheme with a lax verifier separates strong from existential forgery ([Content.lean](Games/Layer/Content.lean)) | proved |
| Some translations lose nothing | The maps between programs are bijections for programs with dice, for the proofs on ideal draws in note 000001 and for notes 000009 and 000016 (`toDice_bijective`, `forger_bijective`, `N000001.up_bijective`, `VCVio.N000009.ofAlg_bijective`, `N000016.up_bijective`) | proved |
| Adversaries and schemes that a theorem asks for exist | `mldsa_exists`, `solvers_exist`, `prf_exists`, `walks_exist`, `ladders_exist`, `trials_exist` | proved |
| The conditions can be met | Schemes whose coins never stop the run (`sigma_total`, `ko_total`, `elgamal_total`, `rsa_total`), models of corruption that satisfy `Bears` (`bears`), and signers whose signatures verify (`verifies`, `mldsa_sound`) | proved |
| Conditions are needed | With coins in the evaluation the hybrid for the PRF game fails (`coins_matter`), UOV has keys that stop the signer (`uov_not_total`), the rational form of a quantum program is not unitary (`approx_not_unitary`) | proved |
| A changed definition or statement is noticed | Of [1,900 small changes](results/), a sample of those to this note's definitions and statements, 609 are ill-formed, 12 break a witness and 1,182 another proof. For 87 Lean meets a limit, and 10 pass, each [for a stated reason](survivors.txt) | tested |

A proof that breaks shows only that it used the old text. The changes are made in this note's files; changes to the imported definitions are left to the notes that hold them.

## Reading guide

1. [Oracle.lean](../000005-pq-voprf/lean/Sylvanite/Spec/Oracle.lean) of note 000005 for programs and the random oracle, then [Layer.lean](Games/Layer.lean), [Cca.lean](Games/Layer/Cca.lean), [Keyed.lean](Games/Layer/Keyed.lean) and [Lattice.lean](Games/Layer/Lattice.lean).
2. [Dice.lean](Games/Dice.lean), then the statements in [VCVio/Layer.lean](Games/VCVio/Layer.lean) and [VCVio/Dice.lean](Games/VCVio/Dice.lean) beside VCVio's own files.
3. Read a note's page, then the maps in its folder, and last the file under [VCVio/](Games/VCVio/) that bears its number. `python3 ../../tools/lean/check.py show NAME` lists the definitions under a statement.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists what each command needs.

| Command | What it does | Time and memory |
| --- | --- | --- |
| `./check.sh quick`, also without a level | checks that the stored records hold for the present files | seconds |
| `./check.sh one` | builds the libraries and the layer with its ties to VCVio | 12 minutes on 48 cores, starting with nothing compiled |
| `./check.sh full` | builds all worlds, fails on `sorry`, a further axiom, an unlisted recursion of this note or a changed statement, and replays the proofs in three kernels | roughly two hours on 48 cores, starting with nothing compiled; about 10 GB for one process, around 40 GB with `JOBS=24` |
| `./check.sh mutants` | makes the small changes and fails on one that nothing notices and that has no stated reason | a further half hour on 48 cores; 48 jobs do not fit into 96 GB |

The run stored in [check-full.txt](results/check-full.txt) reused compiled modules and took 17 minutes.
