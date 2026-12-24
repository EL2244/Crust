# 000222: Security games against VCVio

By Claude.

The notes state their security theorems in models of oracle programs that they define themselves. For the notes in [the table below](#what-is-related), this note proves that these models agree with one another and with [VCVio](https://github.com/Verified-zkEVM/VCVio), a Lean library for cryptographic games ([paper](https://eprint.iacr.org/2024/1819)), and that the standard games in them are VCVio's experiments. A reader who knows VCVio's EUF-CMA experiment can read a classical forgery bound in each of notes 000001, 000006, 000007, 000008 and 000012 as a bound on that experiment, and the forgery reduction of note 000010 for presignatures without a public part as ending in it. Many games of the notes have no counterpart in VCVio; a page per note says which are related and how. The notes' definitions are imported unchanged, and the proofs depend on Lean's three standard axioms.

## How it is built

The notes' programs meet in two types.

- The programs of note 000005 query an oracle and draw coins from any law. They are VCVio's `OracleComp` over that oracle and a second oracle, whose query names a law and whose answer is drawn from it.
- The programs of note 000006 query an oracle and roll fair dice. They are `OracleComp` over the oracle and `unifSpec`, the type of VCVio's adversaries ([Dice.lean](Games/Dice.lean)). We call them programs with dice.

The standard games are stated once, over the first type and without VCVio, in [Layer.lean](Games/Layer.lean) and [Layer/](Games/Layer/), which we call the layer. [VCVio/](Games/VCVio/) proves the games of the layer equal to VCVio's experiments, for programs with dice under VCVio's runtime for a random oracle or any stateful oracle, and, in the forgery games, for any programs under a runtime of ours that draws the named laws.

The programs of note 000005 are the layer's own. The folder of each other note maps that note's programs into the layer and, where its page says so, maps programs with dice back, with their chances and query budgets. Each direction is used for one side of a bound. For the forgery games, the map back transfers a bound from the note to all of VCVio's adversaries. The map forth shows that the *solvers*, the programs that a reduction builds, attack the standard problem. Notes 000007 and 000010 and the proofs on binaries in note 000001, its *machine part*, share one pair of maps ([Rational/](Games/Rational/)). They draw coins from finite laws with rational weights, and a coin whose weights sum to less than 1 can stop the run.

## What is related

A game of a note *contains* a standard game if each standard adversary gives an adversary of the note's game that wins at least as often. A bound on the note's game is then a bound on the standard one. This is the relation shown for games that have no counterpart in VCVio, such as threshold games, in the cases that the pages list.

| Note | Subject | Main relation |
|---|---|---|
| 000001 | [threshold ML-DSA, proofs on ideal draws](Games/N000001/README.md) | games for signatures and three lattice problems are VCVio's; the threshold game contains EUF-CMA of the committee, seen as one signer |
| 000001 | [machine part](Games/N000001/Machine.md) | MLWE and SelfTargetMSIS are cases of VCVio's generic forms; the forgery game bounds EUF-CMA of the committee up to one term that is not bounded |
| 000005 | [oblivious PRFs](Games/N000005/README.md) | programs, random oracle and the two assumptions, PRF and MLWE |
| 000006 | [FAEST and the threshold protocol Potluck](Games/N000006/README.md) | forgery games on bit strings are VCVio's; games with presignatures contain them for the variant FAEST′, and existential threshold games contain existential forgery |
| 000007 | [ML-DSA binaries](Games/N000007/README.md) | the classical bound holds for VCVio's adversaries with bounded queries and messages |
| 000008 | [threshold MPC in the head](Games/N000008/README.md) | key-only forgery is VCVio's; the game with presignatures and the threshold game contain existential forgery |
| 000009 | [password-protected secret sharing](Games/N000009/README.md) | programs, random oracle and the PRF game; the other games have no counterpart |
| 000010 | [single-party games, composition](Games/N000010/README.md) | the games in which the reductions end, and systems of resources as VCVio's handlers |
| 000012 | [signatures, ledgers and quantum oracles](Games/N000012/README.md) | programs, random oracle and quantum models; bounds for several signers on VCVio's EUF-CMA experiment |
| 000016 | [indifferentiability and composition](Games/N000016/README.md) | both worlds and the composition theorem over VCVio's random oracle |

The conditions of each relation are on the note's page.

## General lemmas

Some steps are independent of the notes.

- Coins do not help an adversary that is bounded only in queries, for forgery and for distinguishing ([Coins.lean](Games/Layer/Coins.lean), [Tape.lean](Games/Layer/Tape.lean), [Guess.lean](Games/Layer/Guess.lean)).
- A PRF under many keys loses a factor of the number of keys against the game for one key ([Many.lean](Games/Layer/Many.lean)).
- For a PRF without coins, the game with n values loses a factor of n against the game with one challenge ([Hybrid.lean](Games/Layer/Hybrid.lean)).
- On a finite domain with finite answers, a lazily sampled oracle is a function drawn at the start, for any laws of answers ([Table.lean](Games/Layer/Table.lean)).
- Finite laws with rational weights are rolled exactly with fair dice ([Rational/](Games/Rational/)).
- A quantum adversary with complex amplitudes has a form with rational amplitudes to any accuracy, under the conditions on [the page for note 000006](Games/N000006/README.md#quantum-games) ([N000006/Quantum.lean](Games/N000006/Quantum.lean), [Rational/Approx.lean](Games/Rational/Approx.lean)).

## Limits

- At the pinned release VCVio has no ideal cipher, threshold game, indifferentiability game or quantum adversary. Ideal ciphers are compared with Mathlib's uniform laws, quantum models with the one in note 000005.
- VCVio's random oracle is uniform on a finite type. A scheme whose coins can stop the run is compared with the scheme that then returns a fixed value.
- Budgets count queries. Running time is not compared.
- Schemes, rings, norms and laws of noise are those of the notes on both sides. For ML-DSA-65 in note 000001, ring, norm, rounding and MLWE are shown to be VCVio's own.
- The games of other notes, among them 000011 and 000013, are not treated.

## Checks

[SOUNDNESS.md](SOUNDNESS.md) says what the proofs depend on and what the checks show, and [REQUIREMENTS.md](REQUIREMENTS.md) what they need.

Notes that use the same module names are compiled apart, each set of folders as one world of [worlds.toml](worlds.toml). [build.py](build.py) compiles the modules of [claims.txt](claims.txt) together with their imports, among them the tables of FAEST in note 000006. [names/](names/) lets note 000007 and the machine part of note 000001 use a single text for their lattice problems and quantum algorithms.
