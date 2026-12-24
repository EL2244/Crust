# Note 000001

The programs of the note's `lean/` are VCVio's programs over an oracle and named laws. The games for signatures of `lean/Common` and the lattice problems `mlwe65`, `msis` and `stmsisOne` are VCVio's experiments under the conditions below. On *ideal draws*, where keys, nonces and matrices are sampled exactly, the bound for ML-DSA-65 holds for the note's scheme with VCVio's advantages on both sides. The threshold game, which VCVio does not have, contains EUF-CMA of the committee behind an honest network, seen as one signer. The [overview](../../README.md) explains the layer, programs with dice and what it means for a game to contain another. The machine part of the note has [a separate page](Machine.md).

## Programs

| In the note | Counterpart | Relation |
|---|---|---|
| `Prog`, `Coin.Prog`, `serve`, `via`, `Calls`, `lazy`, `Env.Pr` | `OracleComp`, `simulateQ`, query bounds, lazy random oracle | isomorphic, same laws and counts ([Prog.lean](Prog.lean), [Coin.lean](Coin.lean)) |
| `Law.Calls` | query bound | counts only along possible draws, so it follows from the query bound |
| five types of query trees under the lower bounds | `OracleComp` over the oracle alone | isomorphic, one up to its tags; same results, and same counts for three ([Trees.lean](Trees.lean)) |
| `statDist` | `etvDist` | equal |

## Standard games and problems

VCVio's fixed experiments accept only solvers whose coins are fair dice. "With dice" in this table means for such solvers and for oracles whose laws dice can draw. Reductions that draw Gaussians face only the games of the [layer](../Layer.lean).

| In the note | Counterpart | Relation |
|---|---|---|
| `SigScheme.nma`, `euf`, `suf` | `eufNmaExp`, `unforgeableExp`, `strongUnforgeableExp` | equal, under a runtime of ours that draws the named laws from a fixed first state, with a map back for `euf` and `suf`; a signer may give up, which shows as the signature `none` ([Signature.lean](Signature.lean)) |
| `lwe`, `mlwe`, `msis` | `NoisyLearning`, `SIS` in their generic forms | equal up to the sign, with dice, if the public value is drawn without the oracles (see below; [Problems.lean](Problems.lean)) |
| `stmsisOne` | `SelfTargetMSIS` | the note's game asks the oracle, VCVio's wants the input asked; one more query makes them equal, with dice, for `uniformBall` |
| `prf`, `prg`, `collision` | `prfAdvantage`, `prgAdvantage`, `crAdvantage` | equal for fixed functions, with dice, and `prg` against a uniform value; its uses for ExpandS and the masks fall under the row for `tell`; VCVio has no form for functions that call an oracle |
| `Kem.cca` | `IND_CCA_Game` | the case with no phase before the challenge, with dice |
| `tell` (`prg`, `circular`), `Game.chance` | distance of two bits, chance under the lazy oracle | equal; circular security, the problems of Graupel and those stated by `gap` are not set against VCVio's |
| `ringMul`, `Mat.app`, `scale`, `size`, Power2Round, Decompose, MakeHint, UseHint | those of VCVio's `LatticeCrypto.MLDSA` | equal ([N000001Ring.lean](../VCVio/N000001Ring.lean)) |
| `stmsis` with two hash calls | none | the note reduces it to `stmsisOne` in the random oracle model; elsewhere it is an assumption of its own |
| Hint-MLWE, `mlweR` | none | the note reduces them to MLWE at widths from 2 on; below, `mlweR` is an assumption of its own |

The public value of the lattice problems is drawn without the oracles if H is a random oracle (`rom`, `romWith`) or the functions are fixed (`plain`), but not if ExpandA is an oracle. Ring, norms and laws are the note's on both sides. `mlwe65` and `msis` reach VCVio. `mlwe65` equals VCVio's `mldsaMatrixMLWE` (`mlwe65_eq`). For other laws `lwe` and `mlwe` end in the layer; in `lwe` the error sits inside the secret.

The bound for ML-DSA-65 on ideal draws also bounds VCVio's advantage under its random oracle, for EUF-CMA and SUF-CMA of the note's scheme rather than of VCVio's ML-DSA ([Mldsa.lean](Mldsa.lean)). The three solvers roll dice ([Solvers.lean](Solvers.lean)). The right side is VCVio's advantage of adversaries that behave like them (`mldsa_ends`, `strong_ends`, `solvers_exist`).

The copies of these games in `lean/Ml87` and the games of `SeedEngine.Keyed` and `Channels` are not imported here.

## The threshold game

**Any committee.** A network leads the parties to a key, names it, and then leads them to a signature on each message that it is given. It is honest if it asks for no signature before it names the key, and afterwards corrupts nobody, moves no key and asks only for signatures on the given message. The committee behind an honest network is a signer with a state. Its game is `unforgeableExp`, under the runtime for named laws, with the state in a memory cell that the forger does not ask. The threshold game contains it: a forger reaches the goals `unapproved`, `unanswered`, `unreleased` and `strong` at each of the [five levels](../../../000001-threshold-ml-dsa/specs/definitions.md#forgery) at least as often, at the cost of the network's moves beside its own calls ([Committee.lean](Committee.lean), [Goals.lean](Goals.lean)). If a key is unprotected when the network names it, the key verifies nothing. The model of corruption must bear fewer corrupt parties than the threshold, and each part of a set that it bears (`Bears`). Static, adaptive and mobile corruption all qualify.

**Delivery.** Under the random oracle, `Model.Reaches` with an error ε implies that the first signature of this signer verifies except with chance ε, if corruption is not mobile, verification draws nothing and a step that notes a signature in the game's log notes nothing else. The network must name the key before it gets the message, generate no key later and hand out the first noted signature that verifies. It adds one verification at every step ([Delivery.lean](Delivery.lean)).

**The designs.** The models of the note's [designs](../../../000001-threshold-ml-dsa/designs.md) Moulin (unaided, with blocks, helped, honest majority), Gyre's engine, Glaze and Graupel satisfy `Bears`. Both the bound and delivery carry over in these cases:

- the list of votes over ML-DSA-65, with any committee ([Votes.lean](Votes.lean));
- unaided Moulin, over ideal channels and on real messages ([Designs.lean](Designs.lean));
- Moulin with blocks, over ideal channels ([Blocks.lean](Blocks.lean)).

For Moulin the bound ends at the ideal signer and covers one key. There the note's network has committees of two at threshold 2 and makes a single attempt, whose chance is shown positive but not bounded. With blocks it is shown positive under the note's condition `Lined`, that each committee of the key has fewer corrupt parties than the threshold. The networks of the other designs are not cut at the point where the key is named.

**One party.** For one party that is static and not corrupt, `unapproved`, `unanswered` and `unreleased` are EUF-CMA if the party notes a release also where its signer gives up ([Threshold.lean](Threshold.lean)). The goal `strong` is SUF-CMA for a party that notes the mark of each signature, if no two signatures share a mark ([Strong.lean](Strong.lean)). The five levels then coincide. With any marks that are functions of the signature, `strong` contains SUF-CMA of a scheme whose signatures always verify, ML-DSA-65 among them ([Marks.lean](Marks.lean)). The translations keep the count of oracle calls, and count signing queries against all other moves.

What corruption allows, and the goals `oneMore` and `recovered`, have no counterpart.

## Quantum adversaries

Since VCVio has no quantum adversaries, the comparison is with the model of note 000005. Under the random oracle, a program of note 000005 wins EUF-CMA and the threshold game as often as its translation into the note's model, with the same counts of classical calls and messages. In the note's model a quantum query adds to each of some registers, its *slots*, a value that a routine computes. `Caps` bounds the calls of a routine, and in `Usual` a routine is one call. A quantum query of note 000005 costs two queries within `Caps`, for one call per slot, and four within `Usual`, for answers in a finite set ([Quantum.lean](Quantum.lean), [QuantumGames.lean](QuantumGames.lean), [QuantumUsual.lean](QuantumUsual.lean)). For EUF-CMA there is a translation back, at one query for one, if each slot makes one call in a fixed finite set ([QuantumBack.lean](QuantumBack.lean)).

The quantum programs under the bounds for aggregation, which record their classical calls, are quantum adversaries of the note with the same chances and counts ([Recorded.lean](Recorded.lean)).
