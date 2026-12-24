# Lean for the residue tail and the first form

These proofs accompany [two variants of the AES-256 proof signature](../../../notes/signing/aes-signature-residue-tail.md). They cover the interactive proof of the second form, which has the residue tail, and extend [the Lean for the first form](../aes-proof-signature). Unforgeability of the signature is not stated. In the sources a challenge is a *coin*, a position is a *place*, and a signature check in a circuit is a *seat*.

## The second form

| Theorem | File | Statement |
|-|-|-|
| `PubR.rbrM`, `PubR.rbrP` | `ResidueTailSoundness` | Round-by-round knowledge soundness (Theorem 8), with test M (Lemma M) and with the base test. For test M the extractor may solve on any $s$ passing positions, and a position may hold a list of at most `v` columns |
| `tail_list_test`, `tail_unique_fit`, `tail_hidden_key` | `ShownKeyTail` | In formats 85 to 91, every round has error at most $2^{-128}$ after grinding. With test M, the bound on the columns at a position is a hypothesis: $2^6$ for format 88, whose positions hold lists, and 1 for the others. For the hidden key, the conclusion is the relation on the public forms, since that circuit is not modeled |
| `sim`, `run_unique` | `ResidueFormHiding`, `ResidueFormRuns` | Theorem 9 for full runs. Fix the wires. For challenges that are functions of the earlier messages, the prover has one run on each tape, and sends uniform values. Given those, the data rows at an unopened position take any one value with probability at most $\vert\Sigma\vert^{-n_r}$ |
| `view`, `view_mask` | `Simulator` | When the relation holds, the rest of the verifier's view, which is all of $W$ and the opened columns, is given by `simW`, `simCol` and one more formula in the sent values. `simW` inverts a map that does not depend on the key |
| `sim_low`, `join_low` | `Simulator` | With masks one degree lower: Lemma 9′(b) for full runs, the bound $\vert\Sigma\vert^{j-n_r}$ on each value of an unopened column that (c) gives, and completeness of the rounds after the test |
| `joinM`, `joinP`, `PubR.completeM`, `PubR.completeP` | `GeneralJoin`, `ResidueTailSoundness` | When the relation holds, the verifier with either test accepts that prover on every acceptable $J$ |
| `check_needed` | `Simulator` | Without the check $(\dagger)$, the rounds after the test accept that prover whatever its wires are |
| `fmtShown` | `ShownKeyFormat` | The points, positions, bases, forms and omitted symbols of the byte format for shown keys and `tb = 1`, fixed before the public key, give the public data and the layout that these theorems take. The forms are built from any coefficients that evaluate to the circuit's affine functions, and `l_xin` and `l_fcl` give such coefficients |
| `weightsShown` | `ResidueFormWeights` | The byte format's descent steps give the messages and weights of `sim`'s prover |

The statements on simulation and acceptance also hold with no mask rows, and the public data may hold any constant. The verifier allows the $W_i$ degree $d+e$, so soundness also holds for the page's stricter test, which the honest $W_i$ meet.

`EventInhabited` meets hypotheses of these theorems with the public data and layout of `fmtShown`.

- At format 85, an example applies `tail_list_test`, `sim`, `joinM` and `weightsShown`. At format 90, another applies `sim_low`, `join_low` and, with the degree lowered by one, `tail_list_test`.
- `format85` and `format87` state that the hypotheses of `tail_list_test` and of `tail_unique_fit` hold together for any key, with a layout on which the relation holds.
- `event85` shows that the verifier of `tail_list_test` at format 85 can accept when nothing is extracted. It rests on `eventM` in `ByteFormatPoints`, which shows this for the verifier of `rbrM`.
- `accept87` applies `tail_unique_fit` at format 87, where the verifier accepts an honest run.

## The first form

The *short* and *fast* sets and the hash calls of *suite P* are those of [the main page](../../../notes/signing/aes-proof-signature.md), Sections 9 and 5.

| Theorem | File | Statement |
|-|-|-|
| `few_set` | `FewColumnsExtractor` | Round-by-round soundness when the verifier opens $\ell$ of $N$ positions, with error $\binom{d}{\ell}/\binom{N}{\ell}$ in that round |
| `format_sound_all` | `FormatAllCoefficients` | Soundness of the short and fast sets, for any coefficients on the format's words that evaluate to the byte format's forms |
| `Lay.sim_cut` | `AppendixWeights` | Simulation of a run that stops early, for fixed wires. The hypothesis is a causal extension of its challenges by good ones, which agrees with the real challenges up to the stop |
| `ls_P` | `TypedPointsForm` | For an ideal oracle with the calls of suite P, either set and no signer: the attacker's queries hold an accepting run whose extracted key is no preimage of the statement with probability at most $Q/2^{128}+\binom{Q}{2}/2^{256}$ |
| `honest_all` | `CompletenessAllOracles` | For every oracle and all nonces, the honest record exists, and the verifier, which here has no cap on Merkle siblings, accepts it if the grinding bits are zero, no challenge $\rho_i$ is zero, and the positions are distinct and below $N$ |
| `eventP`, `Lay.wt_g`, `fmt_weights` | `EventInhabited`, `VerifierWeights`, `FormatWeights` | The event that `ls_P` bounds can occur, and the weights of its verifier are those of the byte format. An example in `InstanceTypeCheck` applies `ls_P` to the fast set |
| `Pub.rbrM`, `Pub.completeM`, `ls_aes_M` | `MultiplierTestProtocol` | Round errors and completeness with test M in round 1, as an interactive proof |
| `shared_hints_sound`, `shared_hints_complete`, `shared_hints_fmt` | `SharedAppendix`, `DeadGateWitnesses` | The algebra of the rounds that several signatures share in a circuit, and, after grinding, errors of at most $2^{-128}$ with the byte format's weights |

`FirstFormInstances` gives data that meet the hypotheses of `ls_P` and `ls_aes_M` at each of their sets (`ls_P_hyps`, `ls_aes_M_hyps`), and the hypotheses on the layout in `fmt_weights` and `shared_hints_fmt` (`fmt_hyps`). It also applies `Lay.sim_cut` to the layout of any key (`sim_cut_closed`).

## The signing schedule under faults

The schedule is a symbolic machine in which hashes are free constructors and therefore injective. A request is *approved* when it belongs to the set `pr`. No cell reads this set, and at every press the request on the screen is added to it. The theorems establish integrity and nothing else. The model does not represent time, hiding, code or physical faults.

| Theorem | File | Statement |
|-|-|-|
| `any_order` | `FaultMachine` | From any memory with the flag clear, after honest cells in any order, the output stage sends the true signature of an approved request or refuses |
| `spoiled` | `SpoiledWords` | The same holds when slots and buffers are overwritten between cells, as long as one fixed side of each stage is left alone. The file's header lists the words that may not change, the flag among them |
| `sched_eq`, `lanes_hidden` | `ClosingCells` | Take a memory with the flag set, from which the request's recorded approval and the tape can be read. If no search is exhausted, then whatever one lane writes in each secret stage, the cells from the tree onward leave the memory of the faultless run, and the output stage sends the signature for that tape. Reruns are free of faults |
| `sends`, `equal_faults` | `FaultMachine` | The schedule does send from a memory with the flag clear, and equal faults on both sides of one stage make it send a false message |

## The verifier inside the recursive design

The folder `rows` takes the constraints that check a signature of the first form, and makes them the signature check of [the recursive design](../../../notes/systems/recursive-design.md), with several checks in a step. The circuits may also hold a *gated clause*, by which the last step proves a payment's actions itself when one bit is set. The folder uses the cube-root bound on the decoding radius. The folder `rows-johnson` proves `rec_fast` and `pool_fast` again at the Johnson radius.

Both theorems are stated for the fast set. They assume a mechanical check of the circuits, which [passes](../../../code/signing/aes-signature-residue-tail/steps/steps.out) when run as compiled code, and extraction from a collision-free list of real hash calls. Both also allow that someone has found a preimage of [the simulation trapdoor's](../../../conventions.md#proofs) target. The theorems of the namespace `VerifierRows` are in `rows/SignerRows/EndPredicates.lean`, and `tally` is in `rows/RecursiveNode/SeatTally.lean`.

- `VerifierRows.rec_fast`: if the validator accepts one line of raw blocks from the empty state, with constant issuance, the design's own transparent pool and a separate circuit key for each branch, the ledger's laws hold, and each spent honest note with threshold $t$ has $\max(1,t)$ entries in its list of keys whose key and message satisfy the signature constraints. Otherwise a named hash game is won, or that preimage is found. If the chain also has branches that are not recursive, an entry may instead pass the check of their hash-based signer.
- `VerifierRows.pool_fast`: if the listed hash calls have no collision and no zero output, a statement that `RootCheck.Check` accepts has valid steps that derive its root, where a signature is valid if its constraints are satisfied. Otherwise headers collide under the keyed hash, or that preimage is found.
- `VerifierRows.verO_says` states what a satisfied signature check says in plain values, and `tally` that the active checks carry one message and belong to distinct entries of the list. `VerifierRows.rec_hash` is the case of one check by the hash-based signer that a configuration names, such as our SPHINCS+C variant.

The folders `rows/run` and `rows-johnson/run` hold programs that export the circuits' statements and run `recAll` and `svOk`, the checks that `pool_fast` assumes, and `mixAll`, the check of `rec_fast`. The last also tests the table of a chain's configurations, which here has one branch, with a test network's constants and an empty memo scheme. Since `svOk` fixes a hash constant of that network, `pool_fast` applies only to that network, as does `rec_fast` once a branch is recursive. The checks pass on the 128 kB and the 81 kB variant, with either set and without the gated clause, as [the stored output](../../../code/signing/aes-signature-residue-tail/steps/steps.out) shows. This trusts compiled code.

These statements are instances of theorems about the ledger, and are written with `type_of%`. The full statement of `rec_fast` is that of `rec_chainP` in `rows/RecursiveGate/RegistryTestEnd.lean`, together with the clause written out in `rec_ls`, and that of `pool_fast` extends `poolS` in the same way.

Here "signed" means that the constraints are satisfied. No theorem or test links them to the signature's verifier, and there is no bound on forgery, completeness or hiding.
