# A recursive module lets the tower design merge at any depth

In [Tachyon](../../01-tachyon.md), anyone can merge proofs, take them apart, or *lift* them to a newer *anchor*, the chain state that a proof refers to. Our [tower design](../systems/tower-specification.md), an experimental ledger, stacks four fixed levels of hash-based proof and reserves merging for the miner. Can we keep its ledger and put recursion in place of the stack?

The idea is to let a proof vouch for a hash tree of proved statements, and to let a recursive step rearrange such trees. Two circuits then do all the merging, unmerging and lifting. At any depth, a mergeable proof is 81 kB and a block proof is 60 kB. [Tachyon's sizes](../../code/shared/tachyon-sizes/) are 6.2 kB for a wallet's proof, 17.7 kB for a block's, and 145 MB for an aggregator's proof in the form that can be merged again.

As is usual for recursion, soundness rests on an assumed extractor. Five circuits handle accounts with one or two signers. For a module of only these five, Lean goes in one theorem from extracted, linked assignments to the ledger's safety, up to breaks like a collision or a forgery. The theorem applies to circuit files that pass a mechanical check (run on ours as compiled code) and a chain with no upgrade, under the other hypotheses in the section on soundness. Three more circuits admit quorums of up to 16. Lean treats them one at a time, and does not compose them with the rest.

## Trees of proved statements

A *bundle* holds a transaction's spends and outputs, in groups of four. Section 10 of [the tower's specification](../systems/tower-specification.md) gives each group two statements. V says that its notes (coins), nullifiers and amounts are right at some anchor. It verifies an inner *history proof*, which shows that the notes were not spent in earlier *epochs*, the periods after which nullifiers change. S says that the group was signed, and involves no anchor.

In group $j$, V is named by the 32-byte word $D_j=H_V(X(0))$, where $X(0)$ lists its public inputs apart from the anchor. S is named by the hash $f_j$ of its own public inputs. A bundle's word is the Merkle tree over $D_0,f_0,D_1,\ldots$, in which $`H_{\mathrm{sn}}`$ (tag 1031) joins pairs level by level and a lone last word moves up. Several bundles, with words $w_i$ in txid order, form a chain: $L_0=0$ and $`L_i=H_{\mathrm{ls}}(L_{i-1},w_i)`$ (tag 1034). A proof's public statement at anchor $a$ is its *root* $`H_{\mathrm{item}}(y,a)`$, where $y$ is the word of its one bundle or the end of this chain.

Call a word *true* at $a$ if it is 0, names a proved S, names a V proved at $a$ or lifted there, or is $`H_{\mathrm{sn}}`$ or $`H_{\mathrm{ls}}`$ of two true words. A proof with root $`H_{\mathrm{item}}(y,a)`$ vouches only that $y$ is true at $a$. Barring a collision or a preimage of 0, whatever lies below a true word is true as well. And since V and a lift both open their anchor as a hash, a word that is true at 0 names no V, and is true at every anchor. So a step may take trees apart and reassemble the pieces in any way. It need not check for order or duplicates, since the validator checks the bundles and computes the root from them.

For example, take proofs for the chains $(w_1,w_3)$ and $(w_2,w_3)$. One step joins the two chains under $`H_{\mathrm{sn}}`$. A second picks them out again and unwinds them from their ends. It keeps one $w_3$, drops the other, keeps $w_2$, and hashes what it kept back onto $(w_1)$, giving $(w_1,w_2,w_3)$. Dropping $w_2$ too would have unmerged that bundle. These two steps are `mg` and `mv`.

## The circuits

A *step* is one proof, for one of eight circuits. Its *children* are the steps that it verifies. Each circuit is labeled with a *rank*, and a child's rank never exceeds its parent's.

| Circuit | Rank | Children | What it proves |
|-|-|-|-|
| `pay` | 1 | none | V, with its history proof |
| `sig` | 1 | none | S, at anchor 0, for up to two signers |
| `null` | 0 | none | The first two signatures of a larger quorum |
| `sgx` | 0 | `null` or `sgx` | One more signature |
| `sgt` | 1 | `null` or `sgx` | The last signature, and S |
| `mg` | 2 | two of rank 1 or 2 | Each child's anchor is $a$, is 0, or lifts to $a$. The output is one child's tree, or $`H_{\mathrm{sn}}`$ of both |
| `mv` | 2 | one of rank 1 or 2 | The same lift. It picks two chains out of the child's tree, at most five levels down, and may extend one by up to 16 other picked words. Then, up to 912 times, it takes the last word off either chain and keeps or drops it |
| `seal` | 3 | `mg` or `mv` | The child's root, in a final proof for the block |

The history proof has $K=16{,}384$ reads, the larger of the two sizes in Section 16 of the specification. Admitting `sgt` raises $r$, the specification's number of signature checks in S, from 2 to 16, and later upgrades must keep that value.

Every step is a [self-verifying proof](self-verifying-proof-format.md) on BLAKE3. A step never evaluates its children's constraint matrices. It takes their values as claims and folds all the claims below it into one, which the validator checks outside the circuit.

With ideal challenges, and counting the prover's proof of work (grinding), each round has error at most $2^{-132}$. For the first level of the Reed–Solomon test, this rests on Lemmas 2 and 5 of [the analysis of folded openings](../short-proofs/folded-tower-openings.md), or on Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) with [Jo](https://eprint.iacr.org/2026/891)'s result on interleaving. The last level rests on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), since published bounds guarantee less than half of the 132 bits there.

## Costs

A mergeable proof, as relayed in mempools, comes from `mg` if it covers one bundle and from `mv` otherwise. It is [80,576 bytes](../../code/recursion/self-verifying-proof-format/levels.out), and a block proof is 59,552. Either is all the evidence for up to 4,095 bundles. They are 288 bytes shorter than in the format's own registry of sixteen circuits, because the seven circuits other than `seal` all have the format's mergeable shape, Pool, and need a smaller master table, with 42 index bits in place of 54. A block proof cannot be unmerged, so mergeable proofs are [kept in case of a reorganization](../systems/honest-prover-completeness.md).

[A script](../../code/recursion/tower-recursive-module/plans/) plans each operation on symbolic hashes, tests each step of `mg` and `mv` against its relation, and counts the steps. The provers of [our implementation](../../code/recursion/tower-recursive-module/) take [as many](../../code/recursion/tower-recursive-module/steps.out). The last column is for lists so long that one `mv` cannot unwind them.

| Operation | Steps | For each further 912 words unwound |
|-|-|-|
| Prove a bundle of $c$ groups, history proofs apart | $4c-1$, of which $3c-1$ follow the user's approval | |
| Each signer past two | 1 more, shared by the groups under one signed message | |
| Lift, or rerandomize (prove again with fresh masks) | 1 | |
| Drop bundles from a list | 1 | 3 |
| Unmerge down to one bundle | 2 or 3 | 1 |
| Merge two proofs, dropping duplicates and unwanted bundles | 2 | 3 to 6 |
| Gather single bundles into a list | 17 for each 16 | |
| Seal | 1 | |

So two steps follow the approval of a payment of one group, and a block of 910 such payments takes 966 steps and a seal. No plan takes fewer, since joining $n$ proofs needs $n-1$ steps of `mg`, and one `mv` puts at most 16 new words on a chain. But this plan extends a single chain, so [117 of its steps](../../code/recursion/tower-recursive-module/plans/steps.out), about 34 s at the times below, run one after another. Making 57 lists side by side and merging them in pairs takes 1,022 steps, with only 17 in a row.

On one core of a Xeon Platinum 8375C, [a step takes](../../code/recursion/tower-recursive-module/times.out) 0.29 to 0.35 s and a seal 0.22 s. The time for `pay` includes a history proof of four reads. On one core of a Xeon 8488C, [that proof takes](../../code/short-proofs/recursive-inner-proofs/times.out) 0.6 s for two notes held for ten years, and 3.7 s when full. After approval, the device takes [5.2 s to sign](../../code/signing/stateless-hash-signer/device.out) in three passes, on an emulated Cortex-M4 at an assumed 64 MHz, and a payment of one group is ready 0.6 s after its signatures reach the host.

Merging costs 0.31 to 0.37 s per payment. The validator checks a proof in 4 ms, or [in 14 ms](../../code/recursion/tower-recursive-module/block.out) for a block of 4,095 payments, with the hashing of the bundles into words. Our recursive design, built around merging, keeps this verifier and adds wide steps, which verify up to 64 children at once (Appendix G of [its specification](../systems/recursive-design-specification.md)).

## Soundness

The circuits compute the hash that makes their own challenges, at unbounded depth, so [the random-oracle model does not apply](../../07-recursion.md). We make the assumption of Section 7 of [the self-verifying proof](self-verifying-proof-format.md), and have no bound in bits.

**Assumption (extraction).** For every efficient classical attacker there is an efficient extractor, which gets the provers' views and the signatures given to them, but no signer's key and no new signature. Except with small probability, it outputs for every accepted proof a finite acyclic graph of satisfying assignments to these circuits, each linked to its children. The assignment at the top has that proof's public input, a hash that covers its root.

Efficiency matters, since a second preimage can supply such a graph even for a false statement. The assumption must hold beside honest signers who use the same hash, and takes upgrades as trusted. It also covers the history proofs, which belong to the class of protocols that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) treat in their attack on Fiat–Shamir. Extraction beside simulated proofs is open.

[Lean](../../lean/shared/recursive-ledger/) checks what follows from such graphs. If each accepted root has a derivation by valid steps, then every V and S has a witness ([`RecursiveRows.sound`](../../lean/shared/recursive-ledger/LedgerRules/StampDerivationSound.lean)). If also the signatures that S names verify, and no identifier from the transparent pool is used twice, then the shielded pool's balance covers the honest users' unspent notes, and their notes are spent only with approval (`whole_R`, and `bytes_R` from block bytes). Both conclusions hold up to a collision or a preimage, and the second also up to a forgery or a lost key.

That a circuit's constraints give a valid step is proved circuit by circuit, for any circuit file that passes a mechanical check, which runs as compiled code. For `pay`, we also assume that the history proof extracts from a log of its hash calls. The theorem [`rec5_end`](../../lean/shared/recursive-ledger/LedgerRules/SpanBackEndIds.lean) composes these proofs for a registry that holds only the five circuits `pay`, `sig`, `mg`, `mv` and `seal`, with ranks one lower than in the table. It treats a chain with no upgrade of its parameters, and its conclusion has one more exception, a use of the simulation trapdoor below. For larger quorums, [`sgt_app`](../../lean/shared/recursive-ledger/LedgerRules/GlueRowsToSteps.lean) shows that `sgt` above a chain of `null` and `sgx` gives a signed S, if the signatures on their rows verify, up to a collision, a preimage of 0 or a use of the simulation trapdoor below, whose constant it takes from each circuit's own frame. The links between steps are hypotheses, so these theorems do not cover the soundness of the verifier or the fold.

The check for the five circuits is the Boolean function `rec5`, of the circuit files, the registry key and untrusted advice. Its result is a hypothesis of the theorem. It runs as compiled code, so applying the theorem to given files trusts Lean's compiler and the program that reads the files, besides the kernel (section 6 of [the tower's machine checks](../systems/proof-tower-machine-checks.md)). It [returns true](../../code/recursion/tower-recursive-module/check.out) on the five circuits of our implementation. So does `rec8`, on all eight. That function collects the checks that the theorems on single circuits assume, and [`sgt_sound`](../../code/recursion/tower-recursive-module/lean/Sound.lean) derives the conclusion of `sgt_app` from it, still assuming that the signatures on the rows verify. In [nine control runs](../../code/recursion/tower-recursive-module/controls.out) that each emptied one constraint in every circuit, at three positions for each of three kinds of constraint, it refused all eight circuits every time. Lean's validator [accepts the proofs](../../code/recursion/tower-recursive-module/node.out) of a test chain and refuses altered ones, and the verifier refuses [38 false steps](../../code/recursion/tower-recursive-module/faults.out) proved by force.

## Hiding

A mergeable proof should reveal only its bundles and anchor, so all circuits but `seal` share one masked shape of proof, and the registry key hashes only the circuits' shapes and constraints. Theorem 9 of [the recursive design's hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md) gives witness indistinguishability for this shape, with true randomness and under three assumptions on the circuits and provers. The check and tests of those assumptions there cover that design's circuits, and not these. Our provers expand their masks with BLAKE2b from 256-bit strings of the system's generator, so their hiding is at best computational, as in Theorem 11 there.

Following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), each masked circuit also has a *simulation trapdoor*: it may output any root if it holds a 32-byte preimage of a 64-byte constant. Nobody generates a secret, since the constant is hashed from the genesis parameters. Whoever found a preimage could forge proofs, but a uniform constant has one with probability at most $2^{-256}$.

Theorem 12 of the hiding analysis lets a simulator plant a preimage. It needs witness indistinguishability, a pseudorandom generator and a constant drawn at random. Ours is a fixed hash value, so the theorem does not give zero knowledge for the module as specified.

Provers have duties too. A wallet releases `mg` proofs, never a bare proof of S, and does so after a fixed delay that outlasts its slowest case: a full history proof for each group, and 14 more steps, about 5 s, for each quorum of 16. A prover must check each proof before it takes it as a child, or a refusal can show that the proof was used. Our host leaves this check to its caller. The unmasked `seal` identifies its child to anyone who holds that child, so the block prover first takes a fresh masked step. A prover that stores the work of checking a proof until it merges it must serve only one trust domain, since [timing can show which copy was merged](../zero-knowledge/proof-cycle-node-hiding.md). Ours stores none, but it is not constant-time.

## Keeping the work on history

A history proof needs one lookup per note for each epoch of the note's age, and this module repeats them at every spend. Recursion also lets a wallet keep that work in a cache, or hand it to a service that lacks the notes' keys. The recursive design does both, with five further circuits ([their relations and the cache lemma](self-verifying-proof-relations.md)). The guarantee that no value is created then rests on those circuits and on the service's proofs too, and the service sees the nullifiers that it looks up.
