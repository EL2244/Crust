# A validator for the recursive design, and what Lean proves about it

The [recursive design](recursive-design.md) is a shielded ledger that checks sums and signatures inside hash-based proofs that anyone can merge. A validator sees only bytes, and relies on a parser, the consensus rules and [16 circuits](../recursion/self-verifying-proof-relations.md) to fit together. How much of that can a machine check?

We wrote a validator $V$ as a Lean program that runs on the bytes of blocks, and proved two things about it. *End* takes the witnesses behind an accepted chain as given, and turns a loss on that chain into a hash collision or preimage. Suppose that a note (a coin) is created with value 1 and spent as if it held 100. Two witnesses then open one commitment in two ways, so we know just where to find a collision. *Step* says that, in an ideal model of the hashes and with a uniform key in place of the circuit files' digest, a classical attacker with well under $2^{118}$ queries can hardly make $V$'s verifier accept a proof that has no witness. The two do not compose, so extraction through the recursion remains an assumption.

## The validator

$V$ implements the design's 128 kB variant, named for the size of its mergeable proofs; a final *block proof* [takes 107 kB](../../code/systems/recursive-machine-checks/chain-cube-root.out). It calls BLAKE3's compression function under [our own keys, counters and flags](hash-modes.md). The theorems do not cover the variant on plain BLAKE3 calls, or the [81 kB variant](../recursion/self-verifying-proof-format.md).

The circuits reach $V$ as files, which it checks mechanically, with the help of untrusted advice, before it reads a block. So we need no hypothesis that the circuits are correct. The check is [the one for the 81 kB variant](recursive-machine-checks.md), with this variant's proof parameters. The ledger's parameters are fixed in $V$: the values in §16 of Appendix A of [the specification](recursive-design-specification.md), and the constants of a test network. One limit is tighter: a block proof may cover 1,024 groups of four actions, where the specification allows 4,095.

## From a loss to a collision

A *witness* is any assignment that satisfies a proof's constraints, whether or not the prover committed to it. It can contain child proofs, and *inner proofs* that a note went unspent in past epochs (fixed runs of blocks). It can also contain a *fold*, which merges the claims that the children's verifiers defer. A fold is *true* if those claims are. A proof or fold is *accepted* if $V$'s verifier passes it and also finds true, by direct evaluation, the claims that the proof defers or the one claim in which the fold ends.

A finite list of witnesses satisfies *Ext* for a chain if it goes all the way down. Each block proof has a witness in the list, each accepted proof inside a listed witness has one later in the list, and each accepted fold inside one is true. The list may hold other witnesses too.

A chain hides its contents, so whoever claims a loss must name the notes, accounts and payment terms involved. The named data are *well-formed* if their numbers are below $2^{64}$, an account has at most 16 keys and a group's terms at most four actions. There are four kinds of loss.

1. **Excess supply.** Distinct unspent notes on the chain are worth more than the shielded pool's balance: the deposits and *mints* (notes created in public) that the blocks list, less withdrawals and fees.
2. **Double use.** A note is spent twice, or created twice.
3. **An altered payment.** Two payments share a transaction id, or one is mined after it expires, or departs from the terms that it commits to.
4. **An unsigned spend.** An account's note is spent, but the hash calls in the witnesses do not verify as many signatures on that spend as the account requires.

**Theorem (End).** Suppose that $V$ accepts a chain, that a list of witnesses satisfies Ext for it, and that well-formed named data show one of the four losses. Then at least one of the following holds.

- In an explicit list of hash calls, computed from $V$'s input, the witnesses and the named data, two different calls have the same 256-bit output, or one has output zero.
- A witness contains a preimage that opens the simulation trapdoor, the technique by which 12 of the 16 circuits accept any statement given a preimage of a fixed string.

The listed calls are BLAKE3 compressions chained from one of two fixed keys, with any counters and flags, and single calls of twelve-round Keccak, TurboSHAKE's permutation ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Each Keccak call absorbs one 168-byte block, with the 256-bit capacity set to zero, and both functions are read to 256 bits. The list includes calls that no party made, on values that the witnesses or the advice choose. We assume that nobody can find a zero output or a collision in this family, even between the two functions.

The *simulation trapdoor* is [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010)'s technique for [zero knowledge](../../08-zero-knowledge.md): [12 of the 16 circuits](recursive-machine-checks.md#the-circuits) accept any statement, given a preimage of a fixed string. The string is derived by SHAKE256 from the network and the chain's identifier, and a preimage is taken under BLAKE3, so nobody generates a secret. The string has 64 bytes and a preimage has 32, so a random string has a preimage with probability at most $2^{-256}$. Whoever found a preimage could forge proofs, and we assume that nobody can.

End mentions neither time nor probability. Witnesses, collisions and signatures exist by counting, so it has force only when an efficient program made the list of witnesses. **We assume that an efficient extractor obtains a list satisfying Ext from the provers' programs**, with real BLAKE3, at every depth, and without a signing device's seed or a new signature from it. What End adds is that, barring a collision or preimage, the constraints in the files and the rules on the bytes are then enough to exclude the four losses.

The assumption asks for extraction beside a signer, which [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show cannot hold, without random oracles, for every signature scheme. It also covers the inner proofs, which [leave their Keccak rounds uncommitted](../short-proofs/recursive-inner-proofs.md#6-uncommitted-layers).

Theorem 5(c) of [the specification](recursive-design-specification.md) covers both the 128 kB and 81 kB variants, and likewise assumes extraction, true folds and a descent that ends. It models devices and a transparent pool (the public coins), while End brings the check of the circuits into the validator and enforces even payment terms that no device approved. Assumption (E) of [the end-to-end argument](recursive-design-end-to-end.md) does not ask for true folds, so End does not prove that page's statements from (E).

## One proof, with an ideal cipher

End alone can be satisfied by a cheat. Take a validator that demands a proof but accepts any, and give it one constraint that nothing satisfies. Then Ext never holds, and End is vacuously true (`end_alone`). Step rules this out by tying the verifier to the constraints.

**Theorem (Step).** In $V$'s verifier, replace the block cipher inside BLAKE3's compression function by an ideal cipher. An attacker makes $Q$ classical queries to the compression function or the inverse cipher, and chooses any circuit files. It then receives a uniform key, which stands in for the digest of those files, and makes $Q$ more queries. Except with probability at most

```math
\frac{Q}{2^{120}}+\frac{Q^2}{2^{240}}
```

over the cipher and key, every fold that the verifier accepts on those queries alone is true. Likewise every proof so accepted has a witness, determined by the queries, provided that one of them reads the digest of the proof's first commitment.

The proof is a union bound, with loose constants, over a collision among the queries, a false fold, and a proof or inner proof with no witness. Its Reed–Solomon part uses the cube-root bound, Lemma 4(i) of [the coding step of a self-verifying proof](../short-proofs/self-verifying-proof-coding.md). It identifies the witness without building an efficient decoder. [The bound reaches](../../code/systems/recursive-design-theorem/step_bound.out) 1/2 near $Q=2^{118.5}$ and 1 near $Q=2^{119.3}$. Even with all $2Q$ queries counted, that is about eight bits short of the $2^{128}$ at which [profile P1](../../conventions.md#profiles-p1-and-p2) aims. We have [no quantum form](hash-modes.md#quantum-attackers) of Step.

Only queries to the cipher are counted. They must include those on which the verifier's verdict depends, which an attacker can append. Work on the real hashes that the constraints compute is free, so the witness may hold a collision of theirs. What Step adds to bare existence is that the committed values fix the witness.

The cipher is fully ideal, not [weakly ideal](hash-modes.md#what-the-published-analyses-give). The game has no forward queries at states that no compression uses. We argue, outside Lean, that a simulator can answer those by random values. If they count among the queries, this adds at most $Q^2/2^{510}$, since there are fewer than $2Q^2$ pairs of queries and each clashes with probability at most $2^{-511}$.

To read Step as evidence about the real verifier, we assume that the ideal cipher models our keyed calls, and that the digest of the files acts as a key drawn once. The digest is BLAKE2b-256 of the files of at most 64 bytes and of the BLAKE3 digests of the others. $V$ fixes the number of files and which of them enter unhashed, so the digest's input splits into files in one way only. Model the digest as a random function of the files, independent of the cipher, and let an attacker with $Q$ cipher queries in all evaluate it on $K$ sets of files. Applying Step to each set in turn gives $K$ times the bound, which says nothing at $K=Q=2^{60}$. A collision of this digest is not among End's outcomes, and Lean does not show that it is the digest that chains fix.

Why not apply Step at each level, and so prove Ext? A circuit that verifies a child computes real BLAKE3, and cannot query an ideal cipher. So the children inside a witness are proofs under the real hash, about which Step says nothing. Indeed, in Step's model no honest fold on our circuit files is accepted, because the fold and the child compute the child's digest with different hashes. This is the usual obstacle for [recursive proofs](../../07-recursion.md), studied in the random-oracle model by [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) and by [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728). With a real hash, Fiat–Shamir can be unsound: [Bartusek et al.](https://eprint.iacr.org/2019/997) show this for contrived hash-based proofs, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) for a standard protocol.

## Which validators satisfy the statement?

A formal statement can be tested like a program, by planting faults. Lean shows that ours fails for these validators.

- **$V$ with a proof waved through.** One proof or one false fold is enough (`waive_fails`).
- **$V$ without its checks on block proofs.** This validator keeps the check of the files, the other rules for blocks and the list of the ledger's calls, and it accepts every chain that $V$ accepts (`bare_more`). At the parameters of $V$ itself it also accepts a block that shows all four losses, with no collision among the listed calls (`bare_takes`). Hence it violates End on any files with which $V$ accepts a chain (`bare_fails`).
- **A validator that takes a losing chain and lists nothing.** Four sample chains on another network show the losses one at a time. Any validator that accepts one of them while owing no proof and listing no call fails End; `skip_fails` applies this to $V$.
- **A toy ledger without its balance rule.** A ledger that has deposits, withdrawals and fees but no notes isolates one rule, that withdrawals and fees together never exceed deposits, and checks it directly. Enforcing the rule, it satisfies the statement (`full_meets`) and accepts a chain for which Ext holds (`full_takes`). Without it, it accepts a withdrawal from an empty pool, which violates End (`drop_fails`).

But some bad validators satisfy End and Step together. One refuses everything (`none_meets`). A subtler one is the cheat above, changed to store one output of real BLAKE3 and to accept only when its hash agrees. With an ideal cipher it almost never accepts, so Step holds, and with BLAKE3 it accepts nearly any chain (`cmp_meets`). Another does the same by recognizing the digest of the files (`key_meets`). Both are simple relatives of the schemes of [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011), which are secure with a random oracle and insecure with any real hash. Yet another puts a collision in End's list of calls, since one exists by counting (`pair_meets`), and $V$ can do that too if its loop over blocks is replaced (`run_hole`).

The test on honest chains in the next section would expose all five, since it asks that the chain be accepted, that Ext hold and that the listed calls show no collision. But a trick can also be grafted onto a good validator. Pick a string of at most 128 bytes that $V$ always refuses, and that is false when read as a fold. Change the verifier to pass it as a fold when the hash gives the stored output. Then treat an empty block proof as that fold, and accept any chain that parses and has this as its only proof. Ext fails on such a chain, so End says nothing about it. On honest chains nothing has changed, so no run on them detects the graft. The result satisfies our statement, provided that $V$ satisfies Step with $2^{121}$ in place of $2^{120}$ (`graft_meets`).

That $V$ plays no such trick is a further assumption. As with [another Lean validator](lean-supply-reduction.md), checking it means reading code, here most of $V$'s source and imports. We likewise assume that its code, files and advice contain no collision or trapdoor preimage.

## Running it

[We ran $V$](../../code/systems/recursive-design-theorem/), compiled, on the circuit files of [our prover](../../code/shared/recursive-proof/) and on a chain of 4,625 blocks, most of them without payments. Its seven block proofs cover 48 payments: a deposit, a withdrawal, a payment by four signers of five, one of 18 groups, spends that read the history directly and through a cache, and 40 payments merged by the wide circuits. $V$ accepts the files and the chain.

A second compiled test (`metB`) takes the provers' 240 witnesses, which use all 16 circuits. It confirms that they satisfy Ext, and that the listed calls show neither of End's outcomes, when the three wallets' accounts, their 51 minted notes and what each transaction id covers are named. It finds these data well-formed too. Hence all of End's hypotheses except the loss can hold with neither outcome, and End then concludes that the named data show no loss on this chain (`met_safe`). This bears only weakly on supply, because excess supply is stated for a list of unspent notes, only two of the named notes are unspent, and most of the pool comes from mints to no named account.

A third test (`witB`) concerns Step. It takes the first block proof, made again from the same witness with the prover's hash on another cipher: BLAKE3's rounds, after one bit of the counter is flipped. The verifier accepts this proof under that cipher and refuses it under BLAKE3's, and it does the opposite with the original. Hence at that cipher some attacker has queries that hold an accepted proof (`wit`, `otherF_eq`), and the verifier accepts under at least one cipher besides BLAKE3's.

This does not show that Step has content for $V$, because Step may count any one cipher and key among its exceptions. If $V$'s verifier is altered to refuse unless 128 bits of its key match the digest of the files, it still satisfies our statement and answers as before in all of these runs, under any cipher, yet in Step's game, where the key is uniform, it accepts with probability at most $2^{-128}$ (`gate_meets`). That $V$'s verifier accepts honest proofs under most ciphers and keys is unproved, and depends on reading its source.

$V$ refuses every damaged copy that the run offers: one bit changed in a header, a body or a proof, and a block left out, repeated or sent without its proof. These are 59 copies of the first 105 blocks, damaged at the last, which holds the first proof, or just before it. A body holds the digest of its proof, so 40 more damaged proofs go to the verifier alone, which refuses them too. $V$'s refusals are not compared with those of our validator in Rust.

The statement's definitions find all the named notes on the chain and under their accounts, and 49 of them spent. That they describe the wallets' notes and accounts is thus tested, and not proved. What each transaction id covers is read from the blocks themselves. The run names no payment terms and no note that a payment created, so the definition of the terms is not tested on any wallet's payment.

$V$ sorts by insertion, so its time is quadratic in the number of an epoch's nullifiers (the values that mark notes as spent), which is too slow for a full epoch.

## What the four losses leave out

$V$ does not read the transparent pool, so it measures supply against mints and deposits as the blocks list them, and checks neither against funds. In the run above it accepts a block with 1,000 mints of the largest allowed amount. Its pool rule asks only for a new, nonzero id for the funds behind a deposit (`deposit_free`), and it ignores who deposits or withdraws. End has no record of what devices approved, so it says nothing about forged signatures. Privacy, completeness, forks and upgrades are also outside it.

So are some other harms: two notes with one nullifier, a note made unspendable, and a fee or epoch changed within a payment's limits. Supply is a total, so End does not show that each payment balances, or exclude a counterfeit no larger than value burnt elsewhere.

## Lean

Both theorems are clauses of `ReadStatement.mainClaim`, in [the Lean folder](../../lean/systems/recursive-design-theorem). Its other clauses bound the lengths of $V$'s lists, the degrees of the constraints and the sizes of the codes. It uses only Lean's standard axioms. The Lean and C compilers and the programs that load the files are trusted only for runs. The header of [the statement](../../lean/systems/recursive-design-theorem/Statement/KeyedStatement.lean) says what to look for in $V$'s source, and lists the exclusions in full.
