# Checking the recursive design's circuits in Lean

A security proof usually assumes that the circuits are correct: that their constraints express the relations written on paper. That is a lot to assume. Our [recursive design](recursive-design.md) is a ledger that checks sums and signatures inside hash-based proofs that anyone can merge. Its 81 kB variant, named for the size of the proof that a wallet sends, has 16 circuits, 12 of which verify proofs of the same family, and [their matrices](../../code/shared/recursive-proof/circuits-seeded.out) have over 23 million entries.

Trying honest proofs will not tell us what they say. A merge combines several claims about the proofs beneath it into one, using random weights. Suppose that a circuit has one of these weights wired to zero. Honest proofs need show no sign of it, since their claims are true anyway. But one claim is now never checked, and a prover can merge in a proof for which it is false.

So we have a program read the circuits. Two *mechanical checks* take the circuit files and answer true or false, and Lean proves what follows for any files on which they answer true. A reviewer then reads the statements of the theorems, and need read neither the circuits nor the checks. The checks accept our circuit files and refuse the fold with the zero weight. They run as compiled code. That our files pass is therefore not a theorem, but the result of a run that trusts Lean's compiler (section 3).

The main result concerns a *stamp*, one proof for a list of payments. Suppose that a verifier written in Lean accepts the stamp, and that witnesses can be extracted all the way down its tree of merges, with no false claim lost in a combination. Then those witnesses meet the relations for spending and signing for every payment, or else they yield a hash collision, a hash call with output zero or a preimage of a fixed value (Theorem C). Theorem E does the same for the part of a spend that consults the chain's history.

Extraction is a hypothesis here, as is usual for recursion. We prove it for one proof at a time, with an ideal cipher and a classical attacker (Theorem A). But a circuit that computes its own challenge hash leaves the ideal model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)), so no probability bound follows for the whole system. What the theorems contribute is the meaning of the circuits.

## 1. The theorems

### The circuits

We recall what we need from sections 1 and 2 of [the proof format](../recursion/self-verifying-proof-format.md). A witness is a *table*, which holds BLAKE3 compressions and the values that connect them. Each circuit has an *id*, and a *slot* for each *child* proof that it verifies. It runs the whole verifier on the child, except for the evaluations of the child's matrices, which it leaves as unchecked *claims*. It then *folds* these, with the one claim that each child carries, into a single claim of its own, called its *accumulator*. Only the verifier at the top, outside any circuit, evaluates an accumulator.

| Ids | Names | Job |
|---|---|---|
| 1, 2, 3, 4 | `hs`, `up`, `hv`, `bd` | build a *cache* of facts about the chain's history |
| 5, 10 | `pay`, `val` | spend, with a proof about history or with a cache |
| 8, 9, 11 | `null`, `sgx`, `rl` | check the first signatures; check one more; check the last and attach them to spends |
| 6, 7 | `mg`, `mv` | merge two proofs; reorder or drop payments |
| 16, 17, 18, 19 | `wr`, `wc`, `dn`, `imp` | merge many proofs in a larger format, and return to the usual one |
| 65 | `seal` | make the final proof, which goes in a block |

A stamp waits in the mempool as a mergeable proof, of id 11 if it covers one payment and of id 7 if it covers several. Ids 16 to 18 are *wide*: they lay out a compression differently and have their own protocol. The rest are *narrow*.

Every narrow circuit but `seal` has a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a prover who knows a hash preimage of a public constant may claim any output. Nobody generates a secret for it, but whoever found a preimage could forge proofs.

The *registry* consists of the 16 circuit files, their *proof parameters* (such as table sizes and numbers of queries), and a file of the bit matrices that constrain one compression. The *registry key* is a hash of all these. A proof's *header* is (id, rank, registry key, output, accumulator), where the *output* is a digest of what has been proved and the *rank* is a small number that bounds the ranks of the children. The proof's public statement is the header's digest, with the id and the rank.

### The mechanical checks

The checks work by translation validation, like [those of our tower design](proof-tower-machine-checks.md), a fixed stack of four proofs. That page gives the method in full, and its section 7 credits the work that it builds on. A check runs the intended program on symbols instead of values, and looks in the file for a constraint that enforces each step. It does not have to search, because untrusted *advice* tells it where to look. For the step $z:=ab+c$, the advice names a linear form $e$ in the table's entries and a constraint, and the check confirms that this constraint reads $ab+c=e$. Then $e$ has the value $z$ in every satisfying table.

The main check is [`recAll`](../../lean/shared/recursive-ledger/RecursiveGate/Ends.lean). It is a Boolean function of the ledger's parameters, the registry key, the file of bit matrices, the 16 circuit files and the advice. The proof parameters are constants in Lean, those of the 81 kB variant (`shpBuilt`). The check is a conjunction of five kinds of test.

1. *The key.* The files are well formed, and the registry key is their hash.
2. *The compression.* The bit matrices, narrow and wide, are those that Lean proves to force one BLAKE3 compression.
3. *The proof parameters.* For each set the check computes a certificate that every round errs with probability at most $2^{-132}$.
4. *The recursion.* Each file holds the constraints that hash its header, verify each child and fold the claims.
5. *The ledger.* Each file holds the constraints of its relation, the signature verifier in ids 8, 9 and 11, and the verifier of the history proof in ids 1 and 5.

Theorem E also needs `svOk`, which covers the verifier inside `hv`. Both checks are taken at one choice of the ledger's parameters, the *test parameters* of section 2.

**Assumption (the checks pass).** Both checks return true on the registry, at the test parameters, with the advice used in the runs of section 3.

Theorems A to E take this, or a part of it, as a hypothesis. In Lean the files are variables, and the evidence that ours pass is a run of the compiled checks. A registry key binds the bit matrices, the circuit files and their proof parameters, since two different sets of these that pass under one key yield a hash collision (`okB_binds`). The ids that a slot allows, the hash keys and the trapdoor's constant are not advice: Lean fixes them. Some tests read no file, and the kernel evaluates several of those. In particular, each set of proof parameters has a certificate as in test 3 (`shapes`).

### Logs of hash calls

A hash-based proof opens only a few columns of its encoded table. An extractor finds the rest by looking at what the prover hashed. So the theorems speak of a *log* $\Lambda$, a set of keyed messages with their hash values, and a *run* is a transcript of the protocol whose challenges and Merkle paths all lie in the log.

The log *accepts* a header if the id and the registry key are right, the log hashes the header to its digest (under any hash key), the accumulator is true of the registry's matrices, and the log holds an accepting run of that id's protocol with true claims.

A run *names* a table $v$ if decoding what the run committed to gives $v$, and $v$ satisfies the circuit. In Lean, naming is a relation rather than a program, so nothing here bounds the time to compute it. If the log has no collision, then $v$ is unique (`Named.one`).

### From one step to a whole stamp

The theorems are about a verifier written in Lean, which can be compiled and run. Our verifier in Rust is only tested against it (section 3).

The first theorem says that proofs and folds are sound when the verifier's hash is ideal. The circuits still compute the real BLAKE3, and the registry key, the hash keys and the trapdoor's constant are fixed before the cipher is drawn.

**Theorem A (one step).** Fix the registry. Replace the block cipher of the verifier's BLAKE3 by one ideal cipher, and allow $Q$ classical queries to it, forward or inverse, by all parties together, the verifier and honest provers included. A compression takes at most one query. The log holds the keyed messages of up to 2,048 words of 64 bits whose compressions these queries have answered. Except with probability

```math
(1+2^{-256})\left(Q\,2^{-131}+2581\,Q^2\,2^{-256}\right),
```

the following hold of the log at every moment (`Gt.good`).

- (a) Distinct messages have distinct digests, and no digest is the registry key.
- (b) Every run that is accepted with true claims names a table.
- (c) If an accepted fold ends in a true accumulator, then all the claims and accumulators that went into it are true.

For narrow ids, `step1` states (b) for the verifier that reads a proof's bytes, with about $`Q\,2^{-132}+1027\,Q^2\,2^{-256}`$ in place of this bound. The bound of Theorem A [reaches 1/2](../../code/systems/recursive-machine-checks/bounds.py) a little below $Q=2^{122}$, six bits short of the aim of [profile P1](../../conventions.md#profiles-p1-and-p2). Its counterpart on paper, Theorem 3 of the proof format, reaches 1/2 at $2^{127}$. The loss is in the constant, which is 2053 plus 33 for each circuit. Most of it arises because Lean's proof bars a new digest from all 2,048 word positions of each earlier message, once for proofs and once for folds. The verifier calls BLAKE3 under public keys and reads 64 bytes from it, and that such calls can be treated as ideal is [an assumption of ours](hash-modes.md).

The second theorem involves no probability. It says that the circuits really do verify their children.

**Theorem B (what a table contains).** In a named table the compressions are computed correctly and the constraints of the circuit file hold, where a wide table is read as the advice directs. These compressions form a log of their own, which hashes a header to the digest in the table's statement. Suppose that this header has the right registry key. Then each slot holds a child of an allowed id, with the same key, whose run is accepted on the table's log provided that its claims are true. If there are children, that log also holds an accepted fold, which takes all their claims and accumulators and ends in the accumulator of that header (`Gt.reads`).

The part about headers, children and the fold follows from the constraints for any compression function (`Gc.node`). Theorems A and B and Lean's verifier share one definition of the protocol, so they cannot disagree about it. We have not proved that it matches the written proof format.

To go down a whole tree, we assume that the conclusions of Theorem A hold for the real hash, at the proofs that we visit.

**Theorem C (an accepted stamp).** Let Lean's verifier accept a stamp, as a mergeable proof or as a block proof. Let $\Lambda$ be a log that meets the following hypothesis, `Loc` (in Lean, `Gt.Loc`).

1. $\Lambda$ has no collision, and holds the messages that the verifier hashed, with their real BLAKE3 values.
2. The verifier's run names a table.
3. $\Lambda$ holds the messages hashed inside that table, and (b) and (c) of Theorem A hold for its children and its fold. The same is true of the tables that its accepted children name, and so on down, and this descent ends.

Then the named tables form a *linked list*: each satisfies its circuit, and each of its children has the statement of a later table. Each has the right rank, hashes its header under the right hash key, and either has the output that its circuit computes or holds a preimage for the trapdoor (`gateL`). Moreover, the conclusion of section 2 holds on this list (`fin`, `finB`).

*Proof sketch, for the list.* The log $\Lambda$ accepts the top header, and by item 3 it contains the named table's own log. As there is no collision, the header inside that table is the accepted one, so the fold that Theorem B finds there ends in a true accumulator. By (c), each child's claims and accumulator are true. So by Theorem B, $\Lambda$ accepts each child, and by (b) the child's run names a table. Repeat until the descent ends. ∎

The hypothesis `Loc` nearly restates the linked list, since it provides a satisfying table for every accepted proof that is visited. What the theorem adds is that no child escapes verification, and that a list of satisfied circuits means what section 2 says about payments. The end of the descent has to be assumed, since ranks need not fall from parent to child. When it does end, the list has at most two more members than the log has hash calls (`Gt.size`).

The log must be one that somebody can produce. Hash collisions exist, so we expect the mere existence of a suitable log to constrain no attacker. We assume that the calls of the provers and of an efficient extractor, with no signer's seed and no new signature, are such a log. This is the *log form* of the extraction assumption in section 7 of [the proof format](../recursion/self-verifying-proof-format.md). Theorem A cannot supply it, because `Loc` asks for real BLAKE3 values, which an ideal cipher almost never gives (`loc_rare`).

### Commitments come first

[Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir in protocols where a circuit can compute the challenge hash on wires that the prover never commits to. Our circuits do compute that hash, so it matters what is fixed before the first challenge.

**Theorem D (commit first).** Take a log in the order of its calls, in which no digest appears in its own message or in an earlier one. Let a run on it name $v$. Then the statement and the first Merkle root are hashed into the first challenge that the verifier reads, and so is the header, if the log holds it. The root, the values sent with it and the earlier calls fix a short list of tables that contains $v$. Every wire of every compression in $v$ is a fixed XOR of bits of $v$ (`first`).

Likewise a fold's first message fixes its children and claims before any of its challenges, provided that the log has no collision and no call whose digest is the registry key (`first_fold`).

With the ideal cipher of Theorem A, the conclusion about runs rarely fails (`first_run`), and both provisos for folds are clause (a) there. [Our account of what is hashed before each challenge](../recursion/recursive-build-census.md) gives the first bound and the sizes of the lists, at most 979.

Hashing the statement avoids the weak form of Fiat–Shamir, which [Dao, Miller, Wright and Grubbs](https://eprint.iacr.org/2023/691) study in modern proof systems. The attack above is on the strong form, so the clauses that bear on it are those on the root and the wires. Theorem D describes the protocol's structure, and we do not prove that this structure rules out such attacks. It also leaves out the inner proofs that we turn to next, whose Keccak rounds are uncommitted (section 6 of [their analysis](../short-proofs/recursive-inner-proofs.md)). For these, `firstH` puts the statement, the mask and the first tree before every challenge, under a further check that [our files pass](../../code/recursion/recursive-build-census/first.out).

### History

The chain is divided into *epochs*, and a note has a different *nullifier* $\mathit{nf}(f)$ for each epoch $f$, which a spend in that epoch would publish. The values published in a closed epoch form a sorted Merkle tree, its *epoch tree*. A spend is proved against an *anchor*, a digest of the chain's state in some epoch $e$, and can later be *lifted* to a newer anchor. If the note was created in epoch $\mathit{born}$, the spend must show that $\mathit{nf}(f)$ is absent from the tree of each epoch with $`\mathit{born}\le f<e`$.

Two *inner proofs* do this work. A *history proof* is made with the note's key and verified inside `pay` or `hs`. A *service proof* is made by a *sync service*, a helper that lacks the key, and verified inside `hv`. Any prover may choose `val` and take its facts from a cache, so a theorem has to cover both routes.

**Theorem E (history).** Take a linked list of tables under a block proof. Take a log of the inner proofs' hash calls that holds those made in the tables of ids 1, 3 and 5, and suppose that the inner proofs decode on it: in any table that satisfies the verifier of either one, with calls from this log, the accepted run decodes to a witness. If the log holds only real calls, each once and with its real value, there is only one such witness (`decoded`). Fix a chain of Lean's ledger model, at the test parameters, in which every epoch tree fits within its depth. Then at least one of the following holds (`absent`; `logs` applies it to the list of Theorem C).

- Two headers in the tables collide, or a table holds a preimage for the trapdoor.
- Among the hash calls read from the tables, the decoded witnesses and the chain, two collide or one gives 0. These are calls of BLAKE3 and TurboSHAKE128, and steps of keyed BLAKE3 chained from one constant. The TurboSHAKE128 calls are well formed, those of the chain for up to $2^{24}$ epochs, and distinct well-formed calls have distinct inputs (`lanesQuad_inj`).
- Consider any table of id 5 or 10 on which the spend relation $V$ of section 2 holds, at an anchor of epoch $e$ that the list lifts to an anchor of the chain. For each of its spends and each $f$ with $`\mathit{born}\le f<e`$, the tree of epoch $f$ does not contain $\mathit{nf}(f)$.

Here $e$ is the epoch of the spend's own anchor, before any lift. The theorem does not bound how many epochs a lift may cross, and epochs from $e$ on are left to the ledger's rules.

As before, the hypothesis on decoding is proved only in the ideal model, for each inner proof separately. With an ideal cipher and $Q\le 2^{131}$ classical queries, it fails with probability at most $`(1+2^{-256})(Q\,2^{-b}+Q^2\,2^{-257})`$, where $b=160$ for history proofs and $b=140$ for service proofs (`rare`). For history proofs this holds without the checks (`rareH`). The bound passes 1 near $Q=2^{128.5}$, so the limit on $Q$ costs nothing. Theorem E needs both kinds to decode on one log. The two events concern the same cipher, so their bounds add, and [the sum](../../code/systems/recursive-machine-checks/bounds.py) passes 1 near $Q=2^{128}$.

## 2. What an accepted stamp says

We wrote the relations out plainly in [a short Lean file](../../lean/systems/recursive-machine-checks/PlainWords/PlainStatements.lean) that this section follows.

A payment is a *bundle* of spends and outputs, laid out in *groups* of four. Each group must meet two relations. The *spend relation* $V$ says that the spent notes lie under the anchor, that the published nullifiers and commitments are the right ones, and that the values are carried into a running sum. The *signature relation* $S$ says that the account that owns the notes signed the transaction.

Clauses V1 to V8, S1 and S2 are those of Appendix B of [the tower design's checks](proof-tower-machine-checks.md), whose notation we keep. Words have 32 bytes, $H_t$ is BLAKE3 under the tag $t$, and $\langle\cdot\rangle$ packs numbers into a word. To *climb* is to hash up a Merkle path. $\Gamma$ is a list of hash calls, in which the conclusion will look for collisions. The new clauses are these.

- **Picks.** $V$ hands its questions about history to the history proof or the cache through eight *ports* $(\mathit{on},\chi,\ell)$. A port with $\mathit{on}=1$ asks that the nullifiers derived from the key $\chi$ be absent from epochs $\ell$ to $e-1$. Every spend with $`\mathit{born}<e`$ picks a port, and a picked port has $\mathit{on}=1$, the spend's own $\chi$, and $\ell\le\mathit{born}$.
- **S3′ (signatures).** The account key is $`\mathit{avk}=H_{192}(\langle\mathit{th},1,4\rangle,\mathit{root},\mathit{hv})`$, where $\mathit{th}$ is the threshold and $\mathit{hv}$ is a free word. At least $\max(\mathit{th},1)$ keys climb 4 steps by $`H_{193}`$ to $\mathit{root}$, from distinct *seats*, or positions in that tree, in any order. Each is first hashed by $`H_{194}`$ with a free word, the token key of Appendix A of [the specification](recursive-design-specification.md). Each has a valid signature on $`H_{20}(\mathit{tx},\langle\mathit{lo},\mathit{hi}\rangle)`$, a hash of the transaction id and the range of groups in S2. The scheme is [our hash-based signer](../signing/recursive-hash-signer.md), with 77 chains and 24-byte values. The calls for $\mathit{avk}$ and the paths are in $\Gamma$.
- **Lift.** An anchor $\alpha'$ lifts to $`\alpha=H_{17}(e,\mathit{rt},\mathit{hist},\mathit{sp})`$ if it climbs 14 steps by $`H_{19}`$ to $\mathit{sp}$, a root over recent anchors. Lifts can be chained, and an anchor lifts to itself.
- **Words.** Each group gives two words, the digests of the public parts of $V$ (without the anchor) and of $S$. A bundle hashes these in pairs by $`H_{1031}`$, level by level, with a lone word moving up, until one word is left.
- **Output.** The header's output is $`H_{27}(y,\alpha)`$. For a single bundle, $y$ is its word. For several, $y$ starts at 0 and becomes $`H_{1034}(y,\text{word})`$ for each bundle in turn.
- **Check,** for the stamp of a block. The groups and transaction ids are computed from the bodies of 1 to 4,095 nonempty bundles, under one anchor $\alpha\ne 0$. The groups' words are distinct and nonzero. The proof has 59,840 bytes, and the verifier accepts it for the keyed hash of the header (65, 3, registry key, output, accumulator). The accumulator is the proof's first 165 words of 64 bits.

Lean proves these clauses equivalent to those of its ledger model, for up to 16 signers and with the history part of $V$ left to Theorem E (`model`).

**Conclusion of Theorem C.** At least one of the following holds.

- Among the headers of the stamp and its tables, two collide, or a table holds a preimage for the trapdoor.
- Two calls of $\Gamma$ collide, or one gives 0. Here $\Gamma$ is a function of the tables and the statement, and its distinct calls have distinct BLAKE3 inputs (`inputs`).
- For every group, $V$ and Picks hold on a table of id 5 or 10, at an anchor that paths in the tables lift to $\alpha$, and $S$ holds on a table of id 11, with its signatures taken from the tables of ids 8, 9 and 11.

The theorem `fin` starts from Check. The theorem `finB` starts from the bytes of a statement and of a mergeable proof or a block proof, and applies to any groups of four actions that hash to the statement's words.

The witnesses and $\Gamma$ are read off the tables by *decoders*, which the advice fixes. So the conclusion is meaningful only for fixed advice, as in the Assumption. $\Gamma$ includes calls from unused parts of the tables.

### What the clauses leave open

Only the words in Check tie a group's $V$ to its $S$. Check limits the number of bundles but not of groups, and it passes a body that publishes more than four pairs of values per group, which a rule of the ledger forbids. The running sum is taken modulo $2^{64}$, so it balances in the integers only under the ledger's limit on the size of a bundle. The keys in S3′ need not differ, only their seats. S3′ reads $\mathit{th}=0$ as 1, although the circuits refuse it. The ledger model checks the stamps of blocks only, so mergeable proofs are covered by `finB` and not by `fin`.

### The test parameters

The test parameters (`testCfg`) are the values that §16 in Appendix A of [the specification](recursive-design-specification.md) gives for this variant: epochs of $2^{12}$ blocks, groups of four actions, up to 4,095 actions in a bundle, 16 signers, eight ports, a history table of 16,384 rows (room for 16,383 reads of depth 13), and a *lag* of 511, the number of blocks for which an epoch is left to settle. To these they add the constants of a test network. Its number is 1, and its hash keys are derived from test strings. The circuits hold these constants, so another network has other files and another registry key. `recAll` takes the network's number as an argument, while `svOk` fits this network only.

Some of the parameters appear in no constraint: the limits on a block, the number of signers and the lag. The number of signers enters `model`, and the chain in Theorem E depends on the lag.

## 3. What is read, trusted and tested

### The text to be read

Lean's kernel checks the proofs, but a person has to check that the theorems say the right thing. That means reading the definitions behind their statements, in [this page's folder](../../lean/systems/recursive-machine-checks) and [the shared library](../../lean/shared/recursive-ledger) that it imports. They fall into four parts.

| Part | Contents |
|---|---|
| I | The plain relations and the signer; the cipher and logs; the registry, acceptance and the fold; the statements of B, C and D; history for id 5 |
| II | The decoders, and the functions that read headers, children and runs from a table |
| III | The protocols, extractors and proof parameters; the rest of history, and the statement of E |
| IV | The ledger model |

The mechanical checks and the code of Lean's verifier appear only as hypotheses, so they need not be read. The decoders must be, because a decoder that could search for a witness or a collision would make the conclusion empty. By inspection ours do not search, although two of their steps are defined by choice: a child's run, and the coordinates of bits. The statement of E names no decoder for the inner proofs. It asserts their witnesses, which the log and the tables determine.

We trust Lean's kernel and standard axioms, and for the runs its compiler, a C compiler and the programs that load the files, as in section 6 of [the tower design's checks](proof-tower-machine-checks.md). We also trust that the test parameters and the registry key are the intended ones, and that Lean's definitions of the hashes are the standard functions. BLAKE2b and Keccak come from [note 000014](../../../000014-standards/); BLAKE3 is defined here. [We test them](../../lean/shared/hash-vectors/README.md) on fixed vectors, in the kernel, and against library code on random inputs. Because the library does not reach BLAKE3's counters from $2^{58}$, such calls are compared with a compression in the test script.

### Runs

[Our prover](../../code/shared/recursive-proof/) writes the registry and the advice. It lays out the verifiers and the fold itself, and compiles the ledger's relations from the statements that the checks look for. [Short programs](../../lean/systems/recursive-machine-checks/README.md#running-the-checks) load the files and run the compiled checks, and [both return true](../../code/shared/recursive-proof/checks.out). [Further runs](../../code/systems/recursive-machine-checks/) test the checks and the verifier.

| Question | Run | Result |
|---|---|---|
| Do the checks notice a missing constraint? | [320 circuit files](../../code/systems/recursive-machine-checks/mutants.out), each without one constraint drawn at random | All are refused |
| Do they notice a fault elsewhere? | 18 sets of proof parameters with one query or one bit of grinding fewer; 60 moved entries of the bit matrices ([same run](../../code/systems/recursive-machine-checks/mutants.out)) | All are refused |
| Does the zero weight matter? | [A block proof forged](../../code/systems/recursive-machine-checks/zero_weight.out) over a child that satisfies no circuit | It passes with the zero weight and fails without; `recAll` refuses exactly the changed files |
| Does the Rust verifier agree with Lean's? | [152 stamps](../../code/systems/recursive-machine-checks/agree.out): 9 true ones, 121 altered, and 22 forced from false witnesses | Both accept the 9 and refuse the rest |
| Does the ledger model take real blocks? | [A chain of 4,625 blocks](../../code/systems/recursive-machine-checks/chain.out) whose 7 stamps use all 16 circuits | Accepted; 14 altered blocks are refused |
| Can the hypotheses on logs be met? | [A chain of 4,622 blocks](../../code/systems/recursive-machine-checks/instance.out) with 5 stamps, and the tables and 196 million hash calls behind its 34 proofs and 8 inner proofs | The test passes; it fails with one bit of a table changed, or one call left out |

When we plant faults, we keep the advice and skip the comparison with the registry key, except that the files that carry the zero weight get advice and a key made for them.

The last run tests the hypotheses of Theorems C and E. A further mechanical check reads the provers' tables, rebuilds every Merkle tree and looks up every hash call. If it passes, `Loc` holds on the log of those calls for each block proof that it read, and the inner proofs decode on that log (`one_calls`). Honest provers hand over their tables, so no extractor is involved. The run shows that the hypotheses can be met, and says nothing of an attacker's proofs.

### On to the ledger

Section 8 of [the proof format](../recursion/self-verifying-proof-format.md) carries the argument from one stamp to a chain. Its theorem `rec_chainP` says that accepted blocks give a safe ledger, a collision, a zero output or a preimage, under a larger mechanical check (`mixAll`, which implies `recAll`) and hypotheses like those of Theorems C and E. On the test network with one branch, `mixAll` follows from `recAll` and `svOk` (`mixAll_test`). The theorem treats one line of blocks from genesis, with constant issuance, signing devices that follow their rules, and the design's own transparent pool, which holds the public coins. A block there holds the BLAKE3 digest of each block proof, and the validator fetches the proof from a store that the theorem takes as given. To say whose funds are safe, the theorem takes a list of honest parties' notes and devices. Its decoded witnesses may list any large enough number of history reads, and nothing else in the conclusion depends on that number (`cap_free`).

For one given chain, the hypotheses can be tested. One test joins `mixAll`, the validator, the check on tables and a search for collisions among all the calls that the conclusion can name. If it passes, the hypotheses of `rec_chainP` hold on that chain (`chain_met`), those of `fin` hold for each block proof of 59,840 bytes, [the size at 81 kB](../../code/systems/recursive-machine-checks/chain.out) (`fin_met`), and the listed notes and the transparent pool are safe, up to a collision or a zero of SHA-256 among the pool's calls (`chain_safe`). It passes on the chain in the last row of the table above, with 13 notes listed, of which 8 are spent, and [on such a chain at 128 kB](../../code/systems/recursive-machine-checks/instance-cube-root.out). So on these two chains that safety is proved, trusting Lean's compiler.

Because the test lists no device's run, the hypotheses on devices are untested, and a spend of a listed note counts as authorized if the tables verify enough signatures on it. Since it starts from block proofs, it does not show `Loc` for a mergeable proof given to `finB`.

All of this is about soundness. No theorem here builds tables from a true statement, and hiding and the security of the signatures are separate questions. The variants [on plain BLAKE3 calls](hash-modes.md), and for [signing and proving in either order](../keys/either-order-under-recursion.md), have other circuits and are not covered.
