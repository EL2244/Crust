# What Lean checks for the prime design

Suppose that every proof on a chain was built by the rules. Are the rules then enough to keep the money safe? We ask this of the [prime design](prime-design.md), which keeps the layout of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, and moves its sums and shielded signatures inside a hash-based recursive proof. Much could go wrong: strangers merge proofs and drop parts of them, validators look for double spends in recent history only, and the computer that drives a signing device may lie to it.

We wrote the proof's steps, the validator and the device as [programs in Lean](../../lean/systems/prime-lean-checks/README.md), and for this model the answer is yes. Unless the hash or the signature scheme visibly fails, the shielded pool creates no value, no *note* (a hidden coin) is spent twice, and an account whose keys are safe loses no more than was approved. Two further theorems carry this out to the device's screen and down to the constraints of circuits. All three assume that witnesses can be extracted from the recursive proofs. Lean's kernel also runs chains that meet the hypotheses of the first two at the design's parameters, and attacks that defeat 21 weakened variants of the rules. A fourth theorem, on separate and simpler models, gives a restricted form of privacy. Attackers are classical throughout.

## The idea: keep a log

We would like to prove that the ledger is safe unless the hash has a collision. But every hash that compresses has collisions, so that would be true of any ledger. Following [Rogaway](https://eprint.iacr.org/2006/281), we have the theorem say where the collision is.

Our programs therefore reach the hash and the signature test only through calls that are written to a *log*. Both functions are arbitrary, as is the one that checks proofs. Suppose that a note is made with value 5, and that its commitment is later opened and spent with value 50. The step that made the note hashed one opening, and the step that spent it hashed the other. Both calls are in the log with the same output, and sorting the log finds them.

The safety theorems all have this shape. Either their claims hold, or the log of this very run holds one of two things.

- A *collision* is two different calls with one output. We count an output of zero as a collision too, since the design uses zero to mark an empty slot.
- A *forgery* is a signature that passes under an uncompromised key, on a message that no device signed with that key.

The two calls in our example happen inside proofs. A validator sees only a *stamp*, which is a proof together with the values that it covers. Behind the stamp should stand a *derivation*: a finite list of valid steps, with their witnesses, that yields the stamp's statement. Once again mere existence tells us nothing, since a derivation could be built on collisions that nobody knows. So we make the assumption that [recursive designs usually make](../../07-recursion.md).

**Assumption (extraction).** An efficient extractor, given the programs and randomness of all provers and the devices' replies, hands over a derivation of every stamp accepted since genesis, at any depth of recursion. It uses no device's seed, and asks no device for a new signature.

The clause on devices is a real condition, since [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction from a prover who calls a signer cannot hold for every signature scheme. The extractor is not in Lean, and we put no number on its running time or its probability of failure. The theorems take its output as an input, and if even one stamp is missing they say nothing. A program that finds a collision or a forgery runs the attacker, the honest hosts, the extractor and then the logged programs, so the hash and the signatures must resist a program of that size.

The assumption carries a great deal, since sums, set tests and shielded signatures are all checked inside proofs. But it speaks of each stamp by itself. What Lean adds is that valid steps and the validator's checks together keep a whole chain safe.

## The ledger

An account has a list of up to 16 distinct keys, of which $t$ must sign. A key lives on a *device*, which takes its requests from an untrusted *host*. The steps count places in the list, so one signature under a repeated key would count twice, and the device refuses such a list. An *approval* is the user's consent on the device, and the model records what each approval covered, including the amount that leaves the account.

**Theorem 1 (the ledger).** Take a chain that the Lean validator accepts from genesis at the design's parameters, and a derivation of every stamp on it. Take any list of addresses, any set of keys to be called uncompromised, and a list of all the approvals made with those keys, each of which the Lean device accepts. Run the validator, the derivations, the approvals and the computation of the addresses, all with one log. If the log holds no collision, then each mined transaction opens to the notes that it spends and makes, and:

1. *Supply integrity.* The unspent notes are worth exactly the net amount that transactions have moved into the shielded pool.
2. *Single spending.* No note is made twice or spent twice, no commitment is published twice, and each spent note was made in an earlier block.
3. *True records.* Wherever an approved spend or output is mined, it spends or makes the note that the device recorded.
4. *Spend authority.* Suppose that the log holds no forgery either, and that fewer than $t$ of an account's keys are compromised. Then every transaction that spends a note from one of the account's listed addresses was approved on one of its uncompromised devices, and takes no more from those addresses, net of change, than that approval recorded as leaving.

This is the statement `Safe`, which is part of the Lean theorem `PrimeDesign.main`.

**Forgeries.** A forgery voids claim 4, and Lean does not bound its probability. The signature test's own hash calls are not logged, so a signature that passes through a collision among them counts as a forgery. The run needs only what the devices export, their public keys, upgrade words and viewing roots, so a reduction to forgery can compute it with no signing secret. On paper, Proposition 3 of [the device's page](prime-device-spec.md#two-builds-of-the-signer-disagree) bounds forgery under the default signer's keys on uncorrupted devices, if each key signs a limited number of messages exactly as specified. It loses a factor of the number of keys, and here its attacker includes the extractor. Keys for coins rest on the security of SLH-DSA over many keys.

The set of uncompromised keys is arbitrary. If we take it to be the safe keys of one account, then only a forgery under those keys voids the claim for that account. The set may be named after the chain is made, so the attacker can choose whom to compromise as it goes, and a key counts only if it is still safe when the run ends. For a key that is lost along the way, we stop the run just before the loss and extract there. The theorem then covers the chain as it stood, and not a fork made afterward.

Approvals cannot be revoked. A host can withhold one and have it mined later, up to its last block height if it has one, and even against a note that is made after the approval. An owner who approves a replacement in the meantime may *pay twice*, settling one debt with two valid payments.

**Single spending rests on the transparent coins.** A note's commitment hashes the id of the transaction that makes it, the txid, so we need txids not to recur. The validator therefore makes each transaction with a spend or an output use something up: either a transparent (public) coin, or value from the shielded pool. An empty transaction's txid can still recur, so its one note, the change from its fee, also hashes an *epoch*, a period of 4,096 blocks.

This works only if a transparent coin's id is never used twice. The validator of Theorem 1 tests that over all of history, and takes the coins' amounts as transactions state them. Lean also proves, under the same hypotheses, that a validator may keep the set of unspent coins, replayed from genesis, in place of the old ids (`Free`). The proof is an induction along the chain. A new coin's id hashes its txid and its place, and a coinbase's id hashes the height. As long as no id has been used twice, a txid with outputs does not recur, so no id is made twice and a spent one does not return. Coins and notes together then stay within a given schedule of issuance (`Coined`). Without the coin set nothing bounds inflation, since a transaction can name a coin that was never made. A validator that keeps neither the coin set nor the old ids can accept the same payment twice.

**How likely is a collision?** Let the hash be a random function with 256-bit outputs, and let the attacker output all the inputs of Theorem 1, derivations included. Suppose that the attacker and the run together make at most $q$ queries, repeats included, on at most $n$ words of 32 bytes in all. Then the probability that the log holds a collision is at most

```math
\frac{q(q+n+1)}{2^{256}}+\frac{2^{15}q}{2^{192}}.
```

Forgeries aside, so is the probability that a claim fails on an accepted chain whose stamps all have derivations. The second term pays for an option in the model, a randomized test that two multisets are equal, which can pass by accident. The design compares them exactly, so at its parameters that accident never happens. This bound (`Rare` and `Joined`) covers Theorem 1 alone. It is evidence about the rules rather than a security level, because extraction concerns circuits that compute the hash, and no circuit computes a random function.

**Extensions.** Under similar hypotheses, the claims survive upgrades to new circuits for the same steps (`Keys`). They hold for a pruned validator, which keeps about two epochs of history and can undo recent blocks, provided that the coin set, replayed from genesis, accepts its chain (`Stands`). And if an account meets the conditions of claim 4, no outsider can block a note that it has approved by publishing the commitment first (`Unblocked`). Theorem 1 also holds if old epochs are indexed by proofs, as in the [builder variant](prime-consensus-rules.md), rather than sorted by validators (`PrimeDesign.dial`). The variant uses the randomized test, so an accidental pass is a further exception there. In that theorem notes still hash their txid, so it does not cover the variant's own rule for making notes unique, which that page treats on paper.

## What the screen shows

Theorem 1 speaks of what a device records, but an owner sees only its screen. The design's default device shows a line for each payee, the transparent outputs, one number for the fee, a last height, and a short name for one of the inputs. It also checks the *memo*, the encrypted data from which wallets later find their notes.

**Theorem 2 (screens).** Under the hypotheses of Theorem 1, take any of the listed approvals that were made on the default device. Add to the log the calls that compute their screens and the payees' addresses. If the log holds no collision, then each such screen is true of any mined transaction that carries the data signed on it:

1. The transaction makes one note for each payee's line, with the address and value shown. All its other new notes go to the account's own change addresses.
2. Its transparent outputs are those shown, the miner takes at most the fee shown (with transparent inputs worth what the transaction states), and it is mined no later than the height shown.
3. A simplified scanner finds each new note of nonzero value for its owner, provided that the memo's KEM ciphertexts decapsulate correctly.

Moreover, of all the transactions whose screens show the same short name, the chain holds at most one.

This follows from `PrimeDesign.screens`. Lean's statement also excepts forgeries, for the sake of a further claim: whatever moves a note of an account as in claim 4 of Theorem 1, or a coin under an uncompromised key, has an approval. The claims above do not need the exception. Neither they nor the run read the set of uncompromised keys, and if we take it to be empty then nothing is a forgery.

The claim on short names gives a careful owner a way to avoid paying twice, which is to approve a retry only if it shows the same name as the first attempt.

The theorem ends at the screen. The owner must still read it, notice a last height that is too far off, check addresses by some route other than the host, and check the threshold and the keys when an account is set up. The device's optional modes, such as joint payments and undated approvals, are outside Theorem 2.

The model shows every word whole. The specified device cuts two kinds to 64 bits of a PRF under a key from its seed: a single account's names for inputs, and the name of a shared account. A clash of these is one more exception there. Among $s$ names shown under one seed, two different inputs or accounts share one with probability [at most](prime-device-spec.md#the-game) $s^2/2^{65}$, plus the advantage against the PRF.

Claim 3 depends most on the model, whose memo and KEM are simplified so that every field is one word. The specified scanner tests more, so it finds less, and can miss very small notes. No scanner looks for transparent change. And with [opaque memos](prime-device-spec.md), which a device signs unread, a malicious host can leave notes where their owners cannot find them.

## Honest payments go through

A validator that refuses every block satisfies Theorem 1, so we also prove that the ledger can be used. On any chain that the validator accepts, and barring collisions, one fixed host program turns a valid approved payment into a derivation and a block. The validator accepts that block next, if its proof check accepts the stamp that the host derived. The host can also merge and regroup stamps, and pack them into blocks (`Live`). A service that holds no keys can list the steps that prove an old note unspent (`Synced`).

An unspent note of a one-key account can also be *swept*, that is, paid back to its owner less a fee, even through the default device (`Ready`, `Lands`). This needs some side conditions, chiefly that the new commitments are not on chain already.

These results stop at derivations, and do not say that the circuits can turn them into proofs. They assume that no commitment or nullifier of an old note is the all-ones word, which ends an epoch tree. In the first blocks of an epoch, while its anchors are barred, they serve only notes of earlier epochs, at an anchor of the previous epoch. None covers a host that proves at a barred anchor and waits, as G4 of [the device rules](prime-device-spec.md#the-hosts-duties) asks.

`Live`, `Synced` and their counterparts for the device (`Sweeps`, `Takes`) state that some host works for every hash, or logs a collision. At one fixed hash, a host that began with two colliding calls would satisfy them too. Hence their bearing on the design's hash depends on the hosts that the proofs supply. These hosts are short programs without such calls, listed in [the folder's README](../../lean/systems/prime-lean-checks/README.md#scope).

The host ignores the coin set, and it reads the whole archive of published values, so old notes are frozen if nobody serves that archive. We have no general theorem that leads from finding a note to spending it, or that takes a payment to someone else through the default device and into a block. One of the runs below does both.

## Down to the circuits

A real extractor would not return steps. It would return *tables*, assignments that satisfy a circuit's constraints, and one missing constraint could let a table stand for an invalid step. [Pailoor et al.](https://eprint.iacr.org/2023/512) detect such underconstrained circuits automatically, and [Liu et al.](https://eprint.iacr.org/2023/547) and [Coglio et al.](https://eprint.iacr.org/2023/1278) prove circuits correct against specifications. To close the gap here we wrote a mechanical check of the circuits. It is a Lean program that reads the circuit files, the fixed data that a verifier uses, and searches their constraints for those that each step needs.

**Theorem 3 (circuits).** Take circuit files that pass the check. Let the hash agree with theirs on the calls that they can make and on the one that hashes an account's viewing root, and let the signature test accept whatever theirs does. In Theorem 1, replace the derivations by a finite list of satisfying tables, with a table for each accepted stamp, in which the public values that a table expects of a child proof are those of a table later in the list. Add to the log the tables' own calls, and those that hash the proofs' statements and a few constants. Then the conclusion of Theorem 1 holds, where a collision may also be one between two messages, or two statements, that the tables hash.

This is `PrimeDesign.CircuitLink.whole`. The 13 circuits of [our prover](prime-measured-costs.md) pass the check, in [a run of compiled code](../../code/systems/prime-measured-costs/rows/lean.out). So this is tested and not proved: it trusts the Lean and C compilers, the program that loads the files, and that the files checked are all and only those that the verifier accepts. In the same run, all 171 tables of an honest chain satisfy their constraints and link up as the theorem asks. The run tests each compression by its result, where the theorem asks for the bit-level constraints that force it.

The check reads only the constraints that express the steps, which are [a quarter](../../code/systems/prime-measured-costs/rows/files.out) of those that connect the compressions. The rest verify and accumulate child proofs, and circuits still pass when those are deleted. So everything that ties a proof to a table, the proof system included, stays inside the assumption of extraction. [The corresponding theorem](recursive-design-theorem.md) for the [recursive design](recursive-design.md), whose proof system this design borrows, reads the verifier too, for one level of recursion.

Theorem 3 transfers Theorem 1 only. The coin set with its bound on issuance, the extensions and the screens are not transferred. The txid is taken from the model, because it is computed outside the circuits. Finally, the only signature scheme the check recognizes is [the hash-based one](../signing/recursive-hash-signer.md) that the design specifies.

## Privacy

In our [privacy game](../zero-knowledge/privacy-game.md) the attacker gives honest wallets pairs of instructions, and guesses which side of the pairs was run. We prove privacy only after adding *clauses*, restrictions on the attacker that each concede one or more leaks. The basic model needs three, each because the attacker can see a wallet refuse an instruction.

- A payment's inputs have several owners on both sides, or on neither.
- A payment is proved again only up to the last epoch that its approval allows, which is hidden.
- Fees, and the note that pays them, stay within their cap.

**Theorem 4 (privacy).** Take any of [the four Lean models](../../lean/zero-knowledge/privacy-game-proofs/README.md) below, with ideal proofs and a random oracle that has $N$ outputs. Under the added clauses, a classical attacker's advantage is at most $4QZ/N$, where $Q$ and $Z$ are explicit in the number of wallets and in the number and size of the attacker's queries and instructions. For $N=2^{256}$, $2^{32}$ wallets, $2^{64}$ queries and $2^{30}$ instructions of size $2^{12}$, this is at most $2^{-93}$ (`figure`).

The size $2^{12}$ applies to queries too. The figure $2^{-93}$ is for the last two models in the table, and the first two give $2^{-101}$. For the last two, [we compute](../../code/zero-knowledge/privacy-game-proofs/prime_bounds.out) $2^{-29}$ at $2^{128}$ queries. Their bound grows as the square of the number of instructions, and then faster: at $2^{64}$ queries it is $2^{-69}$ for $2^{40}$ instructions, and it passes 1 by $2^{58}$. At one instruction for each payment, and 910 payments every 75 seconds, $2^{30}$ is under three years.

These figures belong to the models, where every random word has 256 bits and collisions among the attacker's own queries cost nothing. The specified memo has [a public nonce of 16 bytes](prime-device-spec.md#addresses-and-memos). It repeats among $2^{30}$ plans with probability about $2^{-69}$, and a repeat shows whether two memos come from one account.

| Model | Added clauses | Lean theorem |
| --- | --- | --- |
| Notes are delivered off chain | The three above | `PrimeOpaque.counted` |
| The same, with change on every payment | Three: the third now says that a payment's fee never changes | `PrimeChange.counted` |
| Memos are on chain | The three above, and a fourth if addresses share keys | `PrimeInBand.counted` |
| Memos are on chain, and built for the default device | Six | `PrimeChecked.counted` |

The last two models use ideal encryption, in an altered game whose own clause on memos we do not count. The last leaves out padding and the device's tests. The first three counts give every transparent coin to the attacker, and rise by [one clause](prime-transparent-spec.md) if honest wallets spend coins too. All four counts shift the game's epochs by the lag between the chain's tip and the block that wallets prove against. Without that shift the first and third theorems take one more clause, and the other two do not apply.

Counted alike, the recursive design needs five clauses against these three, though it is not proved in these notes that five suffice (Appendix C of the game's page). One of its two further clauses concerns payments with no input, which the prime design never mines either. So the only real gain is to drop the other, on 40-year-old notes.

No proof ties these models to the ledger's, and they are much further from the design. Signatures, proofs about old notes, balance and the txid do no work in them, and we have not shown that the theorem would notice a bad rule on txids, fees or last epochs. Their wallet is idealized: it keeps all its state and proves from the whole chain, and in the basic model it never adds change, abandons a payment or guards a retry. Theorem 4 does not cover the wallet that the design specifies, the default device, real proofs, or the game's own attacker, who may turn quantum after its last move. Realistic wallets need more than three clauses, since each further reason to refuse a request can leak.

## How far the model can be trusted

Lean's kernel checks the proofs, which use only the three standard axioms. It cannot check that we wrote down the right statements.

**Is the model the design?** It has half of [the ledger rules](prime-design-rules.md) in full and a third in part, and about half of [the device rules](prime-device-spec.md). Those pages say what is missing. It simplifies the txid and the transparent pool, and reorders one hash's arguments. By our reading, the specified validator otherwise accepts nothing that the Lean one refuses, apart from options and shared transparent coins, and a test against our implementation agrees (Appendix B of [the design](prime-design.md)). Block headers, fork choice, relay, time locks, changes of rules, faulty circuits, hardware faults and timing are all outside the model. [Two thefts that the device rules answer](prime-device-spec.md#attacks-that-shaped-the-rules) fall outside the hypotheses, since one gives the thief $t$ keys and the other makes forgery possible.

**Can the hypotheses be met?** A slip in a definition can make a hypothesis impossible to meet, and the theorem empty. So the theorems come with runs that meet their hypotheses with no collision or forgery in the log, and the kernel evaluates them at the design's parameters.

- For Theorem 1, a chain of 12,288 blocks. Coins enter the pool, one stamp covers two transactions, and a note of a 2-of-2 account is spent two epochs after it was made. A second note is still unspent after three epochs, as `Synced` requires.
- For the coin set, upgrades, pruning, merging, packing and sweeps, a chain of 13 blocks. A second run, with epochs of 4 blocks, is long enough for the pruned validator to drop old records.
- For Theorem 2, two payments through the default device. The first spends a coin, and the scanner finds its change. The second spends that change, and the payee finds the note.

These are `Witnessed` in `PrimeDesign.main`, and `Paid`, `Wished` and `Landed` in `PrimeDesign.screens`. The runs use a toy hash and a toy KEM, and their tests of signatures and proofs accept everything. That is enough for the purpose, since each run for a safety claim must still derive every stamp, and every signature in it under an uncompromised key must be on a message that a device signed. The builder variant has only the run for Theorem 1, at small parameters. For Theorem 3 the kernel has a run that meets every hypothesis but the check, on a file with no constraints. It has none on files that pass.

The model also [runs as a compiled program](../../lean/runs.txt), with toy signatures, KEM and proof check. It accepts honest chains at toy and at real parameters, which between them use every step. It refuses [all 332 attacks](../../lean/runs/NegativeVectors-file.out) of a suite, or [354](../../lean/runs/NegativeVectors.out) in the builder variant.

**Would the theorems notice a bad rule?** We weakened the rules in 21 ways, one at a time. For each variant the kernel runs an attack, at small parameters, that meets the hypotheses, leaves no collision or forgery in the log and does the harm shown. So the theorem, which Lean states for all valid parameters, is false of the variant (`PrimeDesign.fails`).

| Harm | What is dropped or weakened |
| --- | --- |
| More leaves the pool than entered | The sum of values; the range of an output's value; the path from a note's anchor to a real one |
| A note is spent twice | That a *nullifier*, the value that marks a note as spent, lies in the gap shown; that the values shown absent are the note's nullifiers; that the epochs shown clear follow one another; the validator's search for repeats; the reach of that search into the previous epoch |
| A note is stolen | The signature; the count of $t$ signers; that the signers differ; that the approving key is the note's |
| An approval is abused | The ids of old coins, with no coin set in their place (it is mined twice); the cap on the fee; the last epoch; the device's test that change goes to its own address |
| Issuance is exceeded | That a coin is held; that it has the amount stated |
| The screen is false | The fee shown is only the cap; the short name hashes the payee and not an input; the memo is signed unread |

Theorem 3 is likewise false of a check that passes every file (`PrimeDesign.CircuitLink.hollow`). These variants are a sample. The model has many more tests, and a weakening of one of them may go unnoticed. Some overlap, so that dropping one need not falsify a theorem. Further statements in Theorems 1 and 2 pin down the definitions, so that a change to one of them breaks a proof. For example, `Fair` says that the probability in `Rare` is 1 for a sure event and $2^{-256}$ for a collision of two given calls.
