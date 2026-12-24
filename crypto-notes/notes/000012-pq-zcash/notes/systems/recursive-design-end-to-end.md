# The recursive design end to end: what follows once extraction is assumed

[The recursive design](recursive-design.md) is a shielded ledger that checks sums and signatures inside hash-based proofs, which anyone can merge. Its ledger, its signer and its proof system each have their own analysis. But the ledger's theorems start from a witness for every payment, and a validator sees only a short proof at the top of a tree of merges. Do the parts add up?

The link between them is an extraction assumption: those who made an accepted proof could also hand over a satisfying assignment for every circuit below it. From this, and from further assumptions on hashes, code and users, we derive *supply integrity* (no value is created) and *spend authority* (only approved spends pass). A second instance of the assumption gives privacy for model wallets, in a modified game. The idea there is to extract from a malicious payment in the real game, before any proof has been simulated.

The results are for classical attackers and for the sixteen circuits of the design's *81 kB variant*, which is named for the size of a proof that can still be merged. They leave out the 128 kB variant, whose proof sizes follow from a different coding result, and the variants on plain hash calls, which replace keyed modes with full, unkeyed hashes (Section 8). All are argued on paper. Supply integrity and spend authority are explicit reductions. Privacy, and the liveness of proving that it needs, also rest on a heuristic and two sketches about how rarely honest provers give up. There is no number of bits, since the extraction assumption comes with none.

## 1. The idea and the results

Suppose that Alice and Bob each make a small payment, and a stranger merges their proofs for a block. The block proof then stands on a tree like this one, in which each proof verifies those directly below it. The short names are circuits.

    seal                      the block proof
      mv                      makes the block's list of payments
        mg                    merges two proofs
          rl                  checks Alice's signature
            pay               checks her notes and their sum
              history proof   shows her inputs unspent in old epochs
          rl                  the same for Bob
            pay
              history proof

The history proofs come from a second proof system, and we call them *inner proofs*. They are needed because, as in Tachyon, validators [forget the nullifiers of old epochs](../../05-sets.md), so a spender has to prove that those epochs hold no spend of the note.

A validator checks only the top proof. To apply the ledger's theorems, we have to get from there to Alice's notes and signature. For a single hash-based proof, an extractor would read the witness off the prover's queries to a random oracle. Here each circuit computes the hash that made its children's challenges, which takes us [out of that model](../../07-recursion.md). [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the model has no succinct arguments for general computations that query the oracle. So we assume extraction, as is usual for recursive proofs. Given all provers' randomness and all replies of the signing devices, someone can feasibly write out an assignment for each of the nine proofs in the tree.

That is a strong assumption, and close to the conclusions that we draw from it, since it simply rules out forged proofs. What it does not say is that the circuits and the ledger's rules check the right things. Strangers may merge proofs to any depth, drop or repeat their parts, and move them to newer states of the chain, all with satisfying assignments. We show that none of this lets them create value or spend a note without approval.

**Supply integrity and spend authority.** The merging circuits can only split and join hashes of statements that were proved below them, and the validator computes the top hash itself, from the block's payments. So, unless someone has found a collision or a preimage, every payment leads down to assignments that check it (Lemma 2), and the ledger's theorems take over. Distinct notes that are mined and unspent, as many as anyone can exhibit, stay within the shielded pool's balance (Statement 1). If signatures cannot be forged, and devices and users do their part, a note moves only when its account's threshold is met by signers who approved the spend, together with any whose keys count as the attacker's (Statement 2).

**Privacy.** A privacy proof replaces honest proofs by simulated ones. But an active attacker may copy an honest hash, such as a nullifier, into a payment of its own and watch how the wallets react. To rule this out we want to extract from the attacker's proof, and our assumption says nothing about extraction beside simulated proofs.

The way out is that the arrival of such a payment is an event of the real game, which can be recognized from the honest wallets' own data. So we bound its probability there, before simulating anything. We extract once, and the signatures tie the payment to one that an honest wallet released. In exchange, privacy comes to rest on unforgeability, and the game has to let strangers prove a released payment again at another epoch or fee.

An attacker who builds all the chains then cannot tell apart two histories that follow the game's rules and agree in what it allows to leak (Theorem 1 and Statement 3). The wallets are those of the ledger's model, with encrypted memos, and the specification's two wallets do not fit that model (Section 8).

**Liveness of proving.** If an approved payment passes its wallet's tests and the public rules, and its inputs are not too old for one history proof, then honest provers who hold its chain can carry it to a block proof (Statement 4). This needs no extraction. It rests instead on assumptions about the provers' programs. The chief one, which is close to the conclusion, is that they give up as rarely as they would with random hashes.

The circuits are those of [the proof format](../recursion/self-verifying-proof-format.md), with a test network's constants. They call BLAKE3 in [keyed modes of our own](hash-modes.md), so our assumptions are about BLAKE3 in those modes. Attackers are active but classical, because the extractor reads their randomness and the bounds on honest provers count classical queries.

## 2. Objects and assumptions

### The ledger

The rules are those of [the recursive ledger](recursive-pruned-ledger.md), which extends [the base ledger](hash-signature-ledger.md). We recall what is used here. [The safety statements](recursive-safety-statements.md) fix all conventions, and their Section 4 restates Lemmas 2 to 4, Statements 1 and 2 and Theorem 1(a) under them. In particular, *chain*, *mined* and *once* refer to one line of accepted blocks. Numbers fit their fields, and only public balances can be negative. A *word* has 256 bits.

**Notes.** A note has a commitment $cm$, a nonce $\psi$, an owner key $ak$ and a nullifier key $mk$. The chain is cut into *epochs*, and $mk$ gives the note a different nullifier in each. Validators close an old epoch into an *epoch tree*, a sorted Merkle tree of its published values. An *anchor* is a hash that fixes the tree of notes and the epoch trees at one height.

**Payments.** A payment consists of *actions*, each a spend or an output, in *groups* of four. Each group has a *descriptor*, a hash that commits to its actions and to a running sum of values. The payment's signed data have the digest $tx$. They include the descriptors and the *public balance*, the value that leaves the shielded pool for the transparent pool of public coins. A *version* is a payment as mined. To the signed data it adds an epoch, a fee, a commitment to the change, and two published words for each action, its *tachygrams*.

The signed data also hold a *memo*, which delivers the new notes to their payees, encrypted under the KEM keys in their addresses. A user checks a payee's address by its hash, or *fingerprint*.

Each group has to satisfy two relations, $V$ and $S$. The relation $V$ has eight clauses.

- V1 opens an anchor.
- V2 opens the previous group's descriptor, and V3 computes this group's. The groups form a ring, so the running sum must come back to where it began, and the payment balances.
- V4 ties the source of new nonces to a *ground*, which is a spent $cm$ or a transparent input.
- V5 bounds the values, the fee and the epoch. It also fixes the change, whose nonce is the last descriptor.
- V6 fixes the tachygrams. A spend shows two nullifiers, and an output shows $cm$ and $\psi$.
- V7 finds each spent note in the tree of notes, and V8 shows its nullifiers absent from old epochs. It does so by *reads*, each a Merkle path to the gap of an epoch tree in which a nullifier falls, and it caps their number.

The relation $S$ opens all of the group's $ak$ to one account, and says that a quorum of that account signed $tx$.

**Blocks.** Each instance of $V$ or $S$ is hashed to an *item*. A *stamp* is a list of versions under one anchor of the chain, with one proof for all of them. Validators hash its items and its anchor to its *root*. Their rules N1–N8 test sizes (N1), anchors, epochs, repeated words, proofs, the transparent pool, expiry, caps and outflow. The rules and circuits in force at a block are its *branch* (a *row* in the recursive ledger), and an upgrade starts a new one.

The recursive ledger is analyzed without real proofs. Its rule N5′ asks instead for a *derivation* of each root: a finite list of steps of the block's branch, each acting on earlier outputs. A *pay* step makes an item from a witness of $V$. A *mix* step can count signatures, make an item from a witness of $S$, split and join hashes, and *lift* them to a newer anchor. Other steps keep optional *caches*, which carry facts of absence forward so that V8 need not be proved afresh. A *sync service*, which holds no key, can help to fill them.

**Counting value.** The pool's *balance* is the value minted into it, less the public balances and fees of the mined versions. A *mint* is a note that validators hash into the tree themselves, from its id, owner word and value in the clear. A note is *opened* if the adversary writes it out, with the keys that hash to its address, so that anyone can compute its $cm$ and $mk$. It is a *leaf* if its $cm$ is in the tree. It is *credited* if it is a leaf and also unspent: no version on the chain, however old, has an action whose first tachygram is the note's nullifier for that version's epoch.

**Breaks.** A list of hash calls is *clean* if distinct calls have distinct, nonzero values. Otherwise it holds a *break*: a collision, or a preimage of zero. The ledger's theorems on supply and authority each name a list of calls, and hold unless it has a break.

### Wallets

A wallet has two parts. The *host* holds the view keys. It *plans* a payment, which fixes the signed data, and it proves and *releases* versions of it. The *device* holds a seed. In a *run*, it recomputes the descriptors from the notes that it displays, checks the request, and signs if its user approves. We write D1–D5 for all its checks in the recursive ledger: D1, D2′, D3–D5, and the test of a MAC that the device issued when it enrolled in the account.

An account is a *roster* of *seats*, each with one signing key, and a threshold $thr$. Some seats count as the adversary's. A seat is *lost* unless its keys are those that a device gave out for one account, the device was never corrupted, and the adversary never took that account's secret. The keys meant are the signing key and the token key of Section 3 of the recursive ledger.

### The proofs

A *circuit key* (the proof format's *registry key*) is a hash that names the sixteen circuits. Each circuit has an *id*, a *rank* that bounds its children's ranks, and a *slot* for each child proof. A *table* is an assignment to a circuit's wires. A *recursive step* is a proof for one of these circuits, and is the real counterpart of a derivation's step.

A proof's public inputs are its id, its rank and a *header*. The header hashes the circuit key, an *output* that says what has been proved, and one deferred claim about the circuits' matrices, which travels with the proof. The constraints are meant to open the header, verify the child in each slot, and *fold* the children's deferred claims into one. They then derive the output from the children's outputs by the circuit's own relation, its *application*. The validator's program, *Check*, verifies a proof together with its deferred claim. A stamp passes Check if its block proof does, with the stamp's root as output.

Three circuits verify an inner proof. This is a history proof or a *service proof*, with which the sync service does the same job without keys. Two parts of a circuit can share values, called *ports*, by each opening one hash of them. The service records the words that it has checked in a *trail*, a chain of keyed hashes.

Twelve circuits also accept any output from a prover who knows a BLAKE3 preimage of a constant $\tau$. This *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), and it is how the privacy proof simulates. Nobody generates a secret, since $\tau$ is a public constant, derived for each network by SHAKE256. Whoever found a preimage could forge proofs.

### The extraction assumption

It would not be enough to assume that satisfying tables exist. The ledger's theorems would then tell us that the chain is safe or a collision exists, and collisions exist by counting. Somebody has to be able to write the tables down. They must also manage it without the honest seeds and without asking for signatures, or a signature found in the tables would be no forgery.

**Assumption (E).** Fix the sixteen circuits, their key and $\tau$, and take devices with independent uniform seeds. A *machine* is a classical program that does all the proving under this key and outputs stamps. It plays the devices' users, and may corrupt devices or take accounts' secrets. It sends devices the ten requests of Appendix A, §7, of [the specification](recursive-design-specification.md), which sign, show, export and enroll. Replies that hold proofs are excluded.

Whoever exhibits a feasible machine can exhibit a feasible *extractor* for it. The extractor reads the machine's randomness and all replies: keys, views, tags and signatures. It holds no other seed and makes no request. Its task is to output a finite list of tables of these circuits, with two properties.

- **(E1)** For each stamp, a listed table satisfies its branch's circuit for block proofs, at the header that Check computes. For each slot of a listed table, a later one satisfies that branch's circuit at the header, id and rank that the slot names.
- **(E2)** For each inner proof in a listed table, the extractor also gives a table that meets the inner proof's constraints, for the statement on the listed table's wires. These are the constraints of [the inner proofs](../short-proofs/recursive-inner-proofs.md), with the circuits' constants.

The probability that all stamps pass Check and the extractor fails is small, though it may grow with the machine.

Here *feasible* and *small* are informal, and a machine's cost includes the making of any advice that it uses. To speak of programs that someone exhibits is [Rogaway's](https://eprint.iacr.org/2006/281) way with unkeyed hashes. Extraction beside an oracle is the setting of [Fiore and Nitulescu](https://eprint.iacr.org/2016/112), who show that it fails beside some signers. So (E) is an assumption about these particular devices. Our circuits verify none of their replies except signatures. The signer's keyed hash calls are kept apart from the proof system's, though only by their length.

The clause (E2) has less support than (E1). [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir in proof systems that leave a circuit's layers uncommitted, using a circuit that computes the challenge hash. Our inner proofs belong to that class. The recursive steps commit to their wires first, but no theorem says that either kind of proof resists the attack.

We use two instances of (E). Supply integrity and spend authority take the circuits' own, hashed $\tau$, as does the assumption in Section 7 of [the proof format](../recursion/self-verifying-proof-format.md). Privacy takes a uniform $\tau$, which the machine and the extractor get as an input, with one extractor for all $\tau$. It also takes *model devices*, those of the ledger's model, in place of the specification's. Neither instance is known to imply the other.

### The other assumptions

Eight further groups of assumptions connect the models to hashes, programs and people. Section 8 says where the specification's wallets and constants fall outside them.

| | In short | Statements |
|-|-|-|
| (Rw) | The circuits are correct | 1–3 |
| (Br) | Nobody finds a collision, or a preimage of a fixed value | 1–4 |
| (Up) | Validators follow the rules, and upgrades are trusted | 1–3 |
| (Tr) | The transparent pool is sound | 1–3 |
| (Sg) | Signatures cannot be forged, and devices and users behave | 2, 3 |
| (Hd) | A recursive step hides its witness | 3 |
| (Lg) | The ledger's hashes and memos hide their contents | 3 |
| (Lv) | Honest provers finish | 3, 4 |

**(Rw) Correct circuits.** The constraints give the header, the slots and the applications of [the sixteen relations](../recursion/self-verifying-proof-relations.md), with port bits and the statements of inner proofs wired in. They give $V$, $S$ and the verifier of [the signer](../signing/recursive-hash-signer.md). All this holds at the branch's constants, with no valueless "virtual" actions, and up to collisions of port hashes. Check hashes as stated.

As evidence, [the machine checks](recursive-machine-checks.md) derive such facts in Lean from a mechanical check of the circuit files (`Gc.node`, and `finB`, which also assumes extraction, in the log form defined below). The check runs as compiled code, and Lean's definitions are matched to the ledger's by reading.

**(Br) No breaks.** An exhibited feasible program has a small probability of finding a break among well-formed calls of tagged BLAKE3, headers, trails that start from one constant, and TurboSHAKE128, which hashes the epoch trees. The same goes for a preimage of $\tau$ or of the all-ones word. When we call another game *hard* below, we mean it in this sense.

**(Up) Validation and upgrades.** The validators' code runs N1–N8, with the recursive ledger's bounds on blocks, on full blocks from the first. That transparent inputs and mints use each id only once is left to (Tr). A validator may start from a checkpoint only if it summarizes such blocks, whose proofs the machine of (E) also made. Every branch is one that the recursive ledger allows, within the base ledger's inequalities on sizes. It has its own circuit key and counts the signatures of the same signer. The branches meet (E), (Rw) and (Br) jointly. The clauses on branches amount to trust in whoever writes an upgrade.

**(Tr) The transparent pool.** Except with small probability, the transparent pool funds what flows into the shielded pool and pays what flows out. It takes each input id and each mint id once. It takes a version's transparent inputs, including the one that a nonzero $id$ in the signed data names, only if their owners approved $tx$. That pool has its own hash and signer. For the specification's pool, started empty, Lean proves the clauses on ids and funding from the pool's tests and issuance rules, up to a collision or a zero output of SHA-256 (`lane_break` and `whole_lane`; T5 of [the safety statements](recursive-safety-statements.md)).

**(Sg) Signatures, devices and users.**

- The hash and PRF games in Theorem A′ and Lemma 7′ of [the signer](../signing/recursive-hash-signer.md) are hard, in a stronger sense than that of (Br). Apart from plain collisions (CR), each advantage is small even when multiplied by $N_0N_1$, for $N_0$ devices with up to $N_1$ accounts each. In the games that fix their targets first, it is small for a feasible second stage that reads what the proof's fixed first stage has stored. The first stage is not charged, and may build one key's whole table ($2^{78.1}$ calls, and under $2^{83}$ bytes). The count of usable randomizers in Theorem A′, which cannot be tested, holds for the real hash.
- No key passes the signer's cap on messages, which devices do not enforce.
- A seed derives its subkeys, as in the signer's Section 5, and nothing else. Each derived secret enters only its own derivation.
- There is one firmware, and it has no faults. It answers only the ten requests, and holds the chain's branches and the circuits' signer id. It runs D1–D5, shows the display and signs only on approval.
- Rosters are made honestly, and users compare their screens.

The last three groups serve only privacy and liveness.

**(Hd) Hiding proofs.** The assumptions (Z), (S), (C) and (D) of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md) hold. They say that circuits read none of the prover's masks, have the stated shape and accept honest values, whether or not the trapdoor is used, and that provers draw, compute and search deterministically, as stated. The system supplies fresh random bytes, and that page's PRF, collision and generator games are hard. The constant $\tau$ is uniform, here and in (E), (Rw) and (Lv), though the mechanical check behind (Rw) is for circuit files with the hashed $\tau$. The assumptions (Z), (S), (C), (D) and (Lv) also hold at a *planted* $\tau$, one that is computed from a known preimage.

**(Lg) A hiding ledger.** The PRF, preimage and KEM games in Theorem 14 of [the recursive ledger's supplement](recursive-pruned-ledger-privacy.md) are hard. The KEM, which we leave abstract, meets that theorem's conditions on correctness, spread of ciphertexts, key space and formats. Each payee's key is one that its memo's key generation can output. This last clause can be dropped if spread holds for every well-formed key, or for a variant of the memo in which one mask reads one more word and ties between entries keep the payees' order (Section 5 and Theorem 13(ii) of [the recursive ledger](recursive-pruned-ledger.md)). Wallets validate the chain as pruned nodes, as in (Up).

**(Lv) Live provers.** A prover *stops* when it gives up an attempt. These assumptions come from [the analysis of honest provers](honest-prover-completeness.md).

- (R1) Verifiers test no more than their protocols state. (R2a) A circuit tests no more than its children's proofs and its own stated relation, and the constraints of recursive steps read no mask. The protocols are then complete, by [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md).
- Programs test, fill tables and stop exactly as that analysis lists, with salts and nonce ranges as it reads them. They also fill, with all assertions met, the tables of Lemma 5, of the simulator's base proof, of a block prover's fresh step, and of any other route to the same root that a planner picks.
- Stops are as rare as with random hashes, which is four uses of that analysis's heuristic (HS).
- Wallets first test capacity, thresholds and signatures, and block provers test their inputs. Circuits are rebuilt from source.
- Randomness is fresh, and the PRFs are secure. The schedule of branches is *sound*, as in Section 4 of the recursive ledger: roughly, every branch has room for a spend by any account.

### How to read a Statement

Since (E) has no reduction and no number, we call the four main results *Statements*. Statements 1 and 2 are explicit reductions. Whenever an exhibited machine causes an event that they bar, the extractor fails, or a fixed program finds a break or a preimage, or the forger of Lemma 3 wins, or (Tr) fails. We have assumed that each of these has small probability, and the Statements say nothing about events that are rarer still. Statement 3 is read as the bound of Theorem 1, and Statement 4 as the bound in the analysis of honest provers.

The results on privacy and liveness (Lemmas 4 to 6, Theorem 1 and Statements 3 and 4) are given here in short form. They hold in the full forms that are stated and proved in Part III of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md), which takes the proof of Lemma 5 from Section 6 below.

### Other forms of extraction

A random-oracle extractor decodes tables from the prover's queries, and one can assume extraction in that shape too. The *log form* asks for a list of real hash calls, which holds the calls of Check and of each table met on the way down. On this log each proof met decodes, folds are sound, all inner proofs decode, no two keyed messages collide, and the descent ends. Theorem 5(c) of [the specification](recursive-design-specification.md) assumes this form (`Gt.Loc` in Lean, with `AllK` and `AllSK` for the inner proofs).

**Lemma 1 (from a log to tables).** Suppose that Check and the constraints also give the verifier and the fold of [the proof format](../recursion/self-verifying-proof-format.md), which is its Hypothesis (F), and that decoding is feasible. Then the log form, for a feasible extractor with the inputs of (E), implies (E), up to a collision of port hashes.

*Proof sketch.* Check gives an accepted proof whose claims are true, and the log decodes it to a table. Headers do not collide, so the table holds the same circuit key as the proof. Its constraints give accepted proofs for its children and a fold that passes. Folds are sound, so the children's claims are true, and the log decodes their tables in turn.

A child may occur many times, so keep each proof once and sort them, parents first. Different proofs for one circuit end in different calls of the log, so the list is short. This is (E1). The calls of an inner verifier are calls of a table, so they lie in the log too, which gives (E2). ∎

Part III.1 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md) states the log form exactly, as its clauses (a) to (f), and has the full proof. We see no converse, since a log also holds the leaves of each commitment. The proof format's own assumption asks for tables at the recursive steps and a log at the inner proofs. We conjecture that it lies between the log form and (E).

Lemma 1 is the only place where a soundness argument here uses the fact that a circuit verifies its children. Everywhere else that fact is inside (E), which we would expect to be false, given (Br), for circuits that skipped a child's verifier. So our theorems on the soundness of these proofs are the evidence for (E), and their bounds enter no result below. They are Theorems 1 to 3 of the proof format with its coding bounds, and Theorems 1 and 2 of [the inner proofs](../short-proofs/recursive-inner-proofs.md). Extraction at any depth is also proved, under hypotheses on their constraints, for [the ideal twins](../recursion/proof-cycle-twins.md), non-succinct relatives of these circuits in the random-oracle model. That does not imply (E).

For privacy, [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md) offers two other assumptions. Its (X) extracts at each move, from the adversary's view alone, down to the roots that honest wallets released. Its (Y) extracts nothing, and is a search game. Neither is known to follow from (E), and Section 5 does without both.

## 3. Supply integrity

The extractor gives tables of sixteen circuits, and the ledger's theorems want a derivation. The two fit because each circuit's application is a special case of one derivation step.

| Circuit | What it does | Derivation step |
|-|-|-|
| `pay` | Checks $V$, with a history proof | pay |
| `val` | Checks $V$, over a cache | val |
| `hs` | Caches facts of absence for the wallet's own keys | sync |
| `hv` | Caches the sync service's facts | serve |
| `bd` | Binds the service's facts to keys | bind |
| `up` | Joins two caches | update |
| `null`, `sgx` | Count signatures | mix (copy, if `null` outputs 0) |
| `rl` | Lifts, picks subtrees, and checks the last signature and $S$ for up to 16 groups | mix |
| `mg`, `wr` | Join two proofs, or 64 | mix |
| `mv`, `wc` | Edit a list, or make one of up to 1,024 entries | mix |
| `dn`, `imp`, `seal` | Change the proof's shape; `seal` makes the block proof | copy |

To see why a derivation is enough, follow the item for Alice's $V$ down the tree of Section 1, and suppose that no two hash calls collide and no table uses the trapdoor. The validator hashed her item into the root, and `seal` only copies that root from `mv`. The table of `mv` built its output from pieces of its child's output. One of those pieces must have her item under it, so the item is under the output of `mg`, and by the same argument under that of one of its children. A merger can reorder, repeat or drop items on the way, but it has no means to make one. The descent can only end at a table that checked $V$, and that table holds a witness.

**Lemma 2 (from tables to a derivation).** Assume (Rw). A fixed program turns the lists of (E), for the stamps of one chain, into a break, a preimage of $\tau$, or the derivations that N5′ asks for. In these, V8 refers to the 4-ary epoch trees that the inner proofs read, and it lacks its cap on the number of reads.

From (E1) alone, the program gets a break, a preimage of $\tau$, or witnesses of V1–V7 and of $S$ for every group of every version in a stamp. Their anchors reach the stamp's anchor by zero or more lifts.

*Proof.* Drop the tables that lie below no stamp. List the hash calls of the other tables and of the validator: headers, port hashes, trails in use, tagged calls and TurboSHAKE128 calls. Include those for all epoch trees, all anchors and the empty cache. If this list is not clean we have a break, and if a table uses the trapdoor we have a preimage of $\tau$. Suppose that neither happens.

A table has the same header as the slot, or the call of Check, that names it. On a clean list a header opens in only one way, so parent and child agree on the child's output. Now reverse the list of tables, so that children come first. Read each application, as [the sixteen relations](../recursion/self-verifying-proof-relations.md) state it, as the step named above. The tables satisfy circuits of the block's branch, so the steps belong to that branch. Two kinds of step need a closer look.

*Mix steps.* The output of a mix step hashes an anchor with any word that the step *takes*. It opens its children's outputs in the same way, and takes their words, provided that each child's anchor is 0, is its own, or lifts to its own. A count of signatures may come under any anchor. The step also takes 0, the *join* (two-word hash) of any two taken words, the arguments of a taken join, and words that are backed by signatures. A subtree that a circuit picks, or a word that it cuts off a list, is such an argument. The circuit `mv` takes its output list apart word by word, so when read backward it builds that list from taken words. The circuit `rl` builds its output with the same selector bits that opened its child, so it drops whatever it did not open. The program makes two small adjustments. It leaves out a child that `sgx` does not open, and it hashes the last count of signatures in `rl` itself.

*Absence.* The tables of (E2) give V8 and the cached facts of absence, as chains of reads in the epoch trees (Lemma 1 of [the inner proofs](../short-proofs/recursive-inner-proofs.md) and Lemma 4 of [the non-spend proofs](../sets/pruned-epoch-nonspend.md)). Under a true root of the epoch trees, such a chain covers every epoch that it claims (Lemma 3 of the non-spend proofs). Lemma 10 of [the recursive ledger](recursive-pruned-ledger.md) needs no more, since it works down from an anchor of the chain. In a cache, the subtrees that `up` does not open were opened by earlier steps. The trails of `hv` and `bd` start from one constant, so (Br) covers their calls.

For the last claim, Lemmas 9 and 11 of the recursive ledger unfold a root into witnesses for its groups, and neither uses V8. So they apply without the tables of the inner proofs. ∎

With witnesses in hand, the ledger's argument applies. Each version balances, and each spend opens a note that was made earlier. A second spend of that note would have to show a nullifier that validators still hold, or prove one absent from an epoch tree that contains it. A chain hides its notes, however, so an excess would not be visible on it. We let the adversary show that it has won, by opening notes.

**Statement 1 (supply integrity).** Assume (E), (Rw), (Br) and (Up). Let the adversary play all hosts, provers, sync services and miners, output a chain that validators accept, and open any notes.

- (a) Credited opened notes with distinct $cm$ have total value at most the balance.

If (Tr) holds too, then:

- (b) No tachygram or change commitment occurs twice, and no descriptor or $tx$ lies in two mined versions.
- (c) No opened note is spent twice, and no two opened leaves share a nullifier.
- (d) Take an unmined version that meets N1 and is written out with witnesses of $V$ at anchors of the chain. It repeats a mined tachygram only if one of its input notes, or its transparent input, has been used.

*Proof.* By (E) and Lemma 2, every root has a derivation. Lemmas 8 to 10 and Theorem 8(a) of the recursive ledger read from these a witness for every group, at an anchor of the chain. Its Theorem 8(b) then carries over the results of [the base ledger](hash-signature-ledger.md), and by its Theorem 8(c) validators can apply the rules from their pruned state.

Part (a) is the remark after the base ledger's Theorem 1, which does not need transparent inputs to have distinct ids. Nor does it need that of mints. Each mint is a made note whose value enters the balance, and the remark counts the places where notes are made, using only Lemmas 2(a), 3(a), 5 and 6 there, none of which needs a nonce or an id to be unique. With (Tr) no such id is used twice, so the base ledger's Theorems 1 and 2 apply. They give (b) to (d), which are Corollary 4(b) to (d) of [the base ledger's supplement](hash-signature-ledger-games.md). ∎

Part (d) says that nobody can block a pending payment by copying its tachygrams into a payment of their own, unless they can spend one of its inputs. Nothing in the proof is simulated, and every device may be corrupt. Rule N8 separately keeps each block's net outflow within the balance, which by (Tr) is funded.

Supply integrity depends on every circuit that an attacker may use. That includes the five for caches and the sync service, although a *scanning wallet*, which reads every block and tries to decrypt every payment, never runs them. The design's scanning hosts check no proof or signature, so the notes that they credit also rest on honest mining.

## 4. Spend authority

Suppose that one of Alice's notes is spent, and her device never approved it. The tables below the block proof hold a signature under her key on the thief's transaction, since $S$ demands one. A forger can therefore run the thief, run the extractor, and read the forgery off the tables. It needs no history proof for this, so (E1) is enough.

The forger has to play Alice's device without her seed. It plays the game in Lemma 7′ of [the signer](../signing/recursive-hash-signer.md), where keys are derived from seeds and the other subkeys of a seed are shown.

**Lemma 3 (the forger).** Assume (Rw). Let validators run N1–N8, as in (Up), and let devices run D1–D5 and show the display, as in (Sg). Let a machine stop with an opened note, a roster and a blind that hash to the note's $ak$, and a mined version with digest $tx$ that shows a nullifier of the note. Suppose that no key has passed its cap, and that fewer than $\max(1,thr)$ seats are lost or approved a spend of that note, at some value, on $tx$. If (E1) succeeds, then the machine, the extractor and the program of Lemma 2 together find a break, a preimage of $\tau$, or a forgery in the game of the signer's Lemma 7′.

*Proof.* Apart from signatures under the accounts' keys, a device's replies are functions of public keys, view and MAC keys, shares of view keys and the seed's other subkeys. The game shows all of these (Section 5 of the signer). So the forger computes those replies itself, and asks its signing oracle whenever a user approves. The extractor makes no request, so the signed messages and lost seats are exactly those of the machine's play.

Lemma 2 gives witnesses for the mined version. By Theorem 9(a) of [the recursive ledger](recursive-pruned-ledger.md), unless a signature is forged, $\max(1,thr)$ distinct seats are lost or ran on $tx$. That theorem also sets aside forged MACs, but its proof does not need to: whatever MAC a device is shown, it signs only after it has recomputed the descriptors and its user has approved. By Theorem 9(b), each of those runs displayed the spend. We supposed that there are fewer such seats. So, by the signer's Lemmas 5′ and 6′, the tables hold a valid signature at a seat that is not lost, on a message that its key never signed. ∎

Anyone can test whether the forger has won. So (E1) is needed only in the real game, and it does not matter if the extractor stops working in the later hybrids of the signer's proof.

**Statement 2 (spend authority).** Assume (E1), (Rw), (Br), (Up) and (Sg), and take an opened note with its roster and blind, as in Lemma 3. A *display* here is that of an uncorrupted device whose checks passed, and it speaks only of effects in the shielded pool.

- (a) A nullifier of the note is mined only if there are $\max(1,thr)$ seats, each of which is lost or displayed and approved the spend. The value displayed for the input may differ from the note's.
- (b) No mined version departs from a display on its $tx$.

If (E2) and (Tr) hold too, then:

- (c) In (a), a note that is a leaf was shown at its true value.
- (d) A $tx$ is mined at most once.
- (e) Once it is mined, an output displayed as paid to an account's true address is found from that payee's keys and the chain, unless decapsulation fails. This takes a *memo version* (one KEM and one format) that the payee knows, and addresses whose fingerprints were compared in full.

*Proof.* By (E1) and Lemma 2, with Lemmas 9 and 11 of the recursive ledger, every mined version has the witnesses that its Theorem 9 needs. That theorem gives (b). Lemma 3 turns a failure of (a) into a break, a preimage or a forgery. The signer's Theorem A′ and Lemma 7′(a) reduce a forgery to the games of (Sg), for a forger whose cost includes the extractor's. With (E2) and (Tr) the whole chain has witnesses, as in Statement 1. So the action that shows a nullifier of a leaf spends that very note (Theorem 2(b) of the base ledger, by Theorem 8(b) of the recursive ledger), and its $cm$ fixes the value. By Theorem 9(b), every run on $tx$ displays that action truly, which is (c). Theorem 10 of the recursive ledger gives (e). Part (d) is in Statement 1(b). ∎

The exception in (a) arises because a nullifier does not depend on the note's value. Two notes that differ only in value have the same nullifiers, and it takes Statement 1(c) to show that at most one of them is a leaf. In (e), a malicious host influences the randomness of encapsulation, so the KEM has to be correct on such randomness too. We give no figure for that.

The signer also has a bound for random functions, its Theorem B′. It does not apply here, because our forger runs the extractor, and (E) supplies one only for the real hash.

Statement 2 counts seats rather than people. If a member of a shared account reuses the label from which their key is derived, our signer lets a malicious member choose a key to which the honest signatures convert. An honest signature may then fill a lost seat as well, but that seat already counts for the adversary. A version that spends no note has only transparent inputs, and its authority rests on (Tr).

## 5. Privacy

### Why privacy needs extraction

Privacy is a game of indistinguishability, which [the base ledger](hash-signature-ledger.md) adapts from Zerocash. An adversary $\mathcal{A}$ builds all the chains and sends the honest wallets *pairs* of moves, which describe two histories, or *sides*. Only one side is run, and at the end $\mathcal{A}$ outputs a bit to guess which. A move shows an address, makes a fresh plan, releases a version, reveals a note, lists a nullifier, or asks whether a wallet credits a note. Any chain that a move names has to *pass* validation from its first block. Honest mergers read only released bytes, so $\mathcal{A}$ plays them too.

An honest wallet's hash is *open* if its arguments can be computed from what has been shown. Otherwise it is *secret* until it is shown, and a *handle* from then on. A released nullifier is a handle, since the adversary has its bits but not its preimage.

Wallets also leak by what they do: they credit a note or do not, and they agree to prove or refuse. We call the results of their tests *verdicts*. The game predicts the verdicts of both sides by a fixed *rule*, and stops unless they agree. For a value that is not open, the rule looks in a chain only for the honest payments that it contains.

Now suppose that Alice holds two notes, and releases a payment that spends the first on one side and the second on the other. Imagine that the adversary could leave it unmined, and mine a payment of its own with the same epoch and tachygrams. The rule finds Alice's payment missing, so it says that both notes are unspent on both sides. But her wallet compares the actual words. Asked about the first note, it calls it spent on one side and credits it on the other, and the adversary has won.

With ideal proofs this attack fails, because a witness for the copied nullifier would be a preimage of a handle. That argument belongs at the end of the hybrids, where handles are random words. With real proofs, we get there only by planting $\tau$ and simulating, and then a table extracted from the adversary's proof may simply hold the trapdoor. Theorem 13 of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md), which carries the game to real proofs, assumes (X) or (Y) at this point. The latter says outright that, except with small probability, an accepted version with a handle as a tachygram or change is a copy of a release.

We extract in the real game instead. There the extractor of (E) reads the hosts' randomness and keys, so it knows the preimages of handles anyway, and finding one proves nothing. What it lacks is the devices' seeds. A witness for Alice's nullifier opens her owner key, so $S$ demands her signature on the new payment's $tx$. If her device signs only what she releases, the new payment must be a version of one of hers.

It need not be the version that she released, because a signature covers neither epoch nor fee. A *remix* is a version of a released plan at an epoch and fee that were not released together. Signatures cannot exclude remixes, so we let the game admit them.

### The changed game

Take (E1) and (Rw) for the model's rules and devices, and for circuits with a public uniform $\tau$, with one extractor for all $\tau$. Let $\mathcal{A}$ be classical until its last move. The game $`\mathcal{G}^{*}`$ changes the game $\mathcal{G}$ of the hiding analysis as follows.

- **(G1)** A wallet is a host and its devices. The devices sign a plan at its first release that passes the host's tests. The version is then shown, even if the last recursive step stops.
- **(G2)** Once a plan names a transparent input, a chain that passes may hold that input only under the $tx$ of a released plan. The rule applies on both sides, to both inputs named by a pair that was answered with a plan. This is (Tr) for an honest owner, and it excludes plans that $\mathcal{A}$ funds.
- **(G3)** A version with the $tx$ first shown for a pair of plans counts, on each side, as that side's plan, mined with its terms at the version's epoch and fee. In $\mathcal{G}$, only copies of releases count.

A plan's *terms* are the words that a version of it should show: two nullifiers for each input, $(cm,\psi)$ for each output, and the change commitment. The plan sets aside a value $w$ for change and fee together, so the change is worth $w$ less the fee, and it has no term at a fee above $w$. The rule tests values that are not open against these terms. Among equal leaves the first counts, and a nullifier in two actions of one release counts as shown twice.

Rosters are fixed first, are common to both sides, and are distinct, an account being identified with its hash $avk$. Every seat is enrolled, by a device that knows the branch and holds no other seat of that roster. Hosts give two more verdicts than before: they refuse numbers that exceed their fields, and plans with spends that do not name $thr$ distinct seats.

Hosts also test, when planning, whatever a device would refuse. So unless something fails, signing late does not change the adversary's view (Theorem 5(b) of the base ledger, and Theorem 11(a) of [the recursive ledger](recursive-pruned-ledger.md) on a sound branch). A false refusal needs a break or a *tie*, two honest values that happen to be equal. Call it a *failure* if a device refuses, two seats of a roster have one token key, a nullifier to be read is all ones, a signer or a prover below the last recursive step gives up or exceeds its cap on hash calls, or that step gets no valid input. Let $`P_{\mathrm{stop}}`$ be the probability of a failure, on the worse side, plus that of failing to make the simulator's *base*, the fixed valid input that it combines with the trapdoor.

### Stray versions

We can now say which versions the proof has to exclude. A version in a chain that passes is *stray* if one of the following holds when a move names that chain.

- (i) Its $tx$ is not that of a released plan, and yet one of its descriptors, its tachygrams or its change commitment is an honest value. That value is either a handle (a descriptor, nullifier, $\psi$ or $cm$) or the open $cm$ of a plan's output.
- (ii) It has the $tx$ of a released plan, but it has other signed data, or a fee above $w$, or a different word in the position of one of the plan's terms.

The attack on Alice is of the first kind, and a remix with the right terms is of neither.

**Lemma 4 (stray versions).** Assume (Rw), and fix a side. For the wallets of the base ledger, whose account key none of our circuits opens, assume the last claim of Lemma 2 instead. Let $\mathcal{M}$ run $\mathcal{A}$, the hosts, the provers and the validator, and send requests to the devices. At a failure it stops with no output, and at the first stray version $\Phi$ it stops and outputs the stamp of $\Phi$. If it has an output and (E1) succeeds, then a fixed program finds a break, a preimage of $\tau$ or a forgery. If no key has passed its cap, the forgery wins the game of Lemma 3.

*Proof.* Hosts can test (i) and (ii) without a seed, so $\mathcal{M}$ is a machine in the sense of (E). Lemma 2 gives $\Phi$ witnesses of V2–V6 and $S$. By construction, each plan also has a version that meets N1 and V2–V6. List the hash calls of all these, with those of the validator, the hosts and the runs. Suppose that the list is clean and that nothing is forged. We show that $\Phi$ cannot be stray.

In case (ii), $tx$ fixes the signed data and the openings of the descriptors. So it fixes each action's kind and $cm$, hence each input's $mk$, and it fixes the change before the fee (Lemma 2 of the base ledger). By V5 the fee is at most $w$, and by V5 and V6 the words of $\Phi$ are the plan's terms.

In case (i), the tag of the shared word's hash call fixes its role. If it is a nullifier, it fixes $ak$, so $S$ opens the honest wallet's account. No seat is lost, so $tx$ was signed (Theorem 3(a) of the base ledger, or Theorem 9(a) of the recursive ledger), and by (G1) it was released. Otherwise $\Phi$ shares a descriptor or a nonce $\psi$ with a version of some plan $P$. Two such versions have a common ground, by Lemmas 3(b) and 4 of the base ledger, which use only V2–V6. If both spend an input of $P$, then $tx$ was signed and released as before. If both have the same transparent input, then (G2) applies. Each time $tx$ is that of a released plan, contrary to (i). ∎

### The bound

Theorem 13 of the hiding analysis bounds the advantage of $\mathcal{A}$ by

```math
\varepsilon_L+2(\mathsf{prf}+\mathsf{col}+\mathsf{prg}+\varepsilon+P_{\mathrm{stop}}+\varepsilon^{*}).
```

Here $\mathsf{prf}$ and $\mathsf{col}$ pay for replacing the provers' seeded randomness by true randomness, $\mathsf{prg}$ for planting $\tau$, and $\varepsilon$ for simulating the released proofs. Then $\varepsilon_L$ is the ledger's own privacy bound, for a program $\mathcal{B}$ that plays the ledger's game by running $\mathcal{A}$, the simulator and the validator. The ledger's proof answers tests by the rule, and raises a *flag* at an event that could make the rule wrong. The last term, $`\varepsilon^{*}`$, came from (X) or (Y), and it is the one that we replace.

**Theorem 1 (privacy with real proofs).** Take the hypotheses of Theorem 13 of the hiding analysis, except (X) and (Y), with its facts (M1)–(M3) about the ledger's hybrids run under (G3). Count 8 attempts at proving for each release. Whatever answers $\mathcal{A}$ gets, it must keep within the theorem's counts, and reveal each note at once or never. Let $`\varepsilon^{*}`$ be the probability that $\mathcal{M}$ has an output, on the worse side.

- (a) For the wallets of the base ledger, whose memos are public, the bound above holds in $`\mathcal{G}^{*}`$. Here $\varepsilon_L$ counts one more honest value, its count of words takes in the leaves of mints and the known terms, and $\mathcal{B}$ runs no extractor.
- (b) It holds likewise for the wallets, encrypted memos and game of Theorem 14 of [the recursive ledger's supplement](recursive-pruned-ledger-privacy.md), in the form of Theorem D of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md). Take that theorem's hypotheses, apart from its ideal proofs and perfectly correct signer, and its bound for $\varepsilon_L$, with breaks as in Section 2. In its verdicts and flags, read "version of a plan" for "release". Let there be one sound branch, of mode Cy, and no cache. Let the ages of inputs be strictly below the branch's bound, and let hosts refuse a group whose reads reach the cap, since a history proof has room for one read fewer. Let the proofs below a release stay on one host, and be reused only for equal statements.

*Mode Cy* is the way in which our circuits count a quorum's signatures, step by step (Section 3 of the recursive ledger). The bound on ages, in epochs, is a quarter of the cap on a group's reads. By Lemma 4, the event of $`\varepsilon^{*}`$ needs a failure of (E1), a preimage of $\tau$, a break or a forgery, found by a program whose cost includes the extractor's.

*Proof.* As in the hiding analysis, fix a side and a bit, and follow the event "$`\mathcal{A}`$ outputs this bit, or a flag is raised" to a last game that is common to both sides. Adding the bounds for one side with the bit 1 and the other with the bit 0 gives the claim.

We halt the game at a stray version, by a test that every hybrid can run. We call it *the walk*. Before a move's tests, go through the versions in the chains that it names, and halt at one that meets (i). For each released plan with a version's $tx$, compare the signed data and then the terms in turn. Halt if a term is missing or a known value differs. A remix may call for a term that is still secret, a nullifier for a new epoch or the change at a new fee. Evaluate the first such term. If it differs, halt, and if it matches, raise a flag and end the game. So the walk evaluates at most one secret.

Each halt of the walk is at a stray version. We also halt at a failure, as the hiding analysis does. The first halt is then a failure or an output of $\mathcal{M}$, so the halts cost $`\varepsilon^{*}`$ and the first part of $`P_{\mathrm{stop}}`$, which we pay once, in the real game. The caps on hash calls make the halted game efficient, so the hiding analysis still takes it to simulated proofs. From there on, $\mathcal{B}$ computes the released proofs, and decides which chains pass, from its view and its own randomness.

(a) The walk reads the order of actions, some known words, which we count among those that the adversary writes, and one value of a kind that tests already read. It reads no key. Game 1 answers tests by the rule, and raises a flag if a true test disagrees. As in (M1) and (M2), an event that is computed in every hybrid moves on to Game 2, where keyed hashes are random. An output before a halt is also an output of Game 2 without halts. That game is common to both sides, since verdicts read moves, heights, $tx$, epochs and fees, but not the order of actions (Corollary 3 of the base ledger).

It remains to bound a flag before a halt. The walk's extra value is secret, so a match is a guess. Otherwise, versions with a released $tx$ show their terms. A test of a value $u$ on a chain then errs only if $u$ stands where the rule has another term or none. For a secret $u$ this is a guess or a tie. A handle must tie with another, or equal an open commitment or a mint's leaf, which gives a preimage. Anywhere else, the walk would have halted. The other tests are as in the base ledger. By (M3), handles and tested secrets are uniform and independent, which bounds guesses, ties and preimages.

(b) We sketch this case, which Part II and Section III.4 of the privacy and liveness proofs write out. A wallet scans a memo by *trying* each entry, and a field that describes the change: it strips their masks and tests the result. The proof of Theorem 14 has two flags. Flag B marks a trial that passes under a mask that no plan has used, an error of the KEM, or a false refusal. Flag A marks the other wrong verdicts. Run the stages of that proof on $\mathcal{B}$, adding the walk's flag to flag A, which keeps its clauses on secret values and public calls.

That proof uses the adversary's witnesses for tests, which we treat as in (a), and for one further claim: a version that holds a shown honest descriptor, or the $cm$ of an honest output, is a release. (An open change has no entry, and is tested by value.) Before a halt, such a version belongs to a released plan, with its memo, descriptors and output pairs in place. So its entries read as they do in a release, and its field gives the change at this fee. Trials on other pairs of nullifiers meet an unused mask (flag B) or fit the field (flag A). This costs nothing more, since the bound counts all scans. Flag B needs no halt, because a trial tests a fresh word against earlier ones, and its other clauses read no chain. ∎

**Statement 3 (privacy).** Grant all the assumptions of Section 2 except (E2), with each probability small even when multiplied by its factor in the bound. If $\mathcal{A}$ does quantum work after its last move, let the games of (Hd) and (Lg) be hard for quantum programs too. Take the model wallets of the recursive ledger, under the rules of Theorem 14 of its supplement and the conditions of Theorem 1(b). Then $\mathcal{A}$ does not tell the sides of $`\mathcal{G}^{*}`$ apart.

*Proof sketch.* The hiding analysis gives hiding for any hash (its Lemma 5 and Theorems 6 and 9), the step from seeded randomness (Theorem 11) and the simulator (Theorem 12). Theorem 1(b) composes these with Theorem 14, and Lemmas 2 to 4 bound $`\varepsilon^{*}`$. In $`P_{\mathrm{stop}}`$, refusals and ties fall to Lemma 6 below and (Br). Statement 1 of [the analysis of honest provers](honest-prover-completeness.md), itself a sketch, bounds the stops, which include overruns of a cap, given the completeness in Section III.5 of the privacy and liveness proofs. It supposes that the chain has witnesses, and Lemma 6 removes that need. Section III.6 there charges each event to its assumption. ∎

The rules of Theorem 14 say what may leak, and Section II.1 of the privacy and liveness proofs lists them in full. Among other things, the two sides must agree in:

- their public data and all verdicts;
- the values of revealed notes;
- their *exposed* payees, whose addresses the adversary made up or whose incoming view keys it holds;
- which of the addresses that the adversary has seen share an account;
- the number of spends in a plan, if it is released in two epochs.

A note, with or without the secrets of its memo, is revealed at once or never. Incoming view keys are shown at the start or never. No nullifier is shown for two purposes, such as by two plans, or twice in one release.

### What is given up

Apart from late signing, (G2), the two new verdicts and stray versions, $`\mathcal{G}^{*}`$ differs from $\mathcal{G}$ only on a remix. Assumption (Y) bars remixes, up to a guess. Here a remix may pass, though only if it is made from known words, and it has the effects of its plan (Theorem 3(f) of the base ledger). For instance, our proof does not bar someone who knows the change note from raising the fee to the cap that the payer signed.

Compared with the route through (Y), we also need (Rw), (Br), (Sg) and (G2), the last being all that protects a plan with a transparent input. So privacy rests both on the shielded pool's signatures and on the transparent pool's, which we do not model. Assumption (Y) would even allow an adversary that is quantum throughout, if all assumptions held against one. On the other hand, the hiding analysis does not carry (Y) to encrypted memos. And to bound $`\varepsilon^{*}`$ we extract nothing during play, nothing from inner proofs, and nothing beside a prover whose randomness the extractor cannot see.

Our adversary has to be classical only until its last move, by which time stray versions and flags are decided. Later work, even quantum work, meets only the games of (Hd) and (Lg), which must then hold against it (Section III.6 of the privacy and liveness proofs).

## 6. Liveness of proving

Circuits that accepted nothing would meet Statements 1 and 2. We also need the converse: an approved payment should reach a block proof, even on a chain that the adversary built, and merged with proofs that the adversary made. This can fail because some circuit has no satisfying table, or because a prover stops. The two lemmas below show that a wallet's tables exist, and (Lv) says that stops are rare. Since we extract nothing, we have to allow chains whose payments have no witnesses.

The lemmas use only two clauses of (Lv), (R1) and (R2a), which keep their names from [the analysis of honest provers](honest-prover-completeness.md).

**Lemma 5 (assembly).** Assume (R1) and (R2a). Take tables of `pay` for all the groups of a version, at one anchor, and the openings of $S$ to one account for the whole range of groups. Take $thr\ge 1$ signatures on the message of $S$, at distinct seats, each of a shape that the constraints can carry. Then a sequence of recursive steps leads to a proof of id `rl` for the version's root, and each step has a valid table once those below it are proved.

*Proof.* If there are several signatures, `null` and `sgx` gather all but one into a count, at anchor 0. Take the groups in batches of 16, the last perhaps shorter. In each batch, `mg` joins the items of $V$ level by level, and then joins the result with the count, if there is one. Now `rl` picks out both, or starts a count afresh if $thr=1$. It adds the last signature, and pairs each item of $V$ with its item of $S$. Since 16 is a power of 2, each batch is a subtree of the tree that validators hash for the version. If there are several batches, `mg` joins them, and one more `rl`, with no group switched on, gives the result its id. Throughout, selector bits drop empty positions, idle signature checks and groups repeat used ones, and the slots and ranks admit the children named. ∎

**Lemma 6 (the wallet's tables).** Assume (R1) and (R2a). Take a sound branch of mode Cy, with the hash, epoch trees and constants of its circuits, and enrolled devices that know it. Take the KEM formats of [the recursive ledger](recursive-pruned-ledger.md), in which generated keys are well formed and lengths are fixed. Let numbers fit their fields, let reads stay below their cap, and let no nullifier be 0 or all ones. Let a chain pass and end in or before that branch, whether or not it has witnesses, and let a host's tests pass, including D3 and the count of the wallet's own notes.

Then the devices accept, unless there is a tie or a break. Each table of Lemma 5, and each table of Lemma 3 of the analysis of honest provers, exists once the signatures and passing proofs below it have been made.

*Proof.* A request to a device holds no data from the chain. D1 and the range hold by construction, and the host has tested the balance, D3, D4, the count of own notes and the formats. For the rest of D5, the device repeats the host's calls. So devices accept, as in the proof of Theorem 11(a) of the recursive ledger, which reads only the request for this. The host has tested V1–V8 on its own data, and Merkle paths exist whatever the leaves are. The public bound on leaves caps the depth of each epoch tree. An absent word other than 0 and all ones lies in a gap of any epoch tree, and the constraints test only that gap (Lemmas 3 and 4 of [the non-spend proofs](../sets/pruned-epoch-nonspend.md)). Section III.5 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md) extends this to the larger table of this design's history proof. ∎

**Statement 4 (liveness of proving).** Grant (Lv) and (Br), on a branch of mode Cy with the hash, signer, epoch trees and constants of its circuits. Let the adversary name a chain that passes, any further proofs, and a plan of an honest host that holds the roster and the chain. Suppose that:

- $thr\ge 1$ faultless devices at distinct seats, enrolled and with the KEM formats as in Lemma 6, approve the plan, and any one-time key, which signs a plan without spends, is the host's;
- the plan's version passes the public rules;
- the host's tests pass, at an anchor that validators hold and that is not above the block prover's. Besides making the tests of Section 5, the host tests that the inputs are credited and that $V$ holds from the first of equal leaves, with reads below their cap.

Then, except with small probability, the wallet gives a mergeable proof that passes Check, and an honest block prover who holds the chain gives a block proof for any set that contains this version and, with this proof, is *admitted* as one stamp.

Admission means (A1)–(A4) of the analysis of honest provers. In short, the proofs pass Check at anchors that validators hold, the set as a whole meets the public rules and caps, and the items and words on its list, and on the whole list of each further proof, are distinct and neither 0 nor all ones.

*Proof sketch.* Lemmas 2 and 3 of that analysis, with Lemmas 5′ and 6′ of [the signer](../signing/recursive-hash-signer.md), give signatures that the constraints can carry and the tables for each group. Lemmas 5 and 6 above extend this to the whole version, on any chain that passes. By Theorem 1 of that analysis, a prover with a valid table either stops or makes a proof that passes. Its Theorem 4 gives the block prover's tables, with the lifts of Lemma 8 of the recursive ledger. Section III.5 of the privacy and liveness proofs proves both theorems for this design. Only stops are left, which the analysis bounds in its Theorem 2 and, by a sketch, in its Statement 2. ∎

What Statement 4 adds to (Lv) is that the tables exist. That the protocols are complete already follows from (R1) and (R2a). If a block prover takes a route through the circuits that merge up to 64 proofs at once, even the existence of their tables is assumed, as (R2b) of that analysis.

Statement 4 starts from a plan. To know that a credited note has one (Theorem 11 of the recursive ledger), and that nobody can block it (Corollary 1 of [the base ledger](hash-signature-ledger.md)), we need Statements 1 and 2, and so extraction after all.

## 7. Wallets and leaks

The design puts some limits on wallets, whatever the proofs do. Signatures are checked inside the proof, so a payment's proof can be finished only after its approval. Consensus makes notes unique by tying their nonces to a ground, so every payment needs an input. Addresses are reusable, and known addresses of one account can be linked. A scanning wallet uses no sync service, but it reads all blocks and cannot spend inputs whose ages, in epochs, add up to the cap on a group's reads.

Values are hidden computationally, and the block proof has no masks of its own. It can still hide the older anchors of its payments and the way in which they were merged, by Corollary 10 of [the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md). For that, the block prover must first take a fresh hiding step, of the id that the list of payments fixes, and consensus cannot test that it did. The corollary takes true randomness and checked inputs, and holds up to failures of the steps below. Each version still shows its epoch, and the default expiry reveals its first anchor.

Our game, which shows one ledger, has no reduction to [Tachyon's four privacy notions](../../goals.md#r13) (Section 7 of [the base ledger](hash-signature-ledger.md)). The design misses at least one of them, as our games word them, because it refuses a payment with no input (Theorem 8 of [the specification](recursive-design-specification.md)). Nor does it meet [our game for all four notions](../zero-knowledge/privacy-game.md) without added clauses that restrict the attacker. Appendix H of the specification lists what observers see beyond the intended leakage of its Appendix C. No theorem says that the list is complete.

## 8. Gaps, conditions and the bounded-depth variant

The largest gap is (E) itself, which has no theorem, error bound or running time. The others lie between the models and [the specification](recursive-design-specification.md), or outside the models altogether.

### Where the specification falls outside the assumptions

At least three assumptions from Section 2 go beyond what the specification provides.

- **Full validation.** The host of its wallet program checks proof of work and anchors, but no proof or signature, and validating as a pruned node is a duty that the program does not enforce. Checking the block proofs, at [60 kB](../../code/recursion/self-verifying-proof-format/levels.out) per stamp, would not be enough, since replays and second spends are caught by the other rules.
- **A uniform $\tau$.** Its constant is a hash value. A heuristic that programs the hash at this one point relates the two ([the hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md)). Nothing similar relates the devices in the two instances of (E).
- **Honest rosters.** The record of who shares an account passes through untrusted hosts, where a malicious member can replace it, or withhold it and hold the funds to ransom (Appendix I of the specification).

So no system in these notes meets all the assumptions of Statement 3. The base ledger has no circuits, and the specification's wallets do not fit the recursive ledger's model. They derive their randomness through more levels of hashing, with two calls that use their key twice (Part 6 of [the recursive ledger's supplement](recursive-pruned-ledger-privacy.md), and Appendix A, "Wallet and policy", of the specification). They do not test that a payee's key is one that key generation can output, so (Lg) needs spread for every well-formed key, and the model has no timing. The game also takes the basic or the fast history prover of [the analysis of honest provers](honest-prover-completeness.md), while the design's is salted and makes three tries (Section III.6 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md)).

Other assumptions depend on care that the circuits do not enforce. For (Rw), the lag before an epoch is closed, the bound on quorums and the caps lie outside the circuit key, so they must be set correctly elsewhere. For (E2), the inner proofs' hash chains start from strings that omit parts of the constraints, so changed constraints need a new constant, and nothing checks this (Section 4 of [the inner proofs](../short-proofs/recursive-inner-proofs.md)). For (Lv), provers have to follow the six rules in Section 6 of [the analysis of honest provers](honest-prover-completeness.md). Block provers, for one, have to test admission and keep the mergeable proofs. That analysis also supposes, under (R3), that each history prover has a process to itself.

### What is not covered

**Other circuits.** Everything here is for the sixteen circuits of the 81 kB variant, with a test network's constants, or for their copies at another $\tau$. The 128 kB variant, on the same keyed modes, has [a theorem in Lean](recursive-design-theorem.md), `mainClaim`, which takes a stronger assumption than (E). It and the [104 kB variant](../short-proofs/self-verifying-proof-coding.md), which is sized for the Johnson radius, are also reached by `rec_chainP` of Section 9, and Theorem 1′ of [the inner proofs](../short-proofs/recursive-inner-proofs.md) covers the 128 kB variant's history and service proofs. The variants on [plain hash calls](../short-proofs/plain-hash-calls.md) have other circuits. For the option of [a shorter block proof](../short-proofs/recursive-backend-block-proof.md), Section 5.3 there sketches how Statements 1 and 2 carry over, under further assumptions.

**Other branches.** We do not cover branches in the recursive ledger's mode for signing and proving in either order, or branches of the bounded-depth variant.

**Devices and wallets.** We leave out faults, seeds that key anything else, the founding of shared accounts, and the display of transparent outputs. The recursive ledger has no wallet state and no retries, so nothing here keeps a wallet from settling one debt with two valid payments ([Chapter 10](../../10-wallets.md)). Stateful wallets, with their own device and memo, are outside that ledger too: the specification's channel wallet and [the recursive wallet](../wallets/stateful-light-wallet.md).

**Privacy and liveness.** Both omit caches, the sync service and spends too old for the cap on reads. Privacy also omits viewers who hold more than incoming keys, notes minted to honest wallets, requests to devices that the adversary sees, payments with several payers, delegated proving, corruption, clones, upgrades, timing and a stuck random generator. Liveness does not promise that a miner includes a payment, and no safety statement speaks of the proofs of unmined payments.

**Quantum attackers during play.** With ideal proofs and classical moves, they are treated in Part 1 of [the base ledger's supplement](hash-signature-ledger-games.md) and Section II.5 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md). For single layers of proof, see [the chapter on quantum attackers](../../12-quantum-proofs.md).

### The specification's three conditions

After its Theorem 5(c), [the specification](recursive-design-specification.md) numbers three conditions, the links on the way from a block's bytes to witnesses. They do not all hold. They are stated for the keyed hash modes, and their Lean proofs do not carry over to plain calls.

1. *The constraints give the verifier and the fold.* Lean checks this (`rec_chainP`), within the limits of Section 9 and of [the proof format](../recursion/self-verifying-proof-format.md). One clause fails. It asks provers to commit before they see challenges, and the Keccak layers of the inner proofs are uncommitted.
2. *Extraction works at any depth in an ideal model.* [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) study this for straight-line extractors. We prove it only for [the ideal twins](../recursion/proof-cycle-twins.md), with classical queries, from the proof format's coding bounds and unproved hypotheses on the twins' constraints. The step from the twins to the real circuits is open. Lean's `endLedger` carries the twins to the ledger's safety on one branch, given mechanical checks that [pass](../../code/recursion/proof-cycle-twins-census/twin_files.out), as compiled code, on twins of our circuit files. It assumes that the hashes listed in every table below a block proof are true and logged, and it holds up to breaks whose probability it does not bound, so by itself it excludes no chain.
3. *The sync service is included.* Lean proves this (`bytes_HA`) for soundness only, with the test network's constants, given a derivation for each stamp, a log on which the inner proofs decode and transparent ids that never recur, and up to breaks.

### The bounded-depth variant

The design also has a variant of fixed depth, which closes a block by [one masked proof over many wallet proofs](../recursion/masked-wallet-aggregation.md). These in turn verify the history proofs. The variant has no $\tau$ and no cache, and its block proofs cannot be merged.

In place of (E) it takes three heuristics, of the kind used for [the tower design](tower-design-end-to-end.md), a fixed stack of four proofs. Spend authority adds one for the signer. Each turns an attacker on a real hash into some attacker on an ideal one. The new attacker may play quite differently, so only events on public words carry over. Theorems 8(b) and 9 of [the recursive ledger](recursive-pruned-ledger.md) then serve as they do here. [The variant's own page](../short-proofs/graded-tower-seal.md) chains these steps, extracting from one layer of proofs at a time, and its Appendix A adds up the layers' errors in an ideal model.

In Lean, `span_mixS` leads from an accepted chain to the ledger's safety, up to a break (part 2 of Theorem 5(d) of the specification). It assumes a mechanical check of the circuits, transparent ids that never recur and, in place of the three heuristics, logs of real hash calls on which each layer's proofs decode. The hypothesis on logs has no instance, and this variant's privacy with real proofs is open.

## 9. Lean, tests and related work

None of the four Statements is in Lean, but two developments check close relatives of our results. We match them to this text by reading, and neither models running time.

**Safety.** In [the ledger's shared Lean folder](../../lean/shared/recursive-ledger), `rec_all` corresponds to Lemma 2 and Statements 1 and 2. It assumes a mechanical check of the circuits, lists of tables (`DerivationTables.Tree`), and a log on which the inner proofs decode (`AllK`, `AllSK`). It concludes that the ledger is safe, in the model of [the specification](recursive-design-specification.md) without its cap on reads, or that there is a break, though in some cases it gives no program that finds one. It is narrower than our Statements, since it needs the inner proofs throughout, and its clause on signatures covers only leaves of named accounts. The theorem `rec_chainP` adds Lemma 1, and so starts from the log form `Gt.Loc`.

These two theorems and `endLedger` fix the design's own transparent pool, with constant issuance, and a test network, since their checks fix one of its hash constants. They follow one line of blocks from the empty state, without forks, and assume that devices obey their rules. Each branch needs its own circuit key, so the key checked here covers no upgrade. For `rec_all` and `rec_chainP`, the mechanical check tests the circuit files and the table of branches. It [passes](../../code/systems/recursive-machine-checks/instance.out) on ours with the specified branch's parameters, a lag of 511 blocks and 16 signers, and the other hypotheses hold with it on a chain from honest provers that lists no device's run. These tests run as compiled code, so that verdict trusts Lean's compiler (Section 3 of [the machine checks](recursive-machine-checks.md)).

**Privacy.** [This page's Lean folder](../../lean/systems/recursive-design-end-to-end) treats the wallets of the base ledger. There `stray_forms` and `star_bound` give Lemma 4, `ledger_hop` proves the ledger's bound with the walk and (G3), and `privacy_joined_uniform` is a variant of Theorem 1(a). The adversary is deterministic given $\tau$, only pairs of moves that count under the game's rules are tested, and each account has one stateless, correct signer. Appendix A of [the safety statements](recursive-safety-statements.md) gives further limits, under Z6 and Z7. The extractor, Check and the steps below a release are arbitrary functions with no tie to the circuits. In `star_bound` Lemma 2 is a hypothesis, on an arbitrary decoder with its own notion of a break. In `star_tables` it follows from (Rw), assumed table by table, and a break is a collision or a preimage of zero among the calls of the tables, the stamp's header and the ledger. The hypotheses are proved to hold together only on toy instances.

In the same folder, `model_wallet` is the base ledger's counterpart of Lemma 6: if a host's tests pass on a chain that meets the public rules, the device accepts and the version has witnesses. The shared folder has a counterpart for the history proof's table (`child_complete`, `full_four`). Lemmas 3, 5 and 6 themselves, Theorem 1(b) and the completeness of the proofs are on paper only.

**Tests.** [Five small scripts](../../code/systems/recursive-design-end-to-end) test the walk, its effect on the scanning of memos in Theorem 1(b) (`scan.py`), Lemma 4, Lemma 5 and the gaps of Lemma 6. They use symbolic hashes and toy sizes. None finds a counterexample, and the first three do find some once their rules are weakened. They do not test the hybrids, the KEM or the circuits.

**Related work.** The ledger's games descend from those of Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) Counting a remix as its plan is like the replayable CCA security of [Canetti, Krawczyk and Nielsen](https://eprint.iacr.org/2003/174), which counts a new ciphertext of an old message as a replay. [Bellare and Namprempre](https://eprint.iacr.org/2000/025) also get privacy against active attackers by first bounding a forgery. [Arte and Bellare](https://eprint.iacr.org/2020/629) study which properties of a proof system carry over from one kind of reference string to another, as the absence of stray versions does here, from a uniform $\tau$ to a planted one.

The usual route is a proof system that stays sound beside simulated proofs. [Garman, Green and Miers](https://eprint.iacr.org/2016/061) build one for Zerocash, and [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) use one in Zswap, whose transactions can be merged. [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study simulation extractability for recursive proofs.

Tachygrams, stamps and caches are Tachyon's. The ledger's further debts, to Sapling and Orchard among others, are in Section 10 of [the base ledger](hash-signature-ledger.md) and Section 6 of [the recursive ledger](recursive-pruned-ledger.md).
