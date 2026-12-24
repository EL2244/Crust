# What the recursive design guarantees, and under which assumptions

A shielded ledger makes two promises: nobody can create money, and nobody can spend yours. What exactly do they come to for [the recursive design](recursive-design.md), our hash-based take on [Tachyon](../../01-tachyon.md), which checks sums and signatures inside proofs that anyone can merge? Its safety theorems are proved across several pages. This page words the main ones exactly, and gathers the conventions and assumptions that they share.

The idea is to separate the ledger from its proof system. Suppose that every accepted proof came with its witness. A chain would then be a finite list of hash calls, and if no two of them collided, each hash value would determine its input. We could follow every *note*, a shielded coin, from the transaction that made it to the one that spent it, with no probabilities at all.

This gives the main result. Suppose that we are given witnesses, and that the public coins which enter the shielded pool never repeat an id. Then the rules create no value and spend no note twice, or else we can point to a collision or a forbidden preimage of the hash. If nobody can forge for a signing device either, then moving a note takes a threshold of its account's keys, each of which approved that transaction or is not safely held by an honest device.

To get from there to a running system, we assume that witnesses can be extracted from proofs, and that circuits and code implement the rules.

The fine print is part of these theorems. Suppose that we asked for a witness to each proof, but forgot to ask that it refer to this chain's own state. An attacker could invent another chain, on which it had deposited 90, and give a valid witness for spending that note. A pool that had only ever received 5 would then hold notes worth 95. Many of the conventions below close a gap of this kind, and [a short script](../../code/systems/recursive-safety-statements/) runs several such counterexamples on a toy ledger.

The statements come at three levels.

| Statements | Subject | Proofs |
|-|-|-|
| A1 to A7 (Section 2); R1 to R4 (Section 3) | Two models. The *base ledger* has one key per account. The *recursive ledger* adds upgrades, merged proofs, shared accounts and encrypted memos. | [The base ledger](hash-signature-ledger.md) and [its supplement](hash-signature-ledger-games.md); [the recursive ledger](recursive-pruned-ledger.md) and [its supplement](recursive-pruned-ledger-privacy.md) |
| Z1 to Z7 (Section 4) | The way from block proofs down to these models, and one privacy bound | [The end-to-end analysis](recursive-design-end-to-end.md); [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md); [the signer](../signing/recursive-hash-signer.md) |
| T1 to T6 (Section 5) | The design's own rules | Appendix D of [the specification](recursive-design-specification.md) |

Those pages state only some of the conventions of Section 1, so the wording here is the full one, unless a statement points elsewhere. Their hypotheses and limits apply here too. Appendix A says which clauses Lean proves, and where its theorems are narrower than our wording or differ from it in form. The labels C, P, A, R, Z and T are this page's own.

The forgery bound A7 and Section 4 treat classical attackers, in Section 4 because the extractor reads the attacker's randomness. The base ledger's forgery bound also covers quantum attackers whose moves are classical, given witnesses and assumptions that hold against them (Part 1 of [its supplement](hash-signature-ledger-games.md)). The other statements involve no probabilities, and hold whoever produced the chain and its witnesses.

## 1. Conventions and assumptions

Conventions C1 to C12 always hold. Assumptions P1 to P8 hold where a statement names them, except that every clause on liveness (spending, proving again, restoring) takes P8 unless it says otherwise. Both lists also govern the recursive ledger, the end-to-end analysis, the specification and [the short account of the design](recursive-design.md).

### The ledger in brief

The two ledgers' pages give the full definitions. Here is enough to read the statements.

**Notes.** A *word* has 256 bits. A note has an address $\mathrm{pk}$, a value $v$, a *nonce* $\psi$ and a blind. Address and blind hash to its *owner word* $\kappa$, and $(\kappa,\psi,v)$ hashes to its commitment $\mathrm{cm}$. With its owner's keys, a note determines a secret $\mathrm{mk}$. From $\mathrm{mk}$ comes one *nullifier* $`\mathrm{nf}_f`$ for each *epoch* $f$, a span of $E$ blocks.

**Transactions.** A transaction has $n$ *actions*, each a spend or an output, in *groups* of $C$. Group $j$ publishes one hash, its *descriptor* $A_j$, which hides its actions, their keys, a running sum of values and a *last epoch* $\bar{e}$ in which it may be proved. The last group also hides a *fee note* $`(\kappa_{*},w,\mathrm{cap})`$, which sets aside a value $w$ for the fee and the change.

The *signed data*, or effecting data, hash to the transaction's identifier $\mathrm{tx}$. They include the descriptors, a memo, and three fields for the *transparent pool*, Zcash's public coins. These are the *public balance* $\mathrm{vb}$ that leaves the shielded pool, the $\mathrm{id}$ of a transparent input (or 0), and the transparent part $\mathrm{ext}$.

**Versions.** A transaction that was signed once can be proved many times, and each proved instance is a *version*. A version is proved at an *anchor* $`\mathrm{an}_{\ell}`$, a hash of the state after $\ell$ blocks. It states that anchor's epoch $e=\mathrm{ep}(\ell)$, which trails the chain by a *lag* of $L$ blocks. Each action publishes a *pair* of words: $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$ for a spend, and $(\mathrm{cm},\psi)$ for an output. The version also picks a fee of at most $\mathrm{cap}$. That leaves the *change*, a note of value $w-\mathrm{fee}$ with commitment $`\mathrm{cm}_{*}`$. This commitment and the first word of each pair become *leaves* of the note tree.

**Epochs.** The two words of a pair are dated $e$ and $e+1$. In epoch $y$, validators *record* the word dated $y$ in a set $F_y$. They keep two such sets, and turn each closed one into an *epoch tree*, a Merkle tree of the gaps between its sorted words. To spend a note born in epoch $b$, the prover shows that $`\mathrm{nf}_f\notin F_f`$ for $`b\le f<e`$, by one *read* of each epoch's tree. The *age cap* $K$ limits the reads of a group.

The two models use the base ledger's binary epoch trees. The design as specified uses 4-ary trees chained under a hash of their own (Part 2, step 7 of [the base ledger's supplement](hash-signature-ledger-games.md)).

**Proofs.** Each group has a value statement $V$ and a signature statement $S$. The hash of either's instance is an *item*, and a version's items hash to its *digest*. A *stamp* lists versions under one anchor. One proof covers its *root*, the hash of their digests and that anchor.

In the recursive ledger, the witness of such a proof is a *derivation*, a list of *steps*. A *pay* step checks $V$. A *val* step does the same, but in place of the reads it takes a *cache*, facts of absence that earlier steps proved. Other steps check signatures, merge proofs, and *lift* a proof to a newer anchor.

**Rules.** Proofs check the rules V, S and W, validators check N, and the signing device checks D. The base ledger defines V1 to V8, S1 to S3, N1 to N6, D1 and D2, and the recursive ledger defines the rest.

| Rule | What it checks |
|-|-|
| V1 | The anchor opens to $e$ and to the roots of the note tree and the epoch trees. |
| V2, V3 | The witness opens the previous descriptor and its own, and carries the running sum from one to the other. |
| V4 | New nonces derive from an input of the transaction. |
| V5, V6 | Values, fee and epoch are in range, and the change and the pairs are computed correctly. |
| V7, V8 | Each spent note is a leaf, and its past nullifiers are absent. |
| S1 to S3 | The group's keys belong to one account, which signed $\mathrm{tx}$ for a range of groups that includes this one. |
| W1 to W3 | A quorum too large for one group continues in the next, with its signers in rising order. |
| N1 to N3 | Counts and $\mathrm{vb}$ are in range; anchor and epoch are recent; the version's words are distinct. |
| N4 | Neither word of a pair is already recorded under its date. |
| N5, N5′ | The proofs are accepted; in N5′, a derivation outputs the stamp's root. |
| N6 | The transparent pool accepts its part. |
| N7, N8 | The transaction is for the current upgrade and has not expired; the block's sizes, caps, order and net outflow pass. |
| D1, D2, D2′ | The request gives the descriptors, and its values fit $\mathrm{vb}$; in D2′, it covers the whole transaction and balances. |
| D3 to D5 | There is a deadline; the threshold fits; the memo is correct. |

### Numbers, hashes and breaks

**C1 (numbers).** Numbers are natural, fit their fields, and are packed without overlap. Anything else is not a note, version or request. Values, fees, epochs and seat numbers have 64 bits, indices 128, ids 256, and epochs inside epoch trees 24. Only the public balance can be negative, and its absolute value is at most $\mathrm{MAX}$, which the two ledgers call $M$. Only the running sum wraps: sums and comparisons in statements are in the integers. Bits are 0 or 1, and to *rise* is to increase strictly.

**C2 (parsing).** A *call* of the hash is a tag with well-formed arguments. Lists carry their lengths, so distinct calls are distinct inputs. Tags include the network and the ledger identifier. Each kind of tree has its own tag, and a path has exactly its tree's depth. (In the specification's epoch trees, a path runs down to a leaf, which the tags identify.) A version has $n$ pairs and $\lceil n/C\rceil$ descriptors. An item hashes its whole instance, except that for $V$ the root adds the anchor, and a digest hashes all items. A nullifier is one call, even where circuits compute it in two steps.

To see why paths need this care, take a 2-of-3 account whose tree of keys uses one tag for leaves and inner nodes, and let paths be too long. A malicious member registers, as its keys, the hashes of two further leaves. With paths one step deeper it then counts as two members, and no collision has occurred.

Every hash that compresses has collisions, so a statement cannot assume that there are none. Following [Rogaway](https://eprint.iacr.org/2006/281), it says where to find one. A claim holds *up to a break* if it is true or there is a break in the following sense.

**C3 (breaks).** A statement *lists* the finitely many calls that compute the objects that it names. Among them are:

- a chain's digests, id words, mints, trees and epoch trees, with all its anchors and roots;
- rosters of keys, and the tests and the signed or shown words of each witness, device run and enrollment (C8, C9), but not the calls inside signers and KEMs, or the masks of memos;
- each nullifier, named with its epoch, and each note of an account, named with its blind;
- the headers of proofs, and the hashes of their *ports*, the values that parts of a proof share;
- the keyed links by which a sync service, which proves absence for wallets, chains its words. These start from one constant, though in the recursive ledger they may start anywhere.

A *break* is one of three things:

- two different listed calls with one value, even under different tags;
- a listed call whose value is 0 or, in claims on liveness, all ones;
- a named witness that opens the simulation trapdoor.

One witness is fixed for each item of each named version, at each position where it occurs. What a version *spends* and *makes* is read from these witnesses.

The *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): circuits accept a hash preimage of a fixed value in place of a witness (Section 2 of [the recursive ledger](recursive-pruned-ledger.md)). Nobody generates such a secret, since the value is derived from the public ledger identifier by a different hash. But whoever found a preimage could forge proofs.

### Chains, upgrades and value

**C4 (chains).** A *chain* is one line of complete blocks from the empty state. Each block is *accepted* by the validators' tests, under the row (C5) of its height. A statement may drop tests by name, and on this page the single use of ids is a separate assumption, P4. *Mined*, *once* and *leaf* refer to one chain, and fork choice is not modeled.

Every version lies in one stamp of its block (in the base ledger, alone), at an anchor that passes N2. On a *witnessed* chain, witnesses are at that chain's anchors, no higher than their block, and a cache counts only as the output of a derivation. Validators keep what they need to undo blocks: the blocks, the tree words that they replaced, the dropped sets and anchors, and the counter (C6). A checkpoint stands for a line of accepted blocks.

**C5 (rows).** Upgrades are the *rows* of one trusted *table*, whose first heights rise from 0. Validators, devices and readers of memos read the table alike, although devices and readers may lack its last rows, never its first. The base ledger has one row, with no branch number or mode.

- All rows share the epoch length, the lag, $\mathrm{MAX}$, the tree depths (except that of the specification's epoch trees), the tags, the hash and the signers. Sharing a signer means sharing its parameters and its id, which differs from every ledger identifier.
- Each row has its own *branch number* and circuit key, one of the four modes below, and at least one slot for a signature. It has $`0<C\le 60`$ and meets the base ledger's size inequalities, among them $`(n_{\mathrm{max}}+2)\mathrm{MAX}<2^{64}`$, where $`n_{\mathrm{max}}`$ bounds $n$.
- No row allows *virtual* (valueless) actions or, outside R4, shares among co-payers.
- A version is read under one row, that of its branch number $\mathrm{br}$. If a statement drops N7 by name, it is the row of its block. Devices refuse unlisted branch numbers.
- The rules on sizes, caps and order read one block.

The bound on $`n_{\mathrm{max}}`$ keeps the 64-bit running sum from hiding a surplus, and on the cycle the design's other caps do not imply it. At $\mathrm{MAX}=2.1\cdot 10^{15}$, [we compute](../../code/systems/recursive-safety-statements/wrap.py) that the inequality first fails at 8,783 actions, against the $`n_{\mathrm{max}}`$ of 4,095 in §16 of the specification. A transaction of 8,783 actions would still fit the cycle's caps on groups, leaves and bytes.

**C6 (the pool).** *Supply integrity*, the claim that no value is created, is measured against public flows. A *mint* is a note made in the clear: validators hash its leaf from an id, an owner word and a value of at most $\mathrm{MAX}$. It counts as a made note, but lies outside claims on displays. The *counter*, or pool balance, starts at 0 and equals mints, less public balances and fees. Validators test it against each block's net flow. A transparent part serves one version. The *net* of some groups is their inputs less their outputs, and less $w$ only if the last group is among them.

**C7 (notes).** A *made* note is a triple $(\kappa,\psi,v)$. A note that is named in a claim on cover (A2), nullifiers or accounts is written out with keys that give its address, and such notes are told apart by commitment. A note is *of* an account if a blind and the account key (C8) give its owner key $\mathrm{ak}$, the part of its address that governs spending.

A note is *credited* if it is a leaf and no version on the whole chain has a pair that starts with the note's nullifier for that version's epoch $e$. This is the test by which a wallet counts a note as unspent, and a wallet credits a commitment once. In safety claims, a chain or version *shows* only the words of its pairs. Cover, distinctness of nullifiers and true values are claimed of named notes only if they are leaves.

### Accounts and devices

A *device* holds a seed and displays what it is asked to sign. The *host*, the untrusted computer that drives it and makes the proofs, sends it *requests*. Each describes a *range* of a transaction's groups. For a transaction with no shielded input, the host signs under a *one-time key* of its own.

In the recursive ledger an account has a *roster*: a label, a threshold $\mathrm{thr}$ and a list of *seats*. Each seat holds two public keys, $\mathrm{vk}$ for signatures and the *token key* $\mathrm{tk}$. A device derives their secrets from its seed, the label and a type, single or shared. The threshold, these keys and a viewing key $\mathrm{vr}$ hash to the *account key* $\mathrm{avk}$. A device *enrolls* a roster by returning a MAC, which later requests must carry.

A single account's $\mathrm{vr}$ comes from its seed. A shared account's roster also holds a secret *part* from each seat and any keys for the transparent pool, and these hash with the label to $\mathrm{vr}$.

A row's *mode* is its way of checking that enough seats signed, and each group has $\lambda$ *slots* for their signatures. Section 3 of [the recursive ledger](recursive-pruned-ledger.md) defines four modes:

- *Quorum* (Qu) puts all the signatures in each group's slots.
- *Spread* (Sp) also lets a *wide* quorum, one with $\mathrm{thr}>\lambda$, run over several groups.
- *Cycle* (Cy) counts signers from one recursive step to the next.
- *Either order* (Eo) uses *tokens*, signatures under a blinded $\mathrm{tk}$. It lets the host prove without waiting for one of the devices, the *linked* one.

A mode *reads* one of a seat's two keys, and with it the secret behind that key. Eo reads $\mathrm{tk}$, and the other three read $\mathrm{vk}$.

**C8 (accounts).** An account is its key $\mathrm{avk}$, named together with its roster, and a device is its seed. We count seats, not devices or people. A seat is *lost* for a row unless both of these hold:

- its keys $\mathrm{vk}$ and $\mathrm{tk}$ are those that one uncorrupted device gave out for one type and label;
- the attacker took neither the secret that the row's mode reads nor one from which that is derived.

Both *lost* and *uncorrupted* are judged when play ends. A device enrolls a roster under its keys for that roster's label, and enrolls a single account only as its seed gives it. In the base ledger an account has one seat, which is lost if corrupted.

**C9 (runs).** A *run* is a request that passed the tests of an uncorrupted device, and that its user approved. In the recursive design these tests are the MAC, the row, D1, D2′ and D3 to D5. Claims on a run's display are about versions with the $\mathrm{tx}$ that it signed, and about effects in the shielded pool.

A seat *ran* if the run's key, the one that the mode reads, is that seat's. A run *lists* a note if it has the note as an input, at some value, unless we say otherwise. Actions, outputs and input names are listed as such. In the recursive design, each output that is neither the account's own nor *void* (padding, with $\mathrm{pk}=0=v$) gets one payee line on the display, and there is no other payee line. Under a host's one-time key no spend is listed, and the host may sign another $\mathrm{tx}$ over the same groups.

**C10 (forgery).** A *forgery* is one of two things:

- A signature or token, held in a named witness, that verifies under the key that the mode reads at a seat that is not lost, on the word that this witness checks, although no run signed that word under that key. For a token, the key is $\mathrm{tk}$ with a blind that a named witness holds, and a run's token with any blind counts as signing.
- A MAC that an uncorrupted device accepts, on data on which it gave none.

### Edge cases

**C11 (degenerate values).** We require $C,\lambda,n\ge 1$, tree depths $d,d'\ge 1$, and $`L<E`$. A threshold of 0 counts as 1. An empty tree has the root 0, by no call, and an empty epoch has one gap. A bound on a probability says nothing if it exceeds 1.

**C12 (ambiguity).** Where the words of a *rule* can be read in two ways, its Lean definition decides. For the two ledgers these are the definitions of their Lean models, with Eo as in Section 3 of the recursive ledger. For the specification and the short account it is the Lean program that the specification follows. This applies to rules only, and not to claims.

### Assumptions

The first two assumptions connect a real chain to a witnessed one.

**P1 (extraction).** A feasible extractor outputs witnesses or derivations for all accepted proofs, in one list for the chain. That includes inner proofs and the blocks behind checkpoints. The extractor reads all provers' randomness and all replies of devices, but has no honest seed and gets no new reply.

The extractor has to be feasible, because the bare existence of a witness binds no attacker. We assume it, as is usual for recursive proofs, since a circuit that computes its own challenge hash leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). We put no bound on its failure, so the results that use P1 come with no figure in bits.

P1 is a strong assumption, but the witnesses that it hands over satisfy only each proof's own rules. What the theorems add is that these local rules keep the whole chain safe, although validators forget old epochs.

**P2 (circuits and code).** Circuits and validators implement the stated rules. This covers the constraints of inner proofs and their wiring, at the row's constants and ledger identifier. The evidence is reading, tests and, for the specification's circuits, the mechanical check of its Theorem 5.

**P3 (hashing).** No break is found. Section 4, T5 and T6 reach down to bytes only for fixed circuits that call BLAKE3 in [our own keyed modes](hash-modes.md), so there the assumption covers those modes too.

**P4 (ids).** A version's nonzero $\mathrm{id}$ is a transparent input that it takes. No two versions on a chain share one, and no two mints share an id.

**P5 (the transparent pool).** The transparent pool funds mints and deposits, and allows a deposit only with a nonzero $\mathrm{id}$. It pays as signed, and takes an input only on its owner's approval of the transaction's $\mathrm{tx}$.

**P6 (keys).**

- *Seeds* are uniform, independent and used for nothing else. The calls under one secret form a PRF, and a secret serves only its own derivation.
- Each *signer* in use is a function of key and message. For tokens it also reads the blind, and takes its randomness from the seed's PRF, at an input that no other use shares and that fixes the type, the label, the message and the blind. It is existentially unforgeable under chosen messages, within its cap on signatures if it has one. MACs are whole words.
- *Users* have one faultless firmware, in which a seat's keys sign only in runs. (The specification's internal sign-and-verify test is not modeled.) Rosters are founded honestly, on fresh labels, and compared on screens.

**P7 (memos).** A word in the memo, its *memo version*, fixes the KEM and all lengths for everyone. The keys that this KEM generates pass its key test, and its encapsulation answers on keys that pass. Readers know the memo version and scan the whole chain. *Fingerprints*, the hashes by which a device displays addresses, are compared whole.

**P8 (liveness).** Signers of messages are correct, the tokens of the plan at hand verify, and proofs are complete. For R3 this means the recursive ledger's steps, of any width, and for the end-to-end analysis it means that page's assumption (Lv). There is an archive of the chain, and room for one more block. There is a threshold of enrolled seats whose users approve or, with no input, the host's key. Notes' ages are within the cap, or there are caches of $C$ facts. The table is *sound*:

- rows are only added, and epoch trees fit their depth;
- the largest threshold allowed, $`\mathrm{thr}_{\mathrm{max}}`$, is at least 1, never falls, and equals $\lambda$ except in the spread mode;
- each row lists a memo version, and its sizes and caps admit a plan (Section 3) with one input and no payee, at every threshold up to $`\mathrm{thr}_{\mathrm{max}}`$.

The base ledger needs neither table nor enrollment. Liveness here is the ability to make a valid transaction: P8 does not say that a miner includes it or that the transparent pool accepts it.

## 2. Supply integrity and spend authority

A1 to A3 say that no value is created and that nobody can spoil another's note. A4 to A7 give *spend authority*: only approved spends pass. They restate Theorems 1 to 3 and Corollaries 1 and 2 of [the base ledger](hash-signature-ledger.md), Corollary 4 of [its supplement](hash-signature-ledger-games.md), and Lemma 10, Theorems 8(a), 8(b) and 9 and Corollary 5 of [the recursive ledger](recursive-pruned-ledger.md). The epoch trees are the base ledger's. The hash $H$ is any function, and A1 to A6 hold up to a break.

In Sections 2 and 3 a chain is *witnessed* if:

- it meets N4 and P4;
- each version, in block $h$ of epoch $y$, meets N1, N3 and $y-1\le e$;
- each group of that version has a witness of V1 to V8 at some $`\mathrm{an}_{\ell}`$ with $\ell\le h$.

In the recursive ledger the chain also meets N7, and the witness is instead a pay or val step in a derivation of that block's row. This asks for no signature, whereas on the two ledgers' pages the word also asks for $S$ or the mode. The *made* notes are the triples $(\kappa,\psi,v)$ of outputs, changes and mints.

### No value is created

The first statement says that merging and caching lose nothing. However the proofs under a stamp were combined, each group has its own witness somewhere in the derivation, and a cached fact of absence is as good as the reads.

**A1 (stamps and caches).** Let a derivation, by steps of the row of block $h$, output the root of a stamp of that block, under $\ell\le h$. Then each group of each listed version has a pay or val step in it, at an anchor of the chain no higher than $h$. The group also passes the row's mode, on slots and tokens of the derivation's steps.

Suppose that all versions on a chain meet N1 and V6. Then a pay or val step of a derivation, at one of the chain's anchors, has $`\mathrm{nf}_f\notin F_f`$ for each of its spends and all $`b\le f<e`$.

**A2 (supply integrity).** On a witnessed chain:

- (a) Each version's inputs equal its outputs plus $(w-\mathrm{fee})+\mathrm{vb}+\mathrm{fee}$.
- (b) Each spent note was made, with its value, in an earlier block.
- (c) No $\mathrm{cm}$ or $\mathrm{mk}$ is spent twice.
- (d) No $\psi$ or $\mathrm{cm}$ is made twice.
- (e) No two versions share $\mathrm{tx}$ or a descriptor, and no word occurs twice among the pairs and $`\mathrm{cm}_{*}`$.
- (f) The counter equals the value of the notes that are made and unspent. It *covers* credited notes: any of them with distinct $\mathrm{cm}$ sum to at most the counter.

Cover is the form that a wallet cares about, and it holds even without N3, N7, V4 and P4. That deposits and mints were funded is the transparent pool's duty (P5), and is not part of A2.

An attacker who cannot create value might still destroy it. It could pay someone *twins*, two notes with one nullifier, of which only one can be spent (Faerie Gold). It could *burn* a note by publishing its nullifier. Or it could *preempt* a pending transaction by getting one of its words mined first. None of these works, short of using up the victim's own input.

**A3 (no twins, burning or preemption).** On a witnessed chain:

- (a) Notes whose $\mathrm{cm}$ are different leaves share no $\psi$ and no nullifier.
- (b) A mined action that shows a nullifier of a leaf spends that note, and no two mined actions show nullifiers of one note.
- (c) Let a version $Y$ meet N1 and have witnesses as above, at anchors of the chain. If a mined version shows a word of $Y$'s pairs, or makes a $\psi$ that $Y$ makes, then it spends an input of $Y$ or has $Y$'s nonzero $\mathrm{id}$.

### Only approved spends pass

The device and the prover both open the same descriptors. Short of a break they open them alike, so within its range, the request that the user approved is what the proof does.

**A4 (displays).** Let a version $Y$ meet N1 and have, for each group, a witness of V2, V3, V5 and V6. Take one or more runs on its $\mathrm{tx}$.

- (a) Each run has $Y$'s signed data and, group by group of its range, exactly $Y$'s actions: their kinds and their $\kappa,\psi,v$. The inputs there are notes of the key that the run put under $\mathrm{ak}$. A group of the range has a fee note exactly if it is $Y$'s last.
- (b) If the range holds that group, the change goes to the fee note's $`\kappa_{*}`$, with value $w-\mathrm{fee}$, and $\mathrm{fee}\le\mathrm{cap}\le w$. For each $\bar{e}$ of any run's range, $Y$ is mined only below height $(\bar{e}+2)E$.
- (c) Two runs have disjoint ranges, or else one range and one key under $\mathrm{ak}$. The groups that lie in no range have a net (C6) of at least 0 if $\mathrm{id}\ne 0$ or some range holds the last group. Otherwise their net is at least $\mathrm{vb}$.
- (d) With or without runs, two such versions with one $\mathrm{tx}$ agree in inputs, outputs, $`(\kappa_{*},w,\mathrm{cap})`$ and all $\bar{e}$. They can differ only in $\ell$, $e$, nullifiers, fee and $`\mathrm{cm}_{*}`$ and, under Eo, in the blinded key $\mathrm{ot}$ that the stamp carries.
- (e) In the recursive ledger, ranges are whole. $Y$ is mined only in the row of $\mathrm{br}$, and not above its expiry height $\mathrm{ex}$ if $\mathrm{ex}\ne 0$. A run used the $\mathrm{vr}$ of each input's named account.

A4 says that a run, if there is one, was told the truth. A5 says that there must have been runs, or lost seats in their place.

**A5 (spend authority).** Let $Y$ be as in the first sentence of A4, with or without runs. Let it have witnesses of $S$ or, in the recursive ledger, pass the mode of its row. Name an account, and suppose that one of these holds:

- a spend in group $j$ shares $\mathrm{pk}$, $\mathrm{cm}$ or a nullifier with a note of the account;
- a run under the account's $\mathrm{avk}$, and not under a host's key, computes $A_j$.

Then, unless there is a forgery (C10), there are $\max(1,\mathrm{thr})$ distinct seats, each of which is lost for that row or ran on $\mathrm{tx}$ under $\mathrm{avk}$ with $j$ in its range.

Together these say what an owner can rely on over a whole chain.

**A6 (owners).** Take a witnessed chain with no forgery, whose versions all have witnesses of $S$ or, in the recursive ledger, pass the mode. An account is *safe* at a block if fewer than $\max(1,\mathrm{thr})$ of its seats are lost for that block's row.

- (a) Let a mined version show a nullifier of a note of an account that is safe at its block. Then there is a run on its $\mathrm{tx}$, under that account's $\mathrm{avk}$, that lists the note at some value. If the note is a leaf, this is its true value.
- (b) Let ranges be whole. Call *held* some named notes of accounts that are safe at all blocks, and let these include all inputs of versions that have a run, counting only runs for these accounts. Then three amounts sum to the value, not held, that is made by mints and by versions with a run. They are $\sum(\mathrm{vb}+\mathrm{fee})$ over the versions without a run, the held value that those versions make, and the unspent value that is not held.
- (c) In the recursive ledger a device also displays *input names*, one hash for each input's $\mathrm{cm}$ and for a nonzero $\mathrm{id}$. Two $\mathrm{tx}$ whose runs share a whole input name are not both mined.
- (d) In the recursive ledger, for each $\mathrm{avk}$, an uncorrupted device runs from only one seat, the one at which it enrolled.

With A2 to A4, part (a) gives Corollary 1 of the base ledger. Part (b) balances the books of everyone else: their net withdrawals and fees, their payments to the held side and what they still own add up to exactly what was paid or minted to them. Part (c) lets a user retry a payment without paying twice, by checking that both attempts display a common input name.

It remains to bound the probability of a forgery.

**A7 (forgery).** Assume P6, except for its clause on founding rosters. The attacker gets public and viewing keys, writes requests, corrupts devices and outputs the witnesses. In the recursive ledger it also writes rosters, gets the parts that members contribute to a shared viewing key, and may take individual secrets, the $r$ behind a $\mathrm{vk}$ or the $\mathrm{ask}$ behind a $\mathrm{tk}$. A forgery without a break then has probability at most $U(\epsilon_1+\epsilon_2)$ in the base ledger, and at most

```math
U(\epsilon_1+\epsilon'_1+8\epsilon_2+Q_m2^{-256})
```

in the recursive ledger. Here:

- $U$ counts devices, multiplied in the recursive ledger by the most pairs of type and label that are asked of one device;
- $\epsilon_1$ and $`\epsilon'_1`$ bound forging on a new message under one key, for the signer of messages and the signer of tokens, when the attacker chooses messages and blinds;
- $\epsilon_2$ bounds the advantage against each PRF;
- $Q_m$ counts the whole-word MACs tried.

The advantages $\epsilon_1$, $`\epsilon'_1`$ and $\epsilon_2$ are those of programs that run the attacker once and play the devices, so their time includes the devices' honest signing. A forger is given as many signatures as the attacked key makes, so P6 covers its term only while no key passes its cap. Section 3 of [the signer](../signing/recursive-hash-signer.md) works out what honest signing costs its own bound at $2^{30}$ keys.

The proofs are in Section 4 of the base ledger and Section 3 of the recursive ledger.

## 3. Pruning, delivery and spending

A ledger that refused everything would be safe. The next statements say that this one is also usable: validators can forget, payees can find their notes, and owners can spend them. They restate Theorems 4 and 5 of [the base ledger](hash-signature-ledger.md), Theorems 8(c), 10 and 11 of [the recursive ledger](recursive-pruned-ledger.md), and Proposition 2 of [its supplement](recursive-pruned-ledger-privacy.md).

The rules are the recursive ledger's, with the base ledger's epoch trees, and a chain has $h$ blocks. R1 holds for any hash. The rest is for witnessed chains (P1, P4), up to a break.

### Validators can forget

**R1 (pruning).** Take an accepted chain whose next block, block $h$, lies in epoch $y$. Let a validator keep:

- $h$, the sets $`F_{y-1}`$ and $F_y$, and the anchors with $\mathrm{ep}(\ell)\ge y-1$;
- two *frontiers* of $d'$ words each, the right edges from which the note tree and the tree of epochs can be extended;
- in the recursive ledger, a frontier of $\log_2 E+2$ words, a root and a count, for its trees of anchors, and the counter.

These, the block and the table decide all rules except N6 and those on ids, and they give the state after an accepted block. That state has at most $(2E-1)\nu$ recorded words and $2E$ anchors, where $\nu$ is the largest number of leaves that any row allows in a block. The data for undoing blocks (C4) are extra.

### Payees can find their notes

A payee learns of a note from the transaction's encrypted memo. The host writes that memo, and could strand the note by writing garbage, so the device checks it (D5). A wallet then runs *Scan*, which tries its keys on every memo and lists the notes that it finds, each under the index $k$ of one of its addresses. *Accept* is its test that such a note is on that address and is credited.

An output can be a payment to a payee, a void output, or a *return note*, which carries the unspent remainder back to the payer. It is *displayed* if it is neither a return note nor void, and the first listed payee that gives it is not the account's own.

**R2 (delivery).** Assume P7. Let a mined version have a run on its $\mathrm{tx}$ that passed D1, D2′ and D3 to D5 for $(\mathrm{avk},\mathrm{vr})$, under that key or a one-time key.

- (a) The version's outputs are the run's. Scan under $(\mathrm{avk},\mathrm{vr})$ lists the change, at $w-\mathrm{fee}$, and each output that is neither void nor displayed.
- (b) Let an output be displayed with the whole fingerprint of address $k$ of any account. Then Scan under that account's keys lists it under $k$, unless its KEM ciphertext is invalid under the key that $k$ picks, or decapsulates to another shared secret.
- (c) The inputs sum to the displayed outputs, the notes that Scan lists in (a), each counted once, $\mathrm{vb}$ and the fee, and $\mathrm{fee}\le\mathrm{cap}$. Take a note that Scan lists from any mined version or mint. Or take one on address $k$ that a run on a mined $\mathrm{tx}$ holds, with its value, as an output or, less the fee, as the change. Accept credits that note exactly while no mined version spends it.

R2 says nothing about $\mathrm{ext}$, about another $\mathrm{tx}$ over the same groups, or about whether Scan finds mints.

### Owners can spend

A *plan* is a payment laid out for approval, with its randomness and memo made by honest code. It has:

- a row, a memo version that the row lists, and $`1\le\mathrm{thr}\le\mathrm{thr}_{\mathrm{max}}`$;
- $i$ inputs with distinct $\mathrm{cm}$, on the account's own addresses, where $i\ge 1$ or $\mathrm{id}\ne 0$;
- $m$ payees that pass D5's tests: a well-formed key, the right memo version, the right bit for an own address and, for such an address, the account's $\mathrm{pk}$;
- values within $\mathrm{MAX}$ that balance.

It adds a return note, puts $w=\mathrm{cap}$, and pads with void outputs up to

```math
c=\max(m,\lceil(i+m+1)/C\rceil,\lceil\mathrm{thr}/\lambda\rceil)
```

groups, where $`Cc\le n_{\mathrm{max}}`$ is required. The three terms make room for the payees' memo entries, the actions and the signatures.

Any distinct seats *fit* a plan, with two exceptions. In a wide quorum they must meet W3, in rising order, and a linked seat must run on the plan's word $\eta'$, from which it blinds its token key (Section 3 of [the recursive ledger](recursive-pruned-ledger.md)).

An approved plan $P$ can be proved later, at an anchor and fee that the host chooses within limits. Take a position in block $h$, after versions that keep the chain witnessed. The triple $(P,\ell,\mathrm{fee})$ is *due* there if:

- $`\ell\le h<(e+2)E`$ and $e=\mathrm{ep}(\ell)\le\bar{e}$;
- $\mathrm{fee}\le\mathrm{cap}$, and N7 holds;
- the inputs are leaves below $\ell$ and are credited up to that position, and $\mathrm{id}$ is 0 or unused;
- $\mathrm{thr}$ seats that fit ran on the plan or, if it has no input, the host's key signs;
- the inputs' ages sum to at most $K$ in each group, or the row has caches of $C$ facts.

The next statement makes three claims. A due plan can be proved, the default choice of anchor leaves time to mine it, and the seeds and roster suffice to spend a known note that is within the age cap. For a shared account that means the whole roster, with the absent members' parts, because a note's nullifiers depend on $\mathrm{vr}$.

**R3 (spending).** Assume P7 and P8.

- (a) Enrolled devices that know the row accept, with their MAC, a plan that meets D3 and has at most four own notes of value. The signed data and the witnesses of authority read neither $\ell$ nor the fee. Where the plan is due, honest code, given the keys, plan, roster, requests, replies and chain, outputs a version and steps that pass N1 to N4, N5′, N7 and the counter. Order, sizes, caps and N6 are not claimed. From $\ell$ on, N2 leaves $E-L$ heights or more.
- (b) Let $`56<E-L`$. On a chain of $`\ell^{*}\ge 18`$ blocks, the default anchor has $`\ell=8\lfloor(\ell^{*}-10)/8\rfloor`$. Then N2 holds for $`\ell^{*}\le h\le\ell+56`$, which is 40 to 47 heights. For each such $h$, it takes at most one lift to get from $`\mathrm{an}_{\ell}`$ to the anchor at $16\lfloor h/16\rfloor$, where a block's stamps are anchored by default.
- (c) Let Accept credit to an account a note $N$, on address $k$ and born in epoch $b$. Let $\mathrm{ep}(h)\le b+K$, or let the row have cache steps. From the roster, the table, the chain, $(k,N)$ and the seeds of $\mathrm{thr}$ enrolled seats, honest code computes a spend of $N$, with its steps, that passes all rules but N6 when alone in block $h$. In the other direction, and with or without P8, no block of an epoch above $b+K+1$ spends $N$ if its own row has that $K$ and no cache steps.

Part (c) is about the model's steps and epoch trees, and does not cover the specification's. Theorem 5 of the base ledger makes the corresponding claim for its own plans, which have one row, one key, any memo, any $w\ge\mathrm{cap}$ and no padding. Its exact wording is on that page.

### Paying together

The recursive ledger has an option, off in the recursive design, that lets several payers fund one transaction. Each approves its own range of groups, and may list an output outside that range as *outer*, to fund a share of it. The last statement says that their money does not pay for outputs that none of them saw.

**R4 (shares).** Let a version meet N1 and have witnesses of V2, V3, V5 and V6. Take runs on its $\mathrm{tx}$, on distinct ranges, that pass D1 and, in place of C9's other tests, the rules in Part 1 of [the recursive ledger's supplement](recursive-pruned-ledger-privacy.md). Together they fund at most $v$ of each output, and between 0 and $\mathrm{vb}$ of the public balance.

Take the outputs that lie in no range and that no run lists as outer, together with $w$ if no run holds the fee note. They are worth at most the inputs outside all ranges plus, if $`\mathrm{vb}<0`$, the deposit that no run takes. That deposit is 0 if one run funds all of $\mathrm{vb}$.

## 4. From block proofs to the ledger

A validator never sees a witness. For each stamp it sees one short *block proof*, which verifies other proofs, which verify others in turn. How do we get from there to a witnessed chain? We assume an extractor that returns the wire values of every circuit in that tree. Each circuit performs one step of a derivation, so reading the tree from its leaves upward gives the derivation that A1 needs.

Z1, Z4 and Z6 restate Lemmas 2 to 4 of [the end-to-end analysis](recursive-design-end-to-end.md), Z2 and Z5 its Statements 1 and 2, and Z7 its Theorem 1(a). Z3 restates Lemmas 5′, 6′ and 7′(a) of [the signer](../signing/recursive-hash-signer.md).

Every row here has that signer, the cycle mode and sixteen circuits. Z1 to Z6 assume P2, and Z6 and Z7 assume P4. For [the 81 kB variant](../recursion/self-verifying-proof-format.md), the mechanical check, run as compiled code, accepts the circuits of [our prover](../../code/shared/recursive-proof/) at a test network's constants.

### What the extractor returns

The attacker is a feasible classical *machine* that plays hosts, all provers, sync services, miners and users. It sends devices the ten requests of §7, but none whose reply holds a proof. (Here and below, § refers to Appendix A of [the specification](recursive-design-specification.md).) It may corrupt devices, or take an account's secret, the $\mathrm{sk}$ of one type and label. It ends with a chain (C4) and with named notes, rosters and versions.

In this section a *table* is an assignment to a circuit's wires. A proof's public words are its circuit's id, a rank, and a *header*, a hash that binds its output. Validators verify a block proof with the routine *Check*, which computes a header whose output is the stamp's root. Some circuits also verify an *inner proof*, made in a second proof system, that words are absent from old epochs.

P1 now means that whoever exhibits a feasible machine can exhibit a feasible extractor for it, which outputs a finite list of tables with these two properties. A machine's cost includes the making of any advice that it uses, such as proofs written into its code.

- **(E1)** For each stamp, some listed table satisfies its row's circuit for block proofs, at the header that Check computes. For each child proof that a listed table verifies, some *later* table satisfies that row's circuit at the id, rank and header named there.
- **(E2)** Each inner proof in a listed table has a table of its own, which meets [the inner proofs' constraints](../short-proofs/recursive-inner-proofs.md) on the wires of the listed table.

Asking for a later table keeps a proof from vouching for itself. A break (C3) is now on the objects that the machine's output, its requests and the list name, and every table counts as a named witness. To *give* something is to compute it by a fixed program.

The cycle mode passes a *tally* $(\mathrm{need},\mathrm{set},\mathrm{msg},\mathrm{avk})$ from step to step. It holds the number of signatures still owed, the seats already used, the message and the account. For a 2-of-3 account, $\mathrm{need}$ starts at 2, each signature from a new seat lowers it by one, and a group is authorized when it reaches 0. A table *takes* a tally if it gets that tally from a child or derives it itself.

### Supply integrity

The first statement turns tables into witnesses. Absence from old epochs (V8) is the only rule for which it needs the inner proofs.

**Z1 (from tables to witnesses).** A list with (E1) gives a break or, for each group of each mined version:

- witnesses of V1 to V7, at an anchor of the chain no higher than the version's block;
- witnesses of S1 and S2;
- a tally with $\mathrm{need}=0$ on the group's $\mathrm{msg}$ and $\mathrm{avk}$, which a listed table takes.

With (E2) as well, and up to a break, the list gives each root a derivation by its row's steps. There V8 refers to the specification's epoch trees, and has no cap on the number of reads.

A chain hides its notes, so we let the machine show that it has done harm by naming some. The claims then mirror those of A2 and A3.

**Z2 (supply integrity from block proofs).** A list with (E1) and (E2) gives a break, or else (a) holds and, given P4, so do (b) to (d).

- (a) Named notes that are credited and have distinct $\mathrm{cm}$ sum to at most the counter.
- (b) No word occurs twice among the mined pairs and $`\mathrm{cm}_{*}`$, and no $\mathrm{tx}$ or descriptor occurs in two mined versions.
- (c) No two mined pairs hold nullifiers of one named note. Two named leaves share no $\psi$ and no nullifier.
- (d) Let a named version meet N1 and have named witnesses of V1 to V8 at anchors of the chain. Its pairs share a word with those of a mined version only if the two spend a common note or have the same nonzero $\mathrm{id}$.

That deposits and mints were funded is again P5.

### Spend authority

If a thief moves an honest note, then short of a break the tables under the block proof must hold a signature that the owner's device never made. So a forger can run the thief, run the extractor, and read the forgery off the tables. This needs no inner proof, and (E1) is enough.

Z3 supplies the facts about signatures: the circuits check real ones, they count them correctly, and the signer's bound applies to the keys that devices use. A signature is *accepted* if it passes the signer's verifier $\mathrm{Vf}$. It is *windowed* if its digests lie in the set $\mathcal{W}$ of Lemma 5′, as those of honest signatures do.

**Z3 (slots and tallies).**

- (a) A solution of a slot's constraints, with its hash calls computed correctly, gives an accepted signature for the slot's key and message. An accepted, windowed signature gives a solution.
- (b) Assume (E1). Let a listed table below a stamp take or output a tally whose account has a named roster. Then, up to a break, $\mathrm{thr}\ge 1$ and the list holds accepted signatures on $\mathrm{msg}$ at $\mathrm{thr}-\mathrm{need}$ distinct seats. Conversely, unless 0 was hashed as the threshold, accepted and windowed signatures from $\mathrm{thr}$ distinct seats reach $\mathrm{need}=0$, in any order.
- (c) The signer's forgery bound, Theorem A′, holds for the keys of all accounts, derived from seeds as in P6, with three more PRF terms per key. The attacker may see all the devices' other replies.

**Z4 (a theft gives a forgery).** Assume (E1), and the firmware and derivations of P6. Let a mined version show a nullifier of a named note of an account, whether or not that note is a leaf. Then one of three cases holds.

1. There is a break.
2. There are $\max(1,\mathrm{thr})$ distinct seats, each of which is lost, or ran on the version's $\mathrm{tx}$ for this $\mathrm{avk}$ and listed the note at some value.
3. The list holds a forged signature (C10). Within the cap on signatures, it wins the game of Z3(c).

Our assumptions make the first and third cases unlikely, which leaves the second.

**Z5 (spend authority from block proofs).** Assume P1 for (E1), P3 and P6, and let no key pass its cap. The following hold unless extraction fails or a break or forgery is found, events whose probabilities we do not evaluate.

- (a) For a version and note as in Z4, the second case holds.
- (b) Take a run on the $\mathrm{tx}$ of a mined version, under an account's key or a one-time key. It has that version's signed data, the kind and $\mathrm{cm}$ of each action, the pairs of its outputs, and its change, at $w-\mathrm{fee}$. Also $\mathrm{fee}\le\mathrm{cap}$ and $e\le\bar{e}$.

With (E2) and P4 as well:

- (c) In (a), a note that is a leaf is listed at its true value.
- (d) No $\mathrm{tx}$ is mined twice.
- (e) Given P7, payees find their notes as in R2(b).

Part (c) needs more than (a) because a nullifier does not depend on the note's value. What $\mathrm{ext}$ pays, and who approves a version without spends, rest on P5.

### Privacy with real proofs

In the privacy game (Section 5 of the end-to-end analysis), the attacker builds every chain and sends pairs of *moves* to honest wallets. A move may plan a payment, *release* it as a proved version, reveal a note, or test whether a note is credited, among other things. One *side* of the pairs is run, and the attacker must guess which. The wallets and devices are those of one of the two model ledgers, and not the specification's. The public constant $\tau$ of the simulation trapdoor is drawn uniformly. By the game's rule (G2), once a plan names a transparent input, a chain may hold that input only under the $\mathrm{tx}$ of a released plan.

The privacy proof replaces the wallets' proofs by simulated ones. It must also rule out an attacker that splices an honest hash, such as a payee's commitment, into a payment of its own. A witness would expose the splice, but once the simulator has a trapdoor, an extracted table may simply hold that trapdoor. The way out is that a splice is already an event of the real game. So we extract there, once, before simulating anything.

To define that event, call an honest hash *open* if the attacker can compute its inputs from what it was shown. A released nullifier is not open, since the attacker has its value but not its preimage. A plan's *terms*, at a given epoch and fee, are the words that its version should publish: two nullifiers for each input, $(\mathrm{cm},\psi)$ for each output, and $`\mathrm{cm}_{*}`$. Let a move name a chain that passes, (G2) included. A version on that chain is *stray* if, at that move, one of these holds.

- (i) Its $\mathrm{tx}$ is that of no released plan, but one of its descriptors, a word of its pairs or its $`\mathrm{cm}_{*}`$ is a copy. A copy is an honest descriptor, nullifier, $\psi$ or $\mathrm{cm}$ that a move gave out and that is not open, or else the open $\mathrm{cm}$ of a plan's output.
- (ii) It has the $\mathrm{tx}$ of a released plan, but it lacks that plan's signed data, or has $\mathrm{fee}>w$, or lacks the value of some term in that term's position.

A *failure* is one in signing, or in a proof before the last step of a release. That includes passing a cap on calls, and having no valid input for that step.

**Z6 (stray versions).** Play one side of the game, and let the first stray version come before any failure. Then (E1) for its stamp gives a forgery, or a break for which all plans, terms and shown values count as named.

None of the sixteen circuits serves the wallets of [the base ledger](hash-signature-ledger.md). For those wallets, Z6 and Z7 take rows, circuits and a signer for the base ledger's rules, in place of those above. Z6 then has Z1 as an assumption, with S3 in place of the tally.

What remains is to hide the witness, which the last step of each release does. The simulator *plants* $\tau$, as the hash of a trapdoor that it knows, and runs that step on one fixed input, its *base*. [The hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md) of that step makes four assumptions. In brief, circuits read no mask (Z), have the stated shape (S) and accept honest values (C), and provers are deterministic given their inputs and randomness (D).

**Z7 (privacy).** Play the game with the base ledger's wallets, under the rules and assumptions of Theorem 7 of [its supplement](hash-signature-ledger-games.md), but without that theorem's ideal proofs. Let the circuits accept the wallets' data. Let the last step be a hiding one, with its randomness drawn as in the hiding analysis, and let the base be valid. Assume (Z), (S), (C) and (D), at both a uniform and a planted $\tau$. Then the advantage is at most

```math
\varepsilon_L+2(\mathsf{prf}+\mathsf{col}+\mathsf{prg}+\varepsilon+P_{\mathrm{stop}}+\varepsilon^{*}).
```

- $\varepsilon_L$ is the bound of Theorem 7, for an attacker that runs beside simulated proofs. It is taken at $Z+1$, where $Z$ is that theorem's bound on honest hashes, and its bound $Q$ on words also counts mints' leaves, and terms that were shown or are open. Both bounds must hold whatever answers the attacker gets, as must the rule that a note is revealed right after its plan or never.
- $\mathsf{prf}$ and $\mathsf{col}$ are the hiding analysis's losses for seeded randomness, $\mathsf{prg}$ for planting $\tau$, and $\varepsilon$ for hiding, counted at 8 attempts per release.
- $`P_{\mathrm{stop}}`$ is the probability of a failure, on the worse side, plus that of failing to make the base.
- $`\varepsilon^{*}`$ is the probability of a stray version before any failure, on the worse side. This is the event of Z6.

The game and the exact forms of Z6 and Z7 are in Part III of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md), which ends with all that they assume. We give the bound no numerical value. The design as specified is not an instance of it, since its wallets differ from the models' and its $\tau$ is not drawn uniformly. That constant is derived from public data by SHAKE256, whereas a trapdoor would be a preimage under a different hash, BLAKE3.

## 5. The specification's own rules

The two ledgers are models. [The specification](recursive-design-specification.md) fixes the design itself, down to its bytes and its device's screens. Do the same guarantees hold for those rules? T1 to T4 are the counterparts of A2 to A5 and R1. T5 and T6 then put them in a user's terms: the words on the chain, the notes that the user holds, and the payment that the user meant to make.

They restate Theorems 1 to 3, 4(a), 5(b) and 6 in Appendix D of the specification. T4 omits the clause that a block has only one encoding, and T5 and T6 add some clauses from their Lean forms. The step from bytes to witnesses is the rest of Theorem 5, which we cite and do not restate.

### The setting

We use the specification's words and letters. A *bundle* is the shielded part of a transaction, and its *body* is one version of it, without the proof. A *policy* is a roster's threshold and its seats' public keys, together with a hash of $\mathrm{vr}$. The letters $\mathrm{txid}$, $\mathrm{vbal}$, $\mathrm{feemax}$, $`\kappa_{\mathrm{chg}}`$ and $t$ stand for our $\mathrm{tx}$, $\mathrm{vb}$, $\mathrm{cap}$, $`\kappa_{*}`$ and $\mathrm{thr}$. We keep $L$ for the lag, which is $\mathsf{lag}$ there. A *table* is again the table of upgrades.

A block has at most $\mathrm{room}$ leaves, in a tree of depth $d_I$, and the blocks' roots form a tree of depth $d_H$. At every height the parameters obey

```math
0<C\le 60,\qquad L+1<E,\qquad n_{\mathrm{max}}<2^{16},\qquad (n_{\mathrm{max}}+2)\mathrm{MAX}<2^{64},
```

```math
2n_{\mathrm{max}}+1\le\mathrm{room}\le 2^{d_I},\qquad \log_2 E\le d_H\le\min(62,\log_2 E+24).
```

Upgrades never change $E$ (a power of 2), the lag $L$, $\mathrm{MAX}$, $d_I$, $d_H$, the depth of the trees of keys, or the ledger identifier ($\mathrm{chainid}$ in §16).

In this section a chain is *witnessed* if:

- a validator accepted it block by block from the empty state;
- it meets P4;
- each item of each bundle has a witness, after lifts, under the row of its height.

Under recursive proofs, these witnesses come from Theorem 5(c) of the specification. It gives $S$ as a quorum of 16 signature checks, and absence by any number of reads. A *witnessed bundle* lies on a witnessed chain, or meets the conditions on $Y$ in T2(b).

T1, T2, T5 and T6 are for witnessed chains. The specification lets an upgrade change the signer, so C5's clause on signers applies only where we say so here. In T3(a), T5 and T6, every row uses the quorum or the spread of §15 on the signing keys, with fewer than $2^{32}$ signature checks, and all rows verify signatures alike. Rows with recursive proofs count as quorums, through Theorem 5(c).

All but T4 hold up to a break on two lists of calls, one for the tagged hash and one for the hash of the epoch trees. They assume the *split* of §13, by which the nullifier call can be computed in two steps.

### Value, authority and state

As in A2, every note that is spent was made, and none is made or spent twice.

**T1 (ledger).** On a witnessed chain:

- (a) Each bundle's spends equal, in the integers, the sum of its outputs, its change $w-\mathrm{fee}$, $\mathrm{vbal}$ and its fee.
- (b) Each spent $\mathrm{cm}$ was made with that value in an earlier block, by a bundle or a mint.
- (c) No $\mathrm{cm}$ or $\mathrm{mk}$ is spent twice.
- (d) No $\mathrm{cm}$ or $\psi$ is made twice.
- (e) No $\mathrm{txid}$ is mined twice.
- (f) $\sum(\mathrm{vbal}+\mathrm{fee})$, plus the value of the notes that are made and unspent, equals the minted value.

That mints and negative $\mathrm{vbal}$ are funded is not part of T1.

As in A3, nobody can burn another's note or preempt another's payment. The specification calls preemption a *roadblock*.

**T2 (no burning or preemption).**

- (a) Let a note be written out with keys that give its $\mathrm{pk}$: the account key $\mathrm{avk}$, a blind $\beta$ and the nullifier key $\mathrm{nk}$. If its $\mathrm{cm}$ is a leaf and the chain shows one of its nullifiers, then a bundle of the chain spends this note.
- (b) Let a bundle $Y$ have witnesses of $V$ and $S$ under the row of one height, at anchors of the chain not above that height, and let it pass the tests on counts, repeated words and $\mathrm{vbal}$. If the chain shows a word of $Y$'s pairs, and there is no virtual action, then a bundle of the chain spends an input of $Y$ or has $Y$'s nonzero $\mathrm{id}$.

As in A4 and A5, a spend takes a threshold of signatures, and a device that gave one was told the truth about its range. T3 speaks of the request that the device received, and T6 will speak of its screen.

**T3 (spend authority).**

- (a) Let a witnessed bundle spend a note whose $\mathrm{pk}$ comes from $\mathrm{avk}$, and let a policy that hashes to $\mathrm{avk}$ be written out. Then, for some range that holds the group of that spend, the witnesses of $S$ hold signatures of $\max(1,t)$ distinct seats that verify on the message of $\mathrm{txid}$ and that range. Every run that signs this message under its own key ran under $\mathrm{avk}$, on this bundle's signed data, and listed the note. Its request held the true inputs, outputs and last epochs of its range and, if that range holds the last group, the fee cap and the owner and value $w$ from which the change is computed.
- (b) Two witnessed bundles with one $\mathrm{txid}$, on any chains and rows, agree in signed data, inputs, outputs and $`(\kappa_{\mathrm{chg}},w,\mathrm{feemax})`$.

As in R1, a validator that forgets decides just as one that remembers everything.

**T4 (state).** For any hash, the shielded pool's pruned state is a function of the chain, and accepts exactly what the unpruned rule accepts. At $\nu$ actions per block it holds at most $(2E-1)\nu$ recorded words and $2E$ anchors, besides frontiers and the last of the hashes that chain the epoch trees. Applying and undoing blocks gives the same state as replaying the chain that remains, as far back as undo records are kept.

The rest of the specification's Theorem 4 says how a new validator joins the chain and, given P8, that payments can be proved, that, on a row that meets the conditions of its part (d), notes within the age cap that a scan finds and the wallet credits can be recovered from the seed (for a shared account, from its roster and the seeds of $t$ enrolled seats), and that a version with witnesses and no virtual action, whose inputs and $\mathrm{id}$ stay unused, keeps passing the shielded pool's checks outside the circuit for a while, within its expiry and branch and as long as its anchor stays on the chain. It leaves open whether caches work at any age, and whether liveness survives a change of signer or of proof system.

### What a user can rely on

T1 to T3 are about what witnesses spend and make, which nobody who watches the chain can see. The next statement starts from the chain's public words and from what honest parties hold: their notes, and a log of their devices' runs. A run *agrees* with a body if it has the same signed data, its outputs are among the body's pairs, and the body meets its change, its fee cap and its last epochs.

**T5 (safety on public words).** Name some notes as in T2(a), each with its policy, and log some runs.

1. Distinct named leaves, of which the chain shows no nullifier of any epoch, sum to at most the counter.
2. No $\mathrm{txid}$ repeats. A named $\mathrm{cm}$ is a leaf at most once, and at most one pair shows a nullifier of a named note. Two named leaves with one $\psi$ or one $\mathrm{mk}$ are one note.
3. If a body shows a nullifier of a named leaf, then the witnesses hold signatures of $\max(1,t)$ distinct seats on one message of its $\mathrm{txid}$. Every logged run that signed this message ran under the note's $\mathrm{avk}$, agrees with the body, and lists the note at its value. If one of those seats has no such run, then its key was lost, its signature was forged, or the log is incomplete.
4. A logged run on a mined $\mathrm{txid}$ agrees with the body, and its inputs are leaves.

To get T5 from the bytes of blocks takes P1 to P4, with the checks and limits of the specification's Theorem 5(c) and (d). Part (c), for one, takes the transparent pool of §15.1 at constant issuance.

For that transparent pool, P4 and the funding of deposits and mints need not be assumed. They are proved from the empty state, with the counter at 0, up to a break of the pool's hash. The proof takes the pool's own tests and the rules on issuance as hypotheses.

The last step is from the request to the user's intent. The *user's test* is the comparison that a careful user makes between the screen and what they *meant* to do. An *approval* is a request for a payment that the device answered. Its *card* is its enrolled fields, which the MAC covers. A note is *found* if the full trials of Scan, or of its counterpart *Sent* for payers, list it from the keys, the chain and the table. A wallet may still hide a note that they list.

**T6 (the device).** In the setting of T5, list some enrollments and approvals, all made by the one device function of §7, and let each approval pass the user's test. Let devices hold rows of the chain's table, and readers of memos all of it. Let the table pass the specification's test on tables, and let each memo version name one memo format and one KEM. If an approved $\mathrm{txid}$ is mined, then:

- (a) It is mined once, under the row of the request, by the expiry height that was meant or by the end of the epoch after the last one meant.
- (b) Its outputs are the payments meant, with one line each on the screen, together with notes that the account finds and void outputs. Each payment is found by the payer. Unless decapsulation fails, it is also found by each named account whose address, of a listed memo version, has that payment's fingerprint.
- (c) Its inputs equal the sum of these outputs, the change, the fee and $\mathrm{vbal}$. The fee is at most the cap that was meant, and the account finds the change.
- (d) The account and $\mathrm{vbal}$ are those meant, and the digest of the transparent part is the request's. (The user's test reads fields of that part, and not its digest.)

For all listed approvals:

- (e) The card is from a listed enrollment on that seed, or else no such enrollment gave its MAC. In that case the MAC was forged, the seed was lost, or the list is incomplete.
- (f) Two approvals that share a whole input name, of a note or of an $\mathrm{id}$, are mined as at most one body, provided that every note that both spend is among those named in T5.

The limits under the specification's Theorem 6 apply. T6 does not cover the *channel wallet*, the specification's stateful wallet, which has its own device and memo. Nor does it cover a request that the device reads from the host a second time.

T6 also leaves room to pay twice. It says nothing about the expiry of a transparent part that has no bundle, about how a user reads block heights, or about whether sweeping funds to oneself cancels an approval that the host has withheld.

## Appendix A. What Lean checks

The Lean is in the folders for [the base ledger](../../lean/systems/hash-signature-ledger/), [the recursive ledger](../../lean/systems/recursive-pruned-ledger/), [the end-to-end analysis](../../lean/systems/recursive-design-end-to-end/), [the signer](../../lean/signing/recursive-hash-signer/) and [the specification](../../lean/shared/recursive-ledger/). The tables name the main theorems, and say where they are narrower than our wording. Short chains inside the first epoch meet the hypotheses of T1 to T6 at the specified settings, with the real hashes, signatures taken as given, and stand-ins for the KEM and the transparent pool. The hypotheses of the base ledger's Theorems 1 to 5 hold together at its page's constants, on a short chain with a model hash (`design_sizes`) and, for an injective hash on the naturals, for a note spent at an age of 4,096 epochs (`old_note_design`). In the recursive ledger, those of `supply_chain`, `caches_sound`, `spend_sweep_sound` and `owners_derived_chain` hold together at its page's constants and at any height that the trees allow, for such a hash (`design_instance`). The other instances are toys, and there is none for Z3's `row_vf`.

### Sections 2 and 3

Lean has the base ledger's epoch trees here, and not the specification's. For A2, A3, A6, R2(c) and R3 it asks that the ids of mints be nonzero and unlike all ids of inputs. That P4 is enough is proved on paper (Part 2, step 3 of [the base ledger's supplement](hash-signature-ledger-games.md)).

| | Base ledger | Recursive ledger | Scope |
|-|-|-|-|
| A1 | | `supply_stamp_free`, `caches_sound`, `trapdoor_chain` | Whole. Digests hash all items, and the second theorem takes pairs that are computed from each version's witnesses (N1, V6). The last theorem removes copies and the trapdoor from the derivations of an accepted chain, unless a step names a preimage of the trapdoor's constant. |
| A2 | `supply_lift`, `events_notes_lift` | `supply_balance_rows`, `supply_covers_apart`; from accepted blocks, `supply_chain` | Parts (a) to (f). Cover under fewer rules needs a version's witnesses at its one anchor (`credited_covered_upto`), or absence as a hypothesis (`supply_cover_weak`). |
| A3 | `no_burn_pair_lift`, `no_burn_single_lift`, `no_preemption_lift`, `events_nullifier_lift` | `supply_nf_distinct`, `supply_nf_spend_only`, `supply_meet_shared_input`, `supply_tags_distinct` | Part (c) takes absence from A1. |
| A4 | `approval_run_weak`, `approval_two_runs_weak`, `approval_all_runs_weak`, `approval_two_forms_weak` | `authority_true_display`, `authority_one_tx`, `authority_view_root`, `authority_one_time_keys` | Whole. There are no shares, and the display is the request. |
| A5 | `approval_owner_weak` | `authority_seats` | Whole. There are no shares, and Cy is read as its signed slots. |
| A6 | `events_owner_lift`, `foreign_theft_lift` | `owners_safe_account`, `owners_derived_chain`, `owners_theft_bound_host`, `owners_one_name_host`, `owners_enrol_place` | Devices know all rows. Part (d) is joined with the MAC in `authority_game`. |
| A7 | `witness_forgery_chance` | `device_forgery_ledger`, `authority_game`, `theft_bound` | Reductions have no running time, signers are deterministic, and the attacker's randomness is fixed. Transparent keys, the randomness of tokens and the MAC's own key are not modeled. |
| R1 | `pruning_check`, `pruning_step`, `pruning_size` | `pruned_check_rows`, `pruned_step_rows`, `pruned_size_rows` | Whole. The rules on proofs, sizes, caps and mints are any test of block, anchors and counter. |
| R2 | `spendable_keys_upto` | `delivery_run_outputs`, `delivery_fingerprint`, `delivery_accept_scan`, `delivery_mint_listed`, `delivery_derived_chain` | Fields are single unbounded words, and all memo versions have one KEM. In (c), notes that runs hold are covered only in the base ledger. |
| R3(b) | | `spendable_window`, `spendability_lift_named` | Whole. |
| R3(a), (c) | `spendable_plan_upto`, `spendable_sweep_upto`, `spend_age` | `spend_order_sound`, `spend_host_accepts`, `spend_sweep_sound` | The randomness of plans is free and not hashed, and a named program builds the steps. Part (a) omits the MAC, and asks for D3 even where only the host signs. Part (c) omits sizes and caps, and its last clause is in Lean only for the base ledger (`spend_age`). |
| R4 | | `share_bound` | Whole. Spend authority with shares is not in Lean. |

### Section 4

For Z1 to Z5, Lean has related theorems and not the statements themselves. Those for Z1, Z2 and Z5 are matched to our text *by reading*, that is, clause by clause and without Lean. (E1) is a hypothesis (`Tree`, `Links`), and so is (E2), in the form of a log of hash calls (`AllK`, `AllSK`). P2 enters through Lean's definitions and a mechanical check of the circuits (`mixS`), which fixes a hash constant of a test network. The theorems assume its verdict, and a claim about given circuit files trusts a compiled run of it.

| | Lean | Scope |
|-|-|-|
| Z1 | `rec_all`, `descent_extract` | The first is for the specification's rules and needs (E2). The second is the descent through the tables, given that each table means what its circuit should, which is assumption (Rw) of the end-to-end analysis. |
| Z2 | `supply_cover_weak`, `supply_stamp_free`, `caches_sound`; `supply_covers_apart`, `supply_tags_distinct`, `supply_meet_shared_input` | The first three, for (a), are not composed. The others, for (b) to (d), take all ids distinct. |
| Z3 | `met_verify`, `verify_met`, `row_vf` for (a); `truth`, `g_ok`, `rl_ok`, `any_order` for (b) | Constraints are symbolic terms, tied to the circuits by a mechanical check. For (b), signatures are abstract, and the statements differ in form from ours. Part (c) is not in Lean. The theorems for A7 treat keys derived from seeds, but take the signer's unforgeability as a hypothesis. |
| Z4 | `authority_seats`, `authority_true_display`, `authority_game` | The signer is abstract, and the theorems start from derivations rather than from (E1). |
| Z5 | `owners_safe_account`, `owners_seen_tx`, `authority_one_time_keys`, `delivery_fingerprint` | None of these starts from (E1) alone. |
| Z6 | `stray_forms`, `star_bound`, `star_tables` | An account has one signer. Z1 is a hypothesis, or in the last follows from (Rw) for each table, with breaks among the listed calls. Quorums are treated only on paper. |
| Z7 | `privacy_joined_uniform` | A variant with a correct signer and its own counts (Section 9 of [the end-to-end analysis](recursive-design-end-to-end.md)). It has no running times, and so asks for (Z), (S) and (C) only at a planted $\tau$. "Uniform" refers to the reductions, which draw their own randomness. |

### Section 5

The bounds on parameters are `Par.Ok` and `DialOk`. Lean also assumes that words are totally ordered, and that distinct numbers below $2^{256}$ have distinct words. The verifier of signatures is arbitrary. The theorems for T1 to T3, T5 and T6 start from witnesses, so the step from bytes (Theorem 5(c) and (d) of the specification) is not part of them.

| | Lean | Scope |
|-|-|-|
| T1 | `Fam.Ok.ledger`, `Safe.bytesQuad` | Whole. The second fixes the hashes, the epoch trees and the lists of calls. `ledger_std` gives a chain with the witnesses and clean lists that `Fam.Ok.ledger` and T2 assume. |
| T2 | `Fam.Ok.noBurn`, `Fam.Ok.noRoadblock` | Whole. |
| T3 | `Fam.authority_seats` with `true_quorum`, and `Fam.authority_spread`, for (a); `Cx.same_id` and `nonmalQ` for (b) | Whole, for the quorum and for the spread. Rows with recursive proofs are not covered. |
| T4 | `ChainS.spec`, `quad_accepts`, `quad_state`, `chain_accepts`; `Nd.run` with `hQuad_law` | Whole, for any tagged hash that has the split of §13. `chain_accepts` joins the first three after any upgrades within the bounds, with BLAKE3 as the tagged hash and any hash for the epoch trees. |
| T5 | `Hon.words`, `Hon.safe`, `Hon.Safe.seats`, `Hon.safe_spread`, `endQuad`; `lane_break`, `whole_lane` | All four parts. On short chains at the standard settings, inside the first epoch, `endQuad_std` meets the hypotheses of `endQuad`, and `spread_std` those of `Hon.words` for a payment whose signatures are spread over two groups. The last two theorems give the claim on the transparent pool of §15.1. |
| T6 | `dev_words`, `dev_paid`, `dev_spent`, `again_once`; `DevicePress.rel_of`, `enr_of` | `dev_words` has all parts for listed approvals, and the next two write out (a), without its clause on the row, (b), (c) and (f). The last two show that the device of §7 gives such lists. Rows with recursive proofs get these parts from `rec_chainP`. |

[The short account of the design](recursive-design.md) gives a simpler form of the specification's rules, which is matched to Lean's definitions by reading. That the two forms are equivalent, within the cap on reads, is argued and tested in its Appendix B, but not proved.
