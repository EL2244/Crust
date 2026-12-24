# Index of notes

The technical notes hold the constructions and proofs behind the [chapters](../README.md#contents). They are listed by chapter, with the most important first. Attackers are classical unless an entry says otherwise, and each page gives its full hypotheses. A figure in [bits](../conventions.md#bits) is counted as on its page, to where the bound reaches 1/2 or to where it reaches 1.

A *design* is one of the note's twelve experimental ledgers. [One table](../conventions.md#the-designs) lists them, on a page that also defines the other shared terms.

- The *recursive* design merges hash-based proofs by verifying them; the *logged* design leaves each proof's digests on chain so that no circuit derives a challenge; the *lattice-node* design merges by lattice folding.
- Related to these are the *hash-node* design (the lattice-node design's tree of proofs, but hash-based), the *prime* design (recursive proofs in Tachyon's layout), the *tower* design (proofs in four fixed levels) and the *flat* design (without recursion).
- The *cell* design builds each transaction out of identical *cells*, each spending two notes and creating two. Four more make up one family with it: the *registry* design (a fixed table of circuits and wallets that keep state), the *sealed-cell* design (separate proofs for value and for spend authority), the *standard-parts* design (the same on ML-DSA-87 and ML-KEM-1024) and the *one-proof* design (one non-recursive proof per payment).

## [2. Commitments that add](../02-commitments.md)

### Two ways to balance

- [Checking balance with hashes and masked sums](commitments/masked-sum-balance.md). Separately proved parts publish challenge-scaled values under masks that cancel, hiding amounts and even asset types; for one asset, building the masks from hashed pairwise pads is simpler and rests on less.
- [A lattice value commitment that adds](commitments/lattice-value-commitment.md). A 594-byte Module-SIS commitment hides statistically and sums seven terms, yet for bundles of up to 256 commitments a scheme without addition, sized to the same BKZ block size, needs fewer witness bits.

### Limits

- [Three barriers for value commitments](commitments/value-commitment-barriers.md). In our models, strangers balancing hidden values need key agreement; coordinate-wise sums must grow with their terms; and closing late from hashes (showing afterward, without a further proof, that the committed values sum to the public balance) requires many bytes.
- [Zero-knowledge proofs from private spends, and what an audit of supply must ask](commitments/named-spends-nizk.md). Without random oracles, ledgers that name each spent note and stay private across forks give NIZKs for NP, given further conditions on nullifiers or values. If the hash that makes the challenges is used only as an oracle and the block prover has no key, a sound audit that accepts honest payments and holds no wallet's keys must on average query the oracle for nearly every hidden one-message payment whose only proof is simulated by programming.

### Strangers who prove before they meet

- [A lattice proof with field challenges lets stateless strangers prove balance](commitments/field-challenge-stateless-balance.md). Two to five parties balance hidden values in two flows, at 6.4 to 7.7 kB each, given ideal earlier proofs of their actions.
- [Stateless sums and balance among strangers](commitments/stateless-sums-balance.md). Given ideal early proofs, strangers who spend can balance hidden values without state, in one lattice message each or two flows with a KEM.

### A commitment from hash chains

- [A mercurial commitment from run-length hash chains](commitments/hash-chain-binder.md). With no trapdoor, a one-time key's maker can prove it signs only one message, while it looks ordinary; signatures take 3,520 bytes.

## [3. Keys that shift](../03-keys.md)

### Shifted lattice keys

- [List rejection and a 2.9 kB rerandomizable signature](keys/list-rejection-signature.md). One nonce meets thousands of challenges, making rejection sampling cheap; the resulting lattice keys stay unlinkable for up to two signatures each.
- [A lattice signature that the host shifts after signing](keys/shift-after-sign-signature.md). The device signs and an untrusted host shifts key and signature, giving 3.3 kB actions that stay unlinkable for two signatures per shifted key.
- [Unlinkable keys that the standard ML-DSA verifier accepts](keys/stock-verifier-key-shift.md). A wide shift hides an ML-DSA-87 key statistically for one signature, at 7.2 kB per action, with a modified signer and one shared matrix.
- [Lattice signatures with rerandomizable keys, unlinkable over many messages](keys/rerandomisable-lattice-signatures.md). A Gaussian sampler that answers each challenge bit with a small integer of the same parity hides a wide key shift, giving statistical unlinkability with true randomness in 8 kB.
- [A signature with shifted keys whose only lattice assumption is Module-LWE](keys/rerandomized-lattice-signature.md). Planting a Module-LWE instance in the shared matrix removes SelfTargetMSIS from our ML-DSA key shift, at 14.6–22.5 kB per spend against 7.2 kB.

### Keys from hashes, and their limits

- [Hash-based key blinding, linked to a hidden policy](keys/hash-key-blinding.md). A device signs by proving that it can open a rehashed key, so a wallet can sign and prove in either order with hashes alone.
- [A bound on how often a seed can sign unlinkably from ideal primitives](keys/unlinkable-signing-rates.md). With black-box hashing and no proof in or after the device's reply, Q earlier oracle queries by the device support only O(vQ) unlinkable payments between independent accounts under a public v-query verifier.
- [A hash-based ring signature and a one-message shielded transaction](keys/hash-ring-signature.md). Without hashing inside a proof, a linkable signature on $2^{26}$ keys takes 4.9 kB and a transaction 10.4 kB, with stateful keys of eight uses.
- [A binomial trade-off between state and seek time in forward-secure generators](keys/forward-secure-seeking.md). A hash tree serves binomially many epochs from a few seeds, and is optimal for very long seeds in the classical random-oracle model, if the first seek counts key generation.

### Signatures hidden inside the proof

- [Hidden authorization from a standard signer, before or after proving](keys/stock-signer-authorization.md). A stateless ML-DSA device authorizes shielded payments through three proof layouts, two of which let proving start before signing, with conditional theft and privacy bounds.
- [Approvals that expire without a clock or log](keys/expiring-approvals.md). A device signs a recent block's hash, so an ordinary approval lapses 72 blocks after that block, even if the host lies.

### Signing last in a whole ledger

- [Signing and proving in either order, with a device that shifts its key](keys/either-order-signing.md). Two lattice schemes with shifted keys let a wallet prove before its device signs; in prototypes, authorizing four actions uploads 51 to 53 kB.
- [Signing and proving in either order under recursion, with a key shifted twice](keys/either-order-under-recursion.md). A lattice key shifted twice lets a wallet prove before or after approval, for 14.5 kB per unmerged transaction and at most two signers.
- [Signing after proving, with recursive proofs that carry debts](keys/deferred-authorization-debts.md). A recursive proof can hold subject to a debt that a later public signature pays, letting one signer go last, at a cost to everyone.

## [4. Signing on small devices](../04-signing.md)

### Standard and other lattice signatures

- [A standard ML-DSA signature inside the recursive proof, for 24 bytes](signing/stock-mldsa-proof.md). Verifying ML-DSA-87 in a private inner proof cuts the signing device's reply from 29 kB to 7.3 kB, for more proving after approval and 24 more bytes in the released proof.
- [Hiding standard signatures inside a proof, and linking proof systems](signing/hidden-stock-signatures.md). A device signs with standard ML-DSA, and the host hides key and signature in an 88 kB proof; includes a theft bound and links between proofs over different fields.
- [The product lane: checking a hidden ML-DSA signature in a binary-field proof](signing/product-lane-signature-proof.md). Adding integers in the exponent shrinks ML-DSA's circuit about threefold, key hashing aside, and keeps the proof sound and hiding; the proof's size hardly moves.
- [Constraints that verify a standard ML-DSA-87 signature](signing/stock-signer-row-lemmas.md). The binary-field constraints behind hidden ML-DSA-87: why a witness gives a signature, how the recursion carries them, and why an unchecked matrix is safe.
- [One lattice answer for both spend authority and balance](signing/authority-balance-answer.md). Running the lattice balance proof under a shift of the owner's key makes it the spend signature too, at 7.2 to 8.5 kB per party.
- [A device that shifts its own lattice key](signing/device-shift-signer.md). Signing once per shifted key, and refusing rather than retrying, gives 7.2 kB on ML-DSA-87's lattice problems, with statistical unlinkability under true randomness.
- [Binding keys and a quantum search bound for the Module-LWE signature](signing/module-lwe-signature-lemmas.md). A volume argument shows that planting Module-LWE almost surely leaves each commitment at most one answerable challenge, so a quantum forger can only search.

### The AES proof signature

- [A stateless signature from AES-256 that verifies in about 200 hash calls](signing/aes-proof-signature.md). Proving knowledge of an AES key under a Reed–Solomon and Merkle commitment gives a 7.1 kB signature, strongly unforgeable in the random-oracle model if AES-256 is pseudorandom.
- [The AES proof signature: signing in either order, quorums and transparent spends](signing/aes-proof-signature-quorums.md). A blinded AES key lets one device sign last for 9–10 kB; in one class of protocols, stateless signers sharing a key need honest majorities.
- [The AES-256 proof signature: hidden keys, a byte format and quantum proofs](signing/aes-proof-signature-hiding.md). For 2 kB more the signature hides its key; with a shown key, classical signing requests and no stolen seeds, the quantum forgery bound's oracle terms come within a bit of Grover's.
- [The AES proof signature under faults and inside a recursive proof](signing/aes-proof-signature-faults.md). Silent reruns withstand one fault per run in a sketched model, and shared extra rounds let one recursive step check 17 signatures.
- [The AES-256 proof signature in a ledger, on a device and inside a circuit](signing/aes-proof-signature-flat-design.md). Tries three places to check the signature in a ledger without recursion, measures its firmware and fault attacks, and asks what survives a fixed hash.
- [The AES proof signature on plain BLAKE3, for a few more hash calls](signing/aes-proof-signature-blake3.md). Putting tree positions and nonces in BLAKE3's output offset removes keyed calls: verification with first blocks cached takes 201 hash calls against 197, with the same ideal-hash oracle terms.
- [Two variants of the AES-256 proof signature: a residue tail and a suite without nonces](signing/aes-signature-residue-tail.md). Storing secrets as residues removes a sumcheck and, with a cheaper degree test, gives 6.4–6.6 kB signatures with the same classical and quantum bounds; emulated faults still extract our firmware's key.

### Hash-based signers

- [A stateless hash-based signer built to be checked inside a proof](signing/stateless-hash-signer.md). Letting the prover route the verifier's chain steps into just as many hash calls lets a circuit verify a 17 kB SPHINCS+C variant in 1,348 hash calls; we bound forgery across many keys, with adaptive corruptions.
- [A wider hash-based signer, with quorums of up to sixteen](signing/recursive-hash-signer.md). Widening our SPHINCS+C variant to 192-bit values and 29 kB signatures raises its random-oracle forgery bound from about 127 to 152 classical bits.
- [Ladder hypertrees: a stateless signature verified in 640 hash calls](signing/ladder-hypertree-signatures.md). Coded one-time signatures replace hash chains in a SPHINCS-style scheme, cutting a circuit's work from about 1,040 calls for SPHINCS+C parts at equal signing and setup work; with security proofs and lower bounds.
- [Walk signatures: few-time signatures that are cheap to verify in a circuit](signing/walk-signatures.md). Letting the paths of a tree of secrets meet again, so that its layers stop growing, gives a hash-based signature that a circuit verifies in 97 BLAKE3 calls, for at most 4,096 signatures per key.
- [Sizing a hash-based signer for a billion keys](signing/hash-signer-many-keys.md). If second preimages cost no less under many public parameters, only a SPHINCS+ variant's inner values, few-time signature and PRF need grow with the key count.
- [Spend authority from a stateless hash-based signer, against quantum queries](signing/device-authority-quantum.md). Given witnesses, ideal hashes, no double spends and atomic, fault-free sessions, accounts lose only what their devices showed on screen; with 128-bit hash values in the key the bound reaches 1 near $2^{63}$ queries.

### Lower bounds

- [Lower bounds for stateless random-oracle signatures under ordinary unforgeability](signing/plain-signature-floors.md). Asymptotically, stateless hash-based schemes of polynomial cost that sign exponentially many messages need nearly quadratic verification, and nearly cubic signatures if verifier queries are fixed.
- [A lower bound on signature length for adaptive verifiers with few queries](signing/plain-signature-floors-adaptive.md). Counting unpredictable oracle inputs in the signer's order extends the asymptotic, nearly cubic bound for stateless random-oracle signatures, given deterministic verifiers and polynomially long answers.
- [Tight lower bounds for stateless random-oracle signatures, against forgers that redraw the oracle](signing/signature-redraw-floors.md). Against unbounded forgers that may redraw oracle answers after their last signature, hash trees are asymptotically optimal in queries, or in length, for exponentially many messages.
- [Lower bounds for stateless signatures under early redraws, and for few signatures](signing/signature-redraw-floors-anytime.md). Against unbounded forgers, redraws between signatures forge many deterministic signers with polynomially many queries, and late redraws make few-time keys cost almost linearly in signatures, a bound that two tree schemes nearly match.
- [A lower bound in bytes on the replies of one class of hash signers](signing/hash-signer-reply-floor.md). A stateless signer that reveals whole hash values, as SPHINCS+ does, needs replies of at least 1.3 to 5.7 kB, at the budgets we study.
- [Lower bounds for hash-based openings, one-time signatures and unions](signing/opening-signature-floors.md). With a random oracle alone, partly adaptive verifiers need nearly quadratic signatures asymptotically, and a stateless, deterministic check of a large union of canonical 32-byte digests needs over 50 calls of a hash on 768 bits for 128-bit security, if committing takes at most $2^{24}$ calls and proving $2^{25}$.
- [A lower bound for payment tokens made of one-use keys](signing/payment-token-floors.md). A device approves a payment by releasing committed one-use keys worth its amount. When the host chooses which keys are exposed, capping losses takes about 0.69 keys per payment per doubling of the amount range, a rate that ordinary coins nearly meet.

### Other devices that prove

- [Line signatures: an AES-based signature verified in 168 hash calls](signing/aes-line-signatures.md). A FAEST-like preimage proof committed in fifteen Merkle trees gives an 11 kB stateless signature, unforgeable against classical and quantum attackers in the random-oracle model if its function from AES-128 is one-way.
- [Signing under a hidden key, with one linear equation left for the host](signing/hidden-key-authorization.md). A stateless device proves knowledge of an AES key, and validators do the hashing outside any circuit without seeing the public key, for 12 kB.
- [Signing with a proof of one hash call](signing/one-call-device-signatures.md). A stateless device's signature that verifies in 258 hash calls, proved classically unforgeable with random oracles and a PRF, with Cortex-M4 firmware and fault attacks on it.
- [A quantum unforgeability bound for the preimage-proof signature](signing/preimage-proof-signature.md). This signature is a zero-knowledge proof that the signer knows the key behind a keyed BLAKE3 hash. With a random-oracle proof hash, generic one-wayness of keyed BLAKE3 and firmware that meets our rules, such as fresh masks for each proof, the bound gives about 64 quantum bits, even after $2^{94}$ honest signatures.
- [Spend authority from a small device proof and a one-byte tag](signing/seed-device-proofs.md). A stateless device proves four hash calls, verified in 474; a PRF tag of what was approved and a simulation trapdoor bound theft without programming the hash.
- [One signer's proof per payment, under recursive merging](signing/signer-proof-payments.md). What either order costs with hashes alone: once the transaction id is fixed, a single device can approve before or after its wallet proves, for 11.6 kB more in the mempool and more work for block provers.
- [Shortening a device's proof from 30 kB to 22 kB](signing/shorter-device-replies.md). Capping the Merkle paths and sharing one quotient polynomial shorten the logged design's approval proof, and its merge and block proofs can still check it.

### Quorums and aggregation

- [One hash-based signature from a quorum of devices](signing/threshold-walk-signatures.md). Any t of n devices make one ordinary walk signature without hashing under multiparty computation. It saves 53 hash calls at 2-of-3 and hides t, at the price of heavy setup and stateful signers.
- [Sixteen signature checks in one flat authority proof](signing/flat-authority-proof.md). Always checking sixteen signatures hides the quorum without recursion; under a one-layer block proof, spend authority relies on the random-oracle heuristic three times, compared with 41 times in the sealed-cell design that it modifies.
- [Additive multi-signatures that absorb overlaps can be split](signing/additive-multisig-split.md). If each summand gives its signer's signature, about log N well-chosen aggregates reveal all N signatures; conversely, a splittable Module-LWE sum gives bounded-use multi-signatures with short aggregates, huge keys and trusted parameters.
- [Canonical merges of short overlapping proofs give witness encryption](signing/additive-multisig-split-bounds.md). Short batch arguments that merge to one string despite overlaps imply witness encryption, given one-way functions; hiding additive weights costs nearly a bit per statement.
- [Masking Shamir shares without naming a quorum](signing/quorum-blind-masks.md). Seeded masks make Shamir shares combine only when released for the same payment, at a rate optimal for linear schemes that then reveal only the secret, or whose coefficients are the same for every payment.

### Excursions

- [Stateless and private directed transitive signatures from LWE](signing/directed-transitive-signatures.md). An asymptotic feasibility result: anyone can compose signed edges of any directed graph into a fixed-length signature that hides the path, without circular security.
- [A one-key prefix-constrained PRP from ideal symmetric primitives](signing/prefix-constrained-prp.md). Shuffling the owner's secrets with the holder's gives one exact key for an adaptively chosen prefix, secure against classical attackers, at 10 to 26 MB.

## [5. Forgetting old payments](../05-sets.md)

### Proving a note unspent

- [Proving non-spend over pruned epochs without a proving service](sets/pruned-epoch-nonspend.md). A stateless wallet privately fetches sorted-tree openings and proves four notes unspent for about ten years, in a child proof hidden inside a 73-kB proof.
- [Absence proofs that a keyless service can extend and merge](sets/absence-proof-merging.md). A forward hash chain and proofs of implications let a keyless service show old notes unspent, which mainly saves a wallet some download.
- [Flat evolving tags: pruning nullifiers without recursion](sets/flat-evolving-tags.md). Each note has a new tag, used as its nullifier, in every epoch (a fixed run of blocks), and a wallet proves its note unspent with one Merkle path per epoch. Nullifiers exposed by a dropped transaction heal quickly, as a retry shows tags that cannot be linked to them, but old notes cost more and reveal their age.
- [Hidden non-membership in one message, by trial decryption](sets/hidden-non-membership-lookup.md). A wallet sends one 32 to 58 kB Module-LWE ciphertext per digest; given two assumed and unpriced proof systems, a server proves its hidden value absent from a set.
- [Witnesses of absence that add across epochs, from SIS](sets/additive-exclusion-witnesses.md). Making the note's key the position in a lattice Merkle tree lets openings add into one polylogarithmic witness, at an impractical estimated 26 GB.

### Other ways to change nullifiers

- [Routed nullifiers: proving a note unspent in a few lookups](sets/routed-nullifiers.md). Spends publish labels for overlapping time intervals, so seven Merkle lookups can cover 2.45 years, but a dropped spend may stay linkable for 15 months.
- [Static nullifiers, with exclusion proved by anyone](sets/static-nullifier-exclusion.md). Untrusted helpers prove nullifiers absent after broadcast, so validators keep only a window; in return wallets scan everything and retries stay linkable.
- [Generational nullifiers: forgetting spends without a proving service](sets/generational-nullifiers.md). Filing spends in public age classes lets validators drop most nullifiers while wallets open logarithmically many Merkle trees, at the price of leaking some age.
- [Oblivious sync with logarithmic reads, in theory](sets/oblivious-sync-reads.md). From LWE and decomposed LWE, a ledger whose dropped spends heal in two epochs while wallets make logarithmically many lookups, if public tables are built on time, at astronomically large sizes.

### Digests of sets

- [Lattice set digests that strangers can merge by addition](sets/blind-set-digests.md). Two canonical Module-SIS digests, of 2.3 and 3.8 kB, open however the elements were chosen, given a recursive proof system; lower bounds limit natural reductions.
- [Row carry: set polynomials in the leaves of a hash-based accumulator](sets/row-carry-set-polynomials.md). Set polynomials ride in Merkle leaves that the next proof step opens anyway, which beats rehashing only for unions above 850 to 1,900 elements, with proofs handed on unfinished.
- [Naming multisets with lattice commitments: inheritance, seals and late fingerprints](sets/inherited-multiset-names.md). Lattice commitments give multisets unique names, check a recorded batch of set operations at one random point (a *seal*) without rewinding, and open many tree paths together; hash trees remain strong rivals.
- [Coupled short tags: an existence proof for a set digest that opens in 65 hash calls](sets/coupled-short-tags.md). Given a random table too large to store, checking one short tag per layer binds an 8,192-element set; such verifiers need at least 34 calls.
- [Batch arguments for sets that merge and shrink](sets/set-batch-arguments.md). Sketches of LWE proofs that anyone can merge or delete from, extracting a late-named witness at polynomial loss, with a nearly matching restricted lower bound.

### Refusing repeats with little memory

- [The pole check: refusing repeated values with a small secret sketch](sets/pole-check.md). With untrusted hints checked at a secret point, a non-mining validator replaces 18 GB of recent nullifiers and commitments by a 189 MB sketch.
- [Checking a sparse stream for repeats at nearly square-root cost](sets/sparse-annotated-streams.md). Bloom-filter cells in one table column give statistically sound proofs of distinctness for streams independent of a hash seed, with a nearly matching lower bound.

### Lower bounds

- [What it costs to heal an exposed nullifier](sets/healing-exposed-nullifiers.md). With PRF nullifiers and a public index, making retries of dropped spends unlinkable forces what the spend of a note checked alone sends to grow with its age over healing time, unless it downloads a bit for every spend.
- [Random-oracle lower bounds for openings and for absence over many epochs](sets/absence-oracle-floors.md). With only a random oracle on short inputs and short summaries between epochs, proving a nullifier absent asymptotically takes logarithmically many hash queries per epoch, whatever the witness.
- [Lower bounds for mergeable digests and addable commitments from a random oracle](sets/mergeable-digest-barriers.md). Against unlimited computation, hash-only digests of large sets and sums of many commitments must be long if they combine cheaply and without hints.
- [Lower bounds for merging canonical set digests](sets/canonical-set-digests.md). Against attackers with unlimited computation, merging a short canonical digest built from a random oracle costs hash calls (for stateless deterministic checkers) or advice (for a natural class of mergers); at large capacity, quantum-secure multiset digests that merge with no advice need lattice hardness.
- [What a stateless wallet must read and reveal to sync](sets/memoryless-sync-barriers.md). Looking up nullifiers in the clear can link a stateless wallet to its payments; we explore whole-list downloads and private retrieval on paper, with lower bounds.
- [Lower bounds on storage and reads in a pruned ledger](sets/pruned-one-time-notes.md). In idealized models, seed recovery costs storage for every output, and unlinkable retries cost hashing and reads that batching or extra messages cannot remove.

### Anchors, light wallets and Merkle paths

- [Hiding a payment's anchor without recursion](sets/anchor-lifting.md). One extra proof per block hides each payment's anchor up to a public window and the epochs' boundaries, for under 3 bytes per payment in full blocks, if lifters are honest. A lifter, who makes that proof, needs a secret from each wallet that reveals its anchor, so everyone who handles that secret, normally the relays and the block prover, must be honest.
- [What a light wallet reads and reveals in the cell design](sets/cell-light-clients.md). A detection server cuts a wallet's download eightfold, and two more, one of them honest, let it fetch cells privately; we prove what servers learn from the reads.
- [Shorter Merkle paths by tolerating collisions and sorting](sets/short-digest-merkle-trees.md). A tree that binds the prover only to a set, with slow upper nodes, cuts a final proof's average sibling from 256 bits to 192–213, which is 1 to 2% of a proof that wraps another.

## [6. Short proofs](../06-short-proofs.md)

### Shortening the final proof

- [Short hash-based proofs, and what they cost](short-proofs/short-hash-proofs.md). Fewer queries, and proving the openings instead of sending them, shrink a 60 kB block proof to 15–31 kB, for more time and assumptions.
- [A block proof of 28–31 kB that commits to every carry first](short-proofs/commit-first-block-proof.md), the carries being those of BLAKE3's additions. Long Reed–Solomon codewords and one quadratic layer halve the recursive design's 60 kB block proof, still on BLAKE3, in exchange for slower proving.
- [A self-verifying proof from correlated agreement, at three decoding radii](short-proofs/self-verifying-proof-coding.md). When the mergeable proof of the recursive design's 81 kB variant relies on standard Reed–Solomon facts rather than on our polynomial-multiplier test, which checks codewords by combining them with random polynomials, its size grows to 104, 128 or 270 kB.
- [A short hash-based block proof that proves its openings](short-proofs/recursive-backend-block-proof.md). Proving the Merkle openings instead of sending them shrinks the tower design's block proof from 95 to 17.7 kB, costing time and another random-oracle heuristic.
- [What shorter proofs save in the flat and recursive designs](short-proofs/shorter-proofs-priced.md). Our Reed–Solomon tests beyond the first take 12 to 38% off the proofs, but a payment with its memo in a full flat-design block shrinks only 5%.
- [Shorter recursive proofs, by committing one word per symbol](short-proofs/folded-row-per-level.md). Random polynomial multipliers replace three words per folded symbol by about one; with a shorter last test, the 81 kB variant's upload, compactly encoded, falls from 79.5 to 70 kB.
- [Shorter recursive proofs by tighter encodings and a split merge](short-proofs/proof-codecs-split-merge.md). At about the same wallet proving time, the mergeable proof of the recursive design's 128 kB variant shrinks to 123 kB, or to 114 kB with slower merges.
- [Trimming the terminal while keeping its analysis](short-proofs/terminal-proof-dials.md). The terminal is [our short hash-based block proof](short-proofs/recursive-backend-block-proof.md). Its classical analysis stays valid under sorted trees, ground digests (whose prover picks a nonce that zeroes some bits, which then need not be sent) and other savings; its heuristic part, under seeds. Decoding with errors raises its rewinding bound by a few bits.
- [The 60 kB block proof is complete on every satisfying table](short-proofs/seal-completeness.md). Barring unlucky challenges, the prover succeeds even on an attacker's witness, so under further heuristics a reduction can carry the extraction assumption to a shorter block proof.

### Getting more from each spot check

- [Testing Reed–Solomon rows with polynomial multipliers](short-proofs/reed-solomon-polynomial-multipliers.md). Combining Reed–Solomon rows with random polynomials shows them to be fractions, enough for linear claims, and can nearly double a query's worth at low rates over large fields.
- [Testing Reed–Solomon rows with projected quotients](short-proofs/projected-quotient-testing.md). One long out-of-domain answer, checked through a small-field projection, makes a low-rate Reed–Solomon query worth nearly twice the Johnson figure, if fractions are extracted.
- [A short proof of mutual correlated agreement up to the Johnson bound](short-proofs/johnson-correlated-agreement.md). [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056)'s bound on bad folding challenges, slightly loosened and proved by elementary algebra, in Lean too for folds of two words, with certificates of three integers.
- [Ligero with polynomial challenges and rational openings](short-proofs/ligero-polynomial-challenges.md). Combining Ligero's rows with random polynomials gives a hard-working prover 12.6 kB proofs for a million witness bits, against an estimated 20.5 kB by folding.
- [One small-field row per level in multi-level Reed–Solomon proofs](short-proofs/multilevel-reed-solomon-rows.md). Polynomial multipliers let each level hand down one small-field row instead of a large-field fold, shrinking our modeled opening proofs by up to 19%.
- [Beyond the Johnson radius by naming the response](short-proofs/multilevel-reed-solomon-johnson.md). A linear hash of each level's long response, its name, leaves a list of one. Modeled opening proofs are 1 to 11% smaller than our best without names, though the verifier is no longer succinct.
- [Folded Reed–Solomon proofs are sound when close tables lie on few lines](short-proofs/folded-tower-openings.md). Carrying a few random evaluations through every fold gives 132 bits per round near the Johnson bound, over a 128-bit field, with grinding counted.
- [The deep pin: shorter proofs from one long out-of-domain value](short-proofs/deep-pin.md). One out-of-domain value, checked in a small field, singles out a codeword among exponentially many, so a hard-working prover proves million-bit R1CS in 11.3 kB.
- [The seeded pin: a single-use commitment with more bits per query](short-proofs/seeded-polynomial-pin.md). Random polynomial multipliers, drawn from a 1.7 kB seed, make a query worth 8.31 bits against 4.56 at the Johnson radius; recursion is only sketched.
- [Naming Reed–Solomon rows by a random modulus](short-proofs/random-modulus-rows.md). A fingerprint modulo a random polynomial singles out one candidate below the Johnson bound, cutting a flat-ledger wallet proof with 256 epochs of history from 366 to a computed 314 kB.
- [The staggered test: an early projection shortens the answer](short-proofs/projected-quotient-staggered.md). Sending one of two projections before the inner protocol shortens the projected-quotient test's answer by 33 to 41%, or 2 to 4% of our short block proofs.
- [Decoding short agreement sets in a small-field polynomial test](short-proofs/small-field-agreement-sets.md). Counting error patterns sharpens our polynomial-multiplier test over cubic extensions: two proofs' spot checks gain nearly 4 bits, protocol unchanged, by spending other rounds' slack.

### Wallet proofs

- [A standalone zero-knowledge proof of a payment in 15 kB](short-proofs/standalone-leaf-proof.md). For 55 Keccak calls, without signatures, exclusion proofs or merging, we prove knowledge soundness and zero knowledge against quantum attackers in the random-oracle model.
- [A proof of a lean payment in 11 kB](short-proofs/lean-payment-proof.md). With static nullifiers, a public table for the tree's top and the signature checked separately, a hash-based payment proof takes 10.6 kB on SHAKE128 and 9.6 kB on AES and Grøstl.
- [A wallet proof from BLAKE3 that is cheap to verify in a circuit](short-proofs/blake3-leaf-proof.md). A hiding 89 kB proof of 1,983 BLAKE3 compressions takes 1,466 to verify, few enough for repeated merging, where extraction is assumed.
- [Halving a hash-based wallet proof without recursion](short-proofs/flat-wallet-proof.md). Low-rate codes tested past the Johnson bound shrink a payment's two zero-knowledge proofs from 145 kB to 60–74 kB, for more proving and batching time.
- [A fast zero-knowledge proof for hundreds of hidden hash calls](short-proofs/hidden-hash-call-proof.md). Commits to two Keccak states per call and proves 324 TurboSHAKE128 calls in 47.1 kB; a prototype with simplified hashing takes 1.1 ms once warm.
- [A Keccak payment proof with sixteen challenges](short-proofs/keccak-payment-proof.md). Two hint bits per row make two Keccak rounds quadratic, so a prototype proves a payment, without authorization, in 50 kB and 0.34 ms warm.
- [A zero-knowledge proof for bit circuits with three challenges](short-proofs/three-coin-bit-iop.md). Two folds give cube-root proof size, and polynomial division in place of sumcheck leaves only 96 bytes of digests on chain, at the price of costlier aggregation.
- [Three proofs with one challenge and an oracle-free check](short-proofs/single-challenge-proofs.md). Two lattice schemes and one from codes keep a single digest on chain, for uploads of 0.4 to 3 MB; one has a quantum soundness bound with a 29-byte digest, for failures that can be recognized efficiently, given Module-LWE, LWE, an ideal hash, cheap quantum RAM and a non-recursive block proof that extracts without rewinding.
- [Fast provers from inversion gates and local challenges](short-proofs/inversion-gates.md). Trading bytes and verifier time for speed, one proof covers 18,848 S-boxes in 0.24 ms warm; another proves two AES blocks in 8 kB RAM.
- [Skew rounds: from bits to packed words in six field elements](short-proofs/packed-bit-rounds.md). Halving over a word's conjugates cuts the step from bits to committed words from 92 field elements to six, saving 40% of a verifier circuit's arithmetic gates but only 2% of its hashing.

### Block proofs without recursion

- [A 38% shorter block proof, from one small-field row per level](short-proofs/flat-block-proof.md). Passing traces between levels and ending with projected quotients cuts the flat design's block proof from 173 to 108 kB, at equal modeled prover time.
- [A shorter block proof with hidden openings](short-proofs/hidden-opening-block-proofs.md). Proving the openings inside further layers cuts the flat design's block proof from 108 kB to a computed 36 kB, with no oracle in circuits and a classical extraction theorem. If a later proof vouches for each block's proof, a block leaves 11–15 kB in the archive and relays about 140 kB, under a consensus rule that is still open.
- [A short block proof whose data can be read without rewinding](short-proofs/short-block-proof.md). Oracle tags and random fingerprints let a classical reduction read 1,024 cells' proofs from a 98–118 kB block proof, from which anyone can cut transactions.
- [Shrinking a batch proof to 62 kB with no random oracle in a circuit](short-proofs/short-batch-proof.md). A second proof replaces a batch proof's openings and long messages, cutting 609 kB to 62 for 1,024 wallets, at the price of nested rewinding.

### Towers and batch provers

- [The short tower: a hash-based block proof in four fixed levels](short-proofs/short-tower-block.md). Proves up to 512 payments in 95 kB, giving up open merging for an ideal-model extraction theorem at each level, joined by a heuristic.
- [The graded tower and the seal: block proofs of fixed depth for the recursive design](short-proofs/graded-tower-seal.md). A seal is a block proof that checks the wallets' proofs in one step, so it stacks three levels of proof where the tower stacks four. Giving lower proof levels smaller soundness errors costs 9% more upload and, under a heuristic, yields weak quantum bounds near 60 bits on supply integrity.
- [A batch prover for Keccak that commits only to the inputs](short-proofs/batch-keccak-prover.md). Sumchecks that bind 512 calls with one challenge walk back through 12-round Keccak in about 1.0 µs per call, or 1.5 µs with the commitment and its opening, leaving out the steps that link the calls.
- [A wide prover that merges hash-based proofs in about 10 ms each](short-proofs/wide-aggregation-level.md). Checking each gate in 1,024 hash calls at once speeds merging about sixfold; merge proofs grow, while the final proof stays 67 kB.
- [Deal and leave: several servers prove a batch from shared witnesses](short-proofs/deal-leave-batching.md). Wallets share witnesses among servers in one message, and the servers make one hash-based proof, sound if all cheat and private if one is honest and never cloned or rolled back.

### Arguments from lattices

- [Arguments from weak linear PCPs, with no linearity test](short-proofs/weak-linear-pcps.md). A Fourier argument shows that the usual consistency check suffices under IND-CPA, in an interactive argument, to rule out a false statement fixed in advance; an LWE instance at ML-DSA-65's block size sends 1.4 kB to a verifier with one-use secrets.
- [A designated-verifier argument of knowledge from one ciphertext](short-proofs/designated-verifier-argument.md). One homomorphic ciphertext commits a server to a block's wallet proofs, with extraction from IND-CPA; the validator downloads 6.1 kB, interactively.
- [Batch arguments from LWE, with one matrix product as the hash](short-proofs/coinless-lwe-batching.md). Linear algebra alone batches proofs, or merges them to a preset depth, with no random oracle or PCP, though at sizes far beyond practice.

### Proving soundness

- [Soundness of Kilian's protocol and interactive BCS from one rerun](short-proofs/kilian-bcs-soundness.md). Against classical provers, position binding alone limits the added soundness error to the square root of rounds times proof length times binding error.
- [Round-by-round knowledge soundness of three oracle proofs](short-proofs/round-knowledge-soundness.md). Given a bound on mutual correlated agreement, list decoding extracts witnesses from our FRI, WHIR and binary-field interactive proofs, with an explicit error per round.
- [Hash-based proofs on plain hash calls](short-proofs/plain-hash-calls.md). A constant prefix naming each call's role replaces keyed BLAKE3 at unchanged proof sizes; a shorter ring switch and cubic constraints then save a few kB.
- [Six moves prove the inner protocols of a proof tower sound](short-proofs/tower-inner-protocols.md). Tracking one surviving error bounds every round of the tower design's four proofs, and gives classical extraction, level by level, with each level's hash ideal.
- [Soundness of the recursive design's four inner proofs](short-proofs/recursive-inner-proofs.md). Besides two wallet proofs, the page specifies the history proof, which shows that the nullifiers under a key (the values that mark its notes as spent) are absent from past epochs, and the service proof, which shows the same for a list of values, so that a sync service can do that work for a wallet without holding its key. It proves extraction for all four up to roughly 2^128 classical queries, outside circuits and with ideal hashes.
- [Release, then absorb: further tools for merging proofs](short-proofs/release-absorb-proofs.md). On [the page on the three costs of merging](recursion/release-then-absorb.md), the holder of a secret releases a claim with a public witness, which strangers absorb without the secret, by merging it, cutting it out of a merge or closing it in a final proof. These are the constructions, proofs and sketches behind that page's side results. They include a few-challenge hash-based proof, two lattice tests, and hidden queries through digests.

### Binding and opening data with few hashes

- [Pages: carrying a polynomial between hash-based proofs without rehashing it](short-proofs/stored-polynomial-oracle.md). Random evaluations and spot checks of an unchecked Merkle tree store 8,192 coefficients for 27 hash calls and load them for 465, against 4,096 each.
- [Binding a long public string with short digests and multiplicity codes](short-proofs/multiplicity-code-binding.md). Spot checks and chained evaluations bind 72 kB with 191 proved hash calls, against 1,120 for hashing it whole; over a prime field, where a call costs more, 161.
- [A short opening key from list recovery of random linear codes](short-proofs/linear-code-list-recovery.md). Linearly related seeds let a one-time key of 27 seeds open 1,024 of 32,768 padded positions, catching a cheater who can pass at 55%.
- [Opening a committed line with hash chains](short-proofs/deferred-line-opening.md). When an earlier proof vouches for a committed line, hash chains open one point in 1,148 bytes, binding and hiding in the classical random-oracle model.

### What a random oracle allows

- [Small-space provers from a random oracle alone, and their limits](short-proofs/small-space-provers.md). Rerunning a computation instead of storing it gives a zkSNARK that nearly preserves time and space, succinct for short witnesses; the gains are only asymptotic.
- [An asymptotic lower bound on the bits that an aggregate keeps per proof](short-proofs/aggregation-proof-bits.md). Under a circuit assumption, cheaply aggregating short random-oracle proofs of hard time-W statements keeps Ω(log W) bits per proof, against provers with unlimited computation.
- [How many hash calls must be checked to bind a long string](short-proofs/spot-check-binding-calls.md). With impractically large random maps, 65 checked calls bind 262 kB to a list of strings; in our model, independent checks need at least 39.
- [A lower bound on the length of timed hash-based openings with slow verifiers](short-proofs/slow-verifier-opening-floors.md). When hash inputs show their step, openings grow nearly logarithmically, up to a cap, however many queries a deterministic verifier makes; the constants are too large for real sizes.

## [7. Merging proofs](../07-recursion.md)

### Recursion with hashes

- [A self-verifying proof from hashes: oracle proof, fold and hash format](recursion/self-verifying-proof-format.md). An 81 kB BLAKE3 proof verifies two like itself by postponing claims about circuits; its parts are proved sound separately, and recursive extraction is assumed.
- [What a merged proof proves: sixteen relations and one invariant](recursion/self-verifying-proof-relations.md). Given the witnesses, and barring hash collisions and preimages, any sequence of merges and cuts leaves only spends and approvals that some step checked.
- [Release, then absorb: the three costs of merging other people's proofs](recursion/release-then-absorb.md). Hashes and lattices can link released values to commitments and rebuild a check's weights; showing where each challenge came from is the hard part.
- [Subset-closed stamps and a fee ladder: unmerging and raising fees without a new proof](recursion/subset-closed-stamps.md). A stamp is a proof with the values that it covers. Proving only a digest lets anyone drop transactions from a merged proof, and lets a wallet raise its fee, within a cap, in 33 bytes.
- [Proving hash calls 1,024 at a time, for cheaper merging](recursion/verifier-trace-batch-prover.md). Treating one gate in 1,024 BLAKE3 calls as one polynomial makes a large tree of merges an estimated 4.6–5.0 times faster at a round error of $2^{-128}$, with a 2 MB proof.
- [Merging hash-based proofs by pinning long lists](recursion/pinned-accumulation.md). Random evaluations make huge candidate lists usable, so an accumulation step opens fewer Merkle paths, though it takes far more time and bytes than plain recursion.
- [Shortening a hash-based proof by pinning its last level](recursion/pinned-folding-level.md). Random polynomial multipliers nearly halve the last level's queries; with smaller changes, proofs shrink 15–20%, and wallet proofs 28–32% if most carries go uncommitted.
- [A recursive module lets the tower design merge at any depth](recursion/tower-recursive-module.md). Two circuits that rearrange hash trees of proved statements do all merging, unmerging and lifting, with 81 kB proofs (60 kB in blocks), assuming extraction.

### What can be proved about recursion

- [Extracting through recursive hash-based proofs: two models and a barrier](recursion/soundness-through-recursion.md). Against quantum attackers, extraction reaches any depth if the oracle signs its answers, and bounded depth, heuristically, if each level has its own hash.
- [Non-succinct twins of a hash-based proof cycle extract at any depth](recursion/proof-cycle-twins.md). The cycle is the set of circuits in the recursive design that check each other's hash-based proofs. In a twin, hashes are cut out of the circuits and sent beside the proof, and correct circuits give straight-line extraction against classical attackers, with error depending only on random-oracle queries.
- [Committing to every BLAKE3 wire before the first challenge](recursion/recursive-build-census.md). What the recursive design's 81 kB variant hashes before each challenge, and how this bears on the Fiat–Shamir attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118).
- [Bounding the depth of recursion limits what strangers can merge](recursion/bounded-depth-merging.md). If proofs must look alike, bounded recursion rules out rerandomizing by proving again. A hash-based scheme with ranks still merges lists of suitable lengths; a rank is a level, read from a list's length, that every merge must raise.
- [The tower theorem: peeling a recursive proof one level at a time](recursion/tower-theorem.md). Assuming the random-oracle heuristic once per level, an attack on a fixed tower of proofs yields one that supplies witnesses or breaks the hash or the fold, and the errors only add.
- [The stamp rule: bounding recursion depth without showing it](recursion/lattice-node-stamp-rule.md). A proof's *rank*, a public counter, must exceed those of its inputs wherever they are compared. Comparing ranks only in steps where neither the type of proof nor the range of epochs shrinks keeps extraction paths from a block's proof through the lattice-node design's main steps under $2^{25}$ nodes at its specified parameters; public data fix every released rank.
- [Measuring, testing and extending the twins of a hash-based proof cycle](recursion/proof-cycle-twins-census.md). Checks that the real circuits have room for twins, explains every failure in toy models, and gives deferred proofs and sketched extensions.
- [A theft bound for twins whose signers answer with proofs](recursion/proof-cycle-twins-signers.md). Listing every hash reveals the signer's key; leaving that key's hash unlisted bounds classical theft at any depth, assuming correct circuits and a sound, simulatable key proof.

### Folding with lattices

- [A lattice merge that verifies its own proofs](recursion/module-sis-closed-merge.md). One interactive Module-SIS merge is sound provided the circuit is correct. A proof is around half a megabyte and does not hide its witness.
- [Folding polynomial oracles with Module-SIS at the circuit's own prime](recursion/polynomial-oracle-folding.md). Compiles one interactive step with linear claims on ideal oracles to 8.2 kB lattice commitments, classically knowledge-sound without norm growth, and sketches the recursion.
- [A lattice merge proof that verifies its own kind and can forget its inputs](recursion/lattice-proof-node.md). Module-SIS folding with one interactive step proved sound given correct circuits, also with masks and up to 40 steps in one circuit; conditions for statistical hiding under any hash, and what makes extraction end.
- [Lattice commitments to sets, with range checks only on the accumulator](recursion/accumulator-only-ranging.md). Two constructions check set operations without range-checking the sets, for an estimated few milliseconds each, and forgeries defeat two attempts to drop the remaining checks.
- [Extracting from lattice folds by height](recursion/lattice-fold-height-extraction.md). With wide challenges, extraction losses add rather than double, yielding fractional witnesses for single-repetition lattice Bulletproofs and, with a round-by-round sound reduction of claims such as a batched sumcheck, for bounded-depth trees of merges that check a norm only at the root.
- [Exact witnesses from unreduced lattice folds, and two reductions against quantum attackers](recursion/unreduced-lattice-folds.md). Leaving a lattice fold's response unreduced yields exact integer witnesses; separately, a syndrome hash is collapsing under LPN, and quantum extraction gets shorter digests.

### Merging with a public log

- [Merging and cutting proofs at any depth with no random oracle in any circuit](recursion/merging-cutting-proofs.md). Each merge logs six digests from which the verifier derives all challenges; against classical attackers, rewinding only two deep extracts every uncut witness.
- [A complete Keccak instance for merging and cutting proofs](recursion/merging-cutting-proofs-instance.md). Writes out a merge proof that checks its own kind in 1,509 Keccak calls, a slot for payments and a 28 kB final proof.
- [Extracting from deep merges with one kept symbol per node](recursion/kept-symbol-merge-node.md). One Reed–Solomon symbol kept on chain per merge lets a classical extractor list-decode discarded proofs at any depth, given a limit on the number of merges and hypotheses on a single merge that a six-round Keccak proof meets.
- [Merging with no declared size or depth](recursion/uncapped-merge-ladder.md). An extractor that repairs failed steps from above lets logged merge proofs drop declared sizes, losing about two bits of our classical bound for merges of two proofs.
- [Sharing Fiat–Shamir digests under one Merkle root](recursion/shared-challenge-digests.md). Provers share one Merkle root per round, cutting a merge from 421 on-chain bytes to an estimated 57–70 at 910 payments per block, but cloned wallets can leak their witnesses.
- [Merging at any depth with encrypted witnesses and keels](recursion/keeled-escrow-nodes.md). A merge proof's keel is a set of 87 openings of an encoding of its data, which stays on chain with its digests and is checked by validators. Keeping the oracle outside circuits gives, for correct circuits, about 100 classical bits for the proofs, at 181–183 on-chain bytes per transaction under heavy load.
- [Ledger-registered claims: using someone else's proof without recursion](recursion/ledger-registered-claims.md). Validators check a service's batched proof, and wallets cite it by a hidden Merkle path: extraction at any depth, but every proof stays on chain.
- [Blind logs: extraction at any depth without seeing the tree](recursion/blind-log-rewinding.md). Provers share challenges from a public log and each adds one 32-byte evaluation of its witness, which a classical extractor reads by rewinding.
- [Refinements of blind-log extraction: better reads, pointers first and hiding](recursion/blind-log-rewinding-pointers.md). Better reads help at small errors, reading pointers first lifts the classical extraction bound from 114.8 to 118.7 bits, and assumed zero knowledge hides the witnesses of a prover that is never cloned.

### Lattice merges with no oracle in any circuit

- [A depth-tolerant lattice merge of wallet proofs](recursion/depth-tolerant-merge.md). With no oracle in any circuit, classical extraction from one graph of 1,024 merges is proved to 48 bits, at an assumed hardness and decoding time and given properties of the circuits; each toy wallet proof leaves 63 bytes on chain besides its statement when merges are disjoint and uncut.
- [A lattice merge that forgets its inputs](recursion/module-sis-forgetting-merge.md). Module-SIS proofs merge with no oracle in any circuit, leaving 113 bytes per node; classical extraction loses polynomially, giving about 50 bits at depth 20, or 43 with the extractor's time counted.
- [Extracting every leaf from a tree of lattice folds](recursion/release-then-fold-extraction.md). If validators derive challenges from on-chain digests, classical rewinding extracts every witness at bounded depth; finding an efficient, hiding fold that fits is open.
- [Exact extraction over Module-SIS, and a merge proof with four challenges](recursion/four-coin-merge-node.md). Four tools for extracting from lattice folds, and a 115 kB merge proof that hides nothing and leaves 1.44 kB on chain per merge.
- [Merging lattice commitments with two challenges and a height test](recursion/two-call-lattice-merge.md). A Gaussian test replaces range proofs, bounding openings as fractions of small height that bind under one Module-SIS norm at every depth, though the classical reduction weakens.
- [Hidden queries: extracting from lattice folds without rewinding](recursion/hidden-queries-lattice-folds.md). A lattice merge whose security proof hides LWE questions in the oracle, extracting every leaf from one quantum run, at tens of megabytes per merge.
- [Merging lattice proofs without a message](recursion/message-free-merges.md). A one-line lattice merge, extractable under Module-LWE for any tree shape within fixed caps; its modulus must grow with depth, and large merges take gigabytes.

### Merging just once

- [Aggregating hash-based proofs with challenges computed outside the circuit](recursion/native-challenge-aggregation.md). With a few hundred bytes per transaction on chain, rewinding extracts every witness from classical attackers, though the bound loses about half the hashes' bits.
- [One masked proof over many wallet proofs](recursion/masked-wallet-aggregation.md). A 152 kB hash-based block proof replaces 910 payments' wallet proofs and, with BLAKE2b ideal, is knowledge sound and hides them if honestly made.
- [The masked seal in detail: byte layouts, a fast decoder and rare stops](recursion/masked-wallet-aggregation-layouts.md). Fixes the masked block proof's bytes and parameters, and proves that extraction decodes quickly, checked programs yield wallet-proof bytes, and the specified prover rarely restarts.
- [One proof for many blocks, without recursion](recursion/flat-block-seal.md). A hash-based seal over 7 to 20 blocks keeps a random-oracle extractor for wallet proofs, classical and quantum, at an estimated 8 kB per block.
- [Batching hash-based proofs from many wallets in about a millisecond each](recursion/cross-prover-batching.md). Validators derive each proof's challenges from 128 on-chain bytes, so no circuit evaluates the random oracle and one level of aggregation has provable knowledge soundness.
- [Batching fast wallet proofs with no random oracle in the circuit](recursion/light-wallet-batch-absorber.md). Leaving 1.5 kB per payment on chain allows one level of batching, at 1.7 ms per benchmark proof, with classical extraction by rewinding.
- [Many wallets, one proof: batching with shared challenges](recursion/shared-challenge-batch-proofs.md). Ten round trips with an untrusted aggregator cut the verifier's hash calls per wallet from 1,263 to under 400, in a batch of 128 with no drop-outs.
- [Aggregating wallet proofs that encrypt their own witnesses](recursion/registered-escrow-leaves.md). Each wallet encrypts its witness under a registered key that the reduction reads from oracle queries, giving one provable aggregation level for 2.5 MB uploads, at 100–120 classical bits for the proof layer. In a mode that gives each wallet its own challenge in a round trip, with the bounds of an ideal hash, quantum memory at unit cost and $2^{35}$ wallet proofs, the quantum bound is just below 1/2 at $2^{60}$ queries.

### Towers: fixed stacks of proofs

- [A short tower of hash-based proofs, one ideal hash at a time](recursion/short-proof-tower.md). Given round-by-round knowledge soundness, idealizing one level's hash turns a classical or quantum attack into one a level down; a heuristic joins the levels.
- [Graded towers of hash-based proofs: the lower levels, and tickets](recursion/graded-proof-towers.md). Tickets are proofs of work that a node asks for before it checks one of the tower's upper proofs arriving outside a block. With ideal hashes, a tower's lower levels, whose hash inputs are tagged more loosely, lose about what its top does against quantum attackers; heuristic whole-tower quantum bounds remain weak.
- [Shrinking a hash-based proof with a tower of hidden Keccak layers](recursion/keccak-layer-tower.md). Layers that send mostly digests, with their openings proved by the layer above, give a 15 kB final proof against 52 kB, verified more slowly.
- [The sieve cascade: straight-line extraction from a tower of proofs](recursion/sieve-cascade-extraction.md). A proof of work makes a classical prover show its witness to a random oracle, allowing straight-line extraction from hidden layers whose trees need only a collision-resistant hash, if their early messages narrow the witness to a short list, as we prove for modified forms of two protocols.
- [Composing a short block proof with three back ends](recursion/terminal-proof-joins.md). Carries the tower design's classical security argument over to a 14 to 24 kB block proof; two of the three back ends need further assumptions.
- [What it costs to record quantum queries in a short tower of proofs](recursion/short-proof-tower-recording.md). With a vast quantum RAM, recording one query costs roughly one to seven hash circuits, and classical calls cannot bypass quantum memory.
- [Graded towers of hash-based proofs: what the reductions cost, and how often honest provers abort](recursion/graded-proof-towers-proofs.md). Counts gates for recording quantum queries and for making, testing and decoding proofs, and shows that, for almost every oracle, fresh randomness keeps honest aborts rare on every input.

### Deep merging in theory

- [Proof-carrying data from lattices, by extracting a single fault](recursion/fault-extracting-pcd.md). Under circular LWE and a trusted setup, proofs merge at any depth without growing, provided a bounded circuit decides truth; a feasibility result, without zero knowledge.
- [Proof-carrying data of any depth from LWE, without circular security](recursion/lwe-proof-carrying-data.md). Keys used in binary-counter order give fixed-length proofs that expose a faulty step to a trapdoor: an impractical feasibility result, with a barrier to extraction.
- [Proof-carrying data at any depth in a low-degree oracle model](recursion/low-degree-oracle-pcd.md). If the hash is an ideal low-degree polynomial over a large field, proofs merge with zero knowledge, no computational assumption and a straight-line extractor whose error has no factor for depth.
- [Self-incriminating recursion: proofs that merge at any depth, from circular LWE](recursion/self-incriminating-recursion.md). A feasibility result in which each proof has room for an encrypted record of one forged layer, so unlinkable merges keep a fixed size.
- [Fixed-size merging to a capped depth, from Ring-LWE and the soundness of single proofs](recursion/capped-fixed-size-merging.md). Sketches how a lattice digest lets a reduction follow one payment down through merges without extraction, at an estimated 1.3 MB for depth 72.
- [Fixed-size merging without names, steered by hidden coins](recursion/nameless-fixed-size-merging.md). Secret coins in the keys steer the reduction to a payment, so payments need no short names that can clash; the sketched proof loses up to a bit per level.
- [Merged sentinels: reading one leaf through many merges](recursion/merged-sentinels.md). Assuming extraction for one merge, a planted LWE secret decodes a leaf's proof at a loss polynomial in the depth; we estimate megabytes per proof.
- [Checking an extractable lattice digest inside a binary-field proof](recursion/lattice-digest-link.md). A digest 1.16 times one child's size lets a reduction decrypt any chosen child, and a 132-bit oracle proof checks it, but merged proofs grow to an estimated 0.5–1.3 MB.
- [A local verifier and an oracle proof for fixed-size merging](recursion/local-merge-verifier.md). With about 16% extra data, our hash-based verifier splits into checks on three 2 kB pieces; rounds have 147 bits, of which the reductions leave 102 to 111 against classical attackers under the random-oracle heuristic at each level, and we estimate 5 to 7 s per merge.

### Barriers and lower bounds

- [Five barriers for merged and hidden proofs](recursion/merge-barriers.md). In restricted classical models, challenges kept outside circuits cost on-chain bits or reveal which proof was merged, and nested rewinding is exponential in depth.
- [What a random oracle alone gives for incremental proofs](recursion/random-oracle-incremental-proofs.md). Asymptotically, deterministic runs get unique, extendable proofs at subpolynomial overhead, while conditional barriers limit merging proofs made apart and black-box extraction of forgotten witnesses.
- [Lower bounds on the stub that each prover leaves in a batch](recursion/stub-batching-barriers.md). A stub is the part of a proof that stays on chain. With the challenge hash outside circuits, a local simulator, and statements that are known in advance and hard to prove without a witness, a stub with its share of the batch proof needs at least about 84 bits in a full block whose order is fixed, at 128-bit privacy. The stub alone needs about 124 when the verifier derives each prover's oracle points from its statement and stub in eight queries, and privacy holds against attackers limited only in their queries. Two lattice constructions use fewer challenges without shortening a stub.
- [Merges that forget their children pay for their history](recursion/forgetting-merge-history-law.md). In a model of merging that keeps Fiat–Shamir hashing outside circuits, and under hypotheses on entropy and extraction, small mergeable proofs force deep histories, and every level costs bytes on chain.
- [Barriers to linear and black-box merging of hiding proofs](recursion/mergeable-hiding-accumulation.md). Asymptotic evidence that merging hiding proofs by linear checks or black-box hashes and commitments costs bytes per proof, though 64 bytes is not excluded.
- [Lower bounds on the hash calls needed to check an object against its digest](recursion/foreign-object-absorption.md). Checking 8,192 elements against any computable binary hash graph needs at least 127 calls in our random-oracle model; an honest Merkle tree takes 415.
- [The price of free wiring: what extraction from a deep proof must lose](recursion/free-wiring-price.md). Free wiring lets any message in a merged proof's history feed any number of later steps, as the attacker chooses. With few possible messages, walking a deep history in stages loses far less than guessing a path, and asymptotic lower bounds limit certain black-box reductions.

### Related results and tools

- [Soundness of Kilian's protocol from a square-root number of rewinds](recursion/kilian-rewinds.md). Binding reductions need only two conflicting openings; the birthday problem is the worst case, and black-box lower bounds match its order at constant loss.
- [Simulation extraction for the cell's proof, and who can prove a payment again](recursion/cell-leaf-extraction.md). Under stated hypotheses, a stranger cannot extend a payment's life without stealing, or move an unmerged proof to another anchor without forging a signature.
- [Lemmas on sampling, folding, dithering and randomized encodings](recursion/sampling-folding-encoding-lemmas.md). Every finite function has a perfectly correct, statistically private encoding of degree 2, proved in Lean; other lemmas serve ML-DSA circuits, a block proof and a hiding digest.

## [8. Zero knowledge](../08-zero-knowledge.md)

### Rerandomizing by proving again

- [Unlinkable re-proofs for any hash](zero-knowledge/unlinkable-reproofs.md). Mixing salts into Merkle leaves makes proofs statistically witness indistinguishable for every hash, given true randomness, and re-proofs unlinkable under a condition on the circuit.
- [A hiding release for lattice merge proofs](zero-knowledge/hiding-lattice-release.md). Testing the input's spectrum removes the inner retry, giving a mergeable proof of roughly 500 kB that, under stated hypotheses, statistically hides all but its public part.
- [What one recursive step of a hash-based proof hides](zero-knowledge/proof-cycle-node-hiding.md). With true randomness and three implementation assumptions, a masked step is statistically witness indistinguishable for every hash; unlinkability, seeded hiding and zero knowledge follow conditionally.
- [When an honest run of a recursive step satisfies its circuit](zero-knowledge/proof-cycle-node-completeness.md). Reduces a completeness assumption that privacy needs to four tested facts about the code and a description of its gadgets, and tests the prototype's masking.

### Privacy of a whole ledger

- [A privacy game for pruned shielded ledgers](zero-knowledge/privacy-game.md). With the attacker as miner, sync service, payer and payee, two of our designs leak, mostly because a wallet's refusal to pay depends on secrets.
- [What the recursive and logged designs hide: proofs in the privacy game](zero-knowledge/privacy-game-proofs.md). With ideal proofs, a clock shifted by 511 blocks and three to seven added limits on the attacker, simplified wallets for both designs are private; most leaks are refusals to pay.
- [Proving ledger privacy with a simulator that searches for collisions](zero-knowledge/ideal-real-privacy-lifting.md). Assuming extraction and witness hiding, a simplified wallet's privacy survives real recursive proofs, if PRFs withstand the collision search or circuits add a trapdoor.
- [Privacy and liveness proofs for the recursive design](zero-knowledge/recursive-privacy-liveness.md). Wallets' reactions follow a plain rule however an attacker rearranges honest bytes, giving model wallets privacy; real proofs add assumptions on extraction, hiding and provers, and need a trapdoor constant drawn at random.
- [The last step of two ledger privacy theorems](zero-knowledge/privacy-theorem-last-step.md). Until a listed accident occurs, the last privacy game matches the ideal world: proved for the models of the flat and logged ledgers, and sketched across scheduled upgrades of the logged ledger that keep its timing and room.
- [A privacy theorem for the cell design](zero-knowledge/cell-privacy-theorem.md). In the keyed-data mode, where the circuit's BLAKE3 calls also carry data in the 32-byte key, payments showing the same symbolic pattern are indistinguishable, despite restores, clones and replayed randomness, assuming that key reveals are fixed when keys are made and that the symbolic wallet is faithful.
- [Signed anchors for the cell design: paying once, and privacy with standard BLAKE3](zero-knowledge/cell-privacy-standard-mode.md). With signed anchors and small locks, which are records that the wallet keeps of each attempt, no chain accepts both a payment and a retry naming it, if the wallet has read the chain since; signing gets 30–39 minutes, and the privacy theorem carries over for classical attackers.

### Barriers to rerandomizing without recursion

- [Barriers to rerandomizing proofs in the random-oracle model](zero-knowledge/rerandomising-proof-barriers.md). If adaptively programming the oracle suffices to simulate proofs, a rerandomizer that even malicious makers cannot trace yields a prover that needs no witness.
- [A lattice certificate that moves cleanly and never grows would give quantum money](zero-knowledge/lattice-certificate-lightning.md). Rerandomizing a certificate in superposition mints banknotes, and two alike yield a forgery; companion results concern the modulus, witness encryption and linear checks.
- [Four limits on rerandomizing a proof without recursion](zero-knowledge/lattice-rerandomisation-growth.md). In four separate models, affine rerandomization widens lattice proofs, short polynomial moves allow forgery or leakage, shiftable equations need many unknowns, and ideal proofs nest.
- [Steps that leave no trace: partial barriers in ideal models](zero-knowledge/untraceable-steps-barriers.md). If a one-message step's maker cannot spot its work and later steps use no keys, validators almost never repeat its own oracle queries; sketches draw consequences for merging, sync and lifting.

### Masking one hash-based proof

- [A binary-field proof for BLAKE3 circuits that hides its witness with any hash](zero-knowledge/hiding-binary-iop.md). A hash-based proof of 1,983 BLAKE3 compressions in 89 kB that, given true randomness, hides its witness statistically for any 256-bit hash.
- [Hiding a plain hash-based proof with masks in the circuit](zero-knowledge/circuit-masks-hiding.md). Masked circuits, coset leaves and retries make FRI and publicly wired WHIR proofs witness indistinguishable for every hash, given true randomness.
- [Two mask layouts that hide a multilinear proof](zero-knowledge/multilinear-mask-layouts.md). Places random cells in prime-field and binary circuits so that a small test on the challenges, which usually passes, implies witness indistinguishability.
- [What two masked hash-based proofs hide](zero-knowledge/masked-proof-hiding.md). Masks in the tower design's wallet and block proofs hide which witness was used, for any hash, given true randomness, challenge tests and layout assumptions.
- [What two masked proofs hide: completeness, late queries and inverse queries](zero-knowledge/masked-proof-hiding-completeness.md). Writes out the block proof's padded steps and proves them complete, and extends the wallet proof's bound to late queries and to inverse queries.
- [Hiding commitments from a bijection and a random string](zero-knowledge/bijective-hash-hiding.md). A public random offset makes salted digests of any permutation nearly uniform, so masked proofs hide without a random oracle; binding needs an ideal model.
- [Hiding a proof over bits with columns of random padding](zero-knowledge/pad-column-masks.md). About fifty columns of random bits, with a few other masks, give a variant of our interactive oracle proof for Keccak honest-verifier zero knowledge and keep it mergeable.

### Hiding merges, circuits and signers

- [The logged design: what one more proof hides, and what stays visible](zero-knowledge/logged-design-hiding.md). For a few bytes per payment in full blocks, anchors or merge trees can be hidden from chain readers, though not from relays or mergers.
- [Hiding the merge tree behind one masked proof](zero-knowledge/masked-merge-tree.md). With honest mergers and block provers, the logged design's blocks can hide how payments were merged, keeping its 111-bit supply bound on chains that do so from the start, and similar full-block sizes.
- [Hiding a little more in the logged design: piles, sorted covers and shorter histories](zero-knowledge/logged-design-hiding-proofs.md). Shuffling a block's nullifiers and outputs, merging by a fixed rule, and shrinking proofs that old notes are unspent, with costs; partly proved, partly sketched or conjectured.
- [Hiding which circuit a proof ran, and whether it verified another proof](zero-knowledge/hidden-selector-child-proof.md). Masked rounds of 24 bytes each let accounts mix two signature schemes, or use thresholds up to 15, without the proof showing which.
- [What a lattice signature may show, and a split-prover barrier](zero-knowledge/lattice-signature-exposure.md). With one small change to the key, most of an ML-DSA signature can be shown anonymously; handing off an unfinished hash-based proof in the natural way meets a barrier.
- [Hidden proof layers that add no random-oracle heuristic](zero-knowledge/hidden-proof-layers.md). Forcing the prover to hash an encoding of what it verified shrinks a prototype block proof from 95 to 21.6 kB, with classical security bounds.

### A lattice proof with no random oracle

- [A concrete lattice NIZK with no random oracle](zero-knowledge/oracle-free-lattice-nizk.md). Knowledge soundness and, separately, zero knowledge from Ring-LWE, Module-LWE and SIS; a close variant makes 19–86 MB proofs, with weak bounds at that size.

### Untrusted provers and helpers

- [An interactive warden against hidden messages in hash-based proofs](zero-knowledge/proof-warden.md). Without recursion or the witness, a warden rerandomizes a proof as it is made, so a subverted prover can withhold it but not alter it.
- [Private proving on one server that the client never checks](zero-knowledge/private-server-proving.md). Two homomorphic constructions let a client that has checked its witness answer any reply, so its reaction leaks nothing, though in one of them it must not be rolled back within a session; we estimate thousands of server core-seconds or more for 500 hashes.
- [Private delegated proving from relaxed proofs of encrypted computation](zero-knowledge/encrypted-run-proofs.md). A server proves wide, shallow encrypted computations at an estimated 4.8 to 7.2 times their cost, but a spend is too deep at our parameters.
- [Additive randomized encodings with no decoding error](zero-knowledge/additive-randomized-encodings.md). Every finite function has a statistically secure additive encoding that always decodes; a 2.9 kB two-party balance test hides values but does not bind them.
- [A mixing bound for separately checked shuffles](zero-knowledge/shuffle-mixing-bound.md). When a cheater can test each stage only separately, two indistinguishable dummies let every further shuffle of n ≥ 6 items divide the bound by 2√(n−1).

## [9. Private delivery](../09-delivery.md)

### Many addresses, one scan

- [One key, any number of addresses: a diversified KEM from Module-LWE](delivery/diversified-kem.md). Every address is a fresh batch of LWE samples under one secret, so one 0.1 ms trial covers them all, with 1,584-byte addresses and ciphertexts.
- [Stateless addresses from hashes must trade privacy against scanning work](delivery/blind-address-issue.md). Recognizing payments with T random-oracle queries lets observers with unlimited computation and polynomially many queries link stateless addresses with advantage about 1/T, or link their payments; LPN and its sparse variant suffice asymptotically against efficient observers, for one payer per address.
- [One re-encryption for many keys: trial decapsulation under ML-KEM](delivery/trial-decapsulation.md). A wallet decrypts under every key, lets a tag pick one, and checks only that: 6.7 µs per ciphertext for eight keys, in batches, against 33 µs key by key.
- [The diversified KEM with shorter ciphertexts, or on eight samples](delivery/lwe-diversified-addresses.md). Parameters of our own cut the ciphertext to 1,488 bytes; a lossy reduction needs only ML-DSA-87's eight samples, at 2,384 bytes.
- [Anonymous delivery with wrapped ML-KEM in the cell design](delivery/cell-labeled-kem.md). A 48-byte wrapper binds ML-KEM ciphertexts to their outputs and hides the payee from classical chosen-ciphertext attackers, though addresses that share a key are linkable.
- [Three wallets that issue fresh addresses without a counter](delivery/one-key-kem-wallets.md). A random address index that the payer carries back replaces the counter; only the scanning wallet needs a new KEM, which, by a proof sketch with looser bounds, can also rest on ML-DSA-87's lattice instance at 35% more bytes per payment.
- [Private delivery in the cell design, against quantum attackers](delivery/delivery-kem-quantum.md). Under Module-LWE, wrapped ML-KEM and two Gaussian sets of our diversified KEM stay private against quantum oracle queries, with a square-root loss on one term.

### Finding payments without a scan

- [An exact linear test for many addresses under one lattice key](delivery/exact-linear-test.md). Given a witness for each clue, a lattice detection test reveals only whether the wallet issued the named address; retrieval through one server is sketched.
- [Message detection by servers that hold no keys, and why short reads leak a count](delivery/keyless-message-detection.md). In theory, one public lattice-based index lets every wallet find its payments without scanning; short, attributable reads must leak something about how many it received.
- [Exact records for light wallets, and the price of not scanning](delivery/delivery-and-authority.md). Header commitments keep servers from hiding a wallet's spends; four ways to find payments without scanning each trust someone or drop the static address; a KEM that tries 512 keys in 0.04 ms.
- [With an ideal KEM, private one-round detection costs most of a ciphertext per entry](delivery/one-round-detection-bound.md). With classical algorithms, sparse ciphertexts and a stateless wallet, a server that holds the address and learns nothing can shorten each ciphertext by little more than its randomness.

### Reading privately from servers

- [Private batch lookup from one lying server, tied to block headers without a key](delivery/private-batch-lookup.md). Given a hash-based proof of tables and hints, lattice retrieval returns true answers and aborts reveal no keys, if the wallet has fresh or secret randomness and runs in fixed time, and blocks and key sets are fixed before the tables are salted. A stateless wallet on it reads 17 MB a day at ten payments per second.
- [Mask, then shift: abort-safe linear PIR](delivery/abort-safe-linear-pir.md). By encrypting a random query and shifting it only afterwards, a client can check answers against a hash root while its aborts reveal little.
- [Tying lookup tables to block headers with a hash-based proof](delivery/keyless-window-tie.md). Gadgets that trade tuples show that tables follow from 512 irregular blocks, in 64 kB; soundness on valid blocks, and on epochs with no word of all ones, assumes random oracles, a sound recursive step and extraction through the recursion.
- [Sharing a point function among many parties, over any finite field](delivery/distributed-point-functions.md). A pseudorandom generator and one seed per permutation of the servers, in each table row, keep an update private if one server is honest. For three and four servers and a large prime, no perfectly correct scheme of this shape with negligible leakage uses fewer seeds.

### Shorter ciphertexts and addresses

- [A ticket KEM: many senders share one lattice ciphertext](delivery/ticket-kem.md). Up to 256 senders share one lattice ciphertext, with megabyte keys and privacy that rests on proof soundness. The theorems cover payees who check each proof, which keeps 84–88 kB per payment; with merged proofs, under the usual assumptions for recursion, 81–111 bytes stay in full batches.
- [Sealed address handles and a 25-byte scan record](delivery/sealed-address-handles.md). A 32-byte handle locates, decrypts and authenticates an address, and a salted Merkle tree lets stateful wallets detect and witness notes without private information retrieval.
- [Lattice building blocks: packed ciphertexts, short clues and signatures that add](delivery/lattice-building-blocks.md). Packing strangers' ciphertexts cuts 1.6 kB to 239–282 bytes, given 24 kB addresses and a second message; the additive signatures are theoretical.

### Other uses of lattice encryption

- [Laconic encryption and one-round threshold batch release from a monomial tree](delivery/monomial-tree-laconic-encryption.md). Interpolating 512 children per node gives Module-LWE ciphertexts of 32.6 kB (laconic) and 63.1 kB (batch, honest dealer) for 2^27 indices, with selective chosen-plaintext security.
- [Shuffling lattice keys with one short broadcast](delivery/broadcast-key-shift.md). A stranger re-keys and shuffles LWE keys a bounded number of times, and owners read 4–7 MB per shuffle; too heavy for pruning a ledger.
- [Showing that a note is unspent, by reverse lookup or by labels released on inclusion](delivery/reverse-lookup-labels.md). If history is stored, lattices can in theory check a note over many epochs at once while retries stay unlinkable, except to a helper given keys for their epochs, at gigabytes to petabytes per spend.
- [A lossy key wrap from ML-DSA-87's lattice problem](delivery/lossy-key-wrap.md). A 3,008-byte encryption statistically hides a 256-bit key under a typical uniform string, yet under almost every planted string a reduction opens every valid wrap.

## [10. Wallets that lose their files](../10-wallets.md)

### Finding payments without files

- [Short shielded payments that a wallet finds from seed and chain](wallets/seed-chain-payment-recovery.md). A stateless wallet sends one ML-KEM ciphertext, then 480-byte payments; if approvals bind a chain prefix and the payer's device runs our check on every one, a malicious host cannot hide them from the payee.
- [A scanning wallet built on a standard KEM](wallets/scan-stateless-wallet.md). A wallet on ML-KEM finds payments by trial decryption; given ideal proofs, its cache is dispensable, and its losses and leaks are bounded classically.
- [The fee note as a channel: short payments for stateless wallets](wallets/fee-note-channel.md). Each payment spends the previous one's leftover fee, whose nullifier becomes its tag, so later one-input payments take 412 bytes instead of 2,108, proofs apart.
- [Two zero-value actions let stateless wallets find payments by tag](wallets/forgetful-wallet-payments.md). Making a channel's order part of validity keeps approved payments findable, at a computed 32 MB daily for 100 payments per second, with privacy leaks.
- [Finding payments from the seed with an eight-byte tag](wallets/flat-lookup-payments.md). Tags cut a stateless wallet's daily reads from 2 GB to 17 MB at ten payments per second, but address holders see payments arrive.
- [Four stateless wallets for the prime design, and what each gives up](wallets/prime-wallets.md). With state loss, looking up tags links payments and scanning reads gigabytes daily; we price four sketches, define a game and prove a birthday bound.

### Paying once

- [Paying a debt once: a barrier, a signed chain prefix and shared accounts](wallets/paying-once.md). On our recursive ledger, a lone signer with no memory must link or wait; a signed prefix costs 65 hash calls and no on-chain bytes. With it, a single honest scanning wallet that validates the chain and waits out short expiries, with an attentive user, pays a debt to one address once after losing its files, given a bound on how much shorter its view can be at a start than at an earlier request.
- [Paying an invoice once by refunding the repeats](wallets/invoice-once.md). The payee draws the amount once and the payer reclaims later attempts unaided; supply integrity and paying once, net of refunds, are proved on paper with ideal proofs.

### Wallets that keep state

- [What a wallet gains and risks by keeping state](wallets/file-keeping-wallet.md). On paper, remembering channel keys shrinks a repeat payment from a scanning wallet's 2,272 bytes to 444 and daily reads 200-fold, but stateless wallets with channels come close, and lost files can cause paying twice.
- [A stateful wallet for the recursive design](wallets/stateful-light-wallet.md). Channels and tags cut a repeat payment to 444 bytes; the seed still finds honestly sent money, but paying once and privacy rest on files.
- [Four options for stateful wallets](wallets/wallet-options.md). A shorter KEM ciphertext, shared accounts set up off chain, proving before signing from stocked keys, and a sketch of payee-bound tokens, with their costs.

### Lower bounds

- [Lower bounds for stateless wallets: delivery, lookups and joint signing](wallets/memoryless-wallet-barriers.md). In precise classes of schemes, a private wallet that remembers nothing needs a ciphertext per transaction, a linear scan, and downloaded bits for every spend.
- [Three barriers to private witness upkeep, and a private path refresh](wallets/private-witness-upkeep.md). With small enough state or downloads, blind syncing and hidden path fetches imply oblivious transfer, though hashes can privately refresh a Merkle path already held.
- [Lower bounds on the bytes a ledger keeps and on the length of private names](wallets/kept-bytes-short-names.md). Seed recovery needs about 25 retained bytes per payment between strangers with hash-based privacy, at our parameters; dense names hidden from helpers who pool their views and know the holder imply key agreement.
- [What it costs to keep copies of a stateless wallet unlinked](wallets/memoryless-wallet-copies.md). In an ideal model with copies in lock step, lower bounds trade a payee's reads against linked or conflicting payments and on-chain waits; a rock-paper-scissors tournament meets the two-copy bound.

### Paying jointly

- [Joint payments with session memory only](wallets/session-memory-joint-payments.md). Several payers share a transaction and prove separately, passing the balance through salted hashes, in a session that is safe to lose, clone or replay.
- [Two owners can fill one hash-based wallet proof](wallets/segmented-hash-proof.md). Passing each column's hash along lets distrusting owners make a proof that looks solo, for 1 kB more, 47 round trips and 6.6 MB uploaded.
- [Co-funded bundles and shielded rewards without new circuits](wallets/co-funded-bundles.md). Six device rules let several accounts fund one bundle while bounding each one's loss, and one consensus rule lets a miner shield a block reward.

### Relaying payments and proofs

- [Relaying merged proofs: three rules that fail and four limits that hold](wallets/merged-proof-relay.md). On a simulated network, merging cuts a miner's proof downloads twentyfold at three payments per second and ninefold at seven, but cheap attacks break our rules; whether any rule withstands floods is open.
- [What a flood must pay: a mempool and relay policy for the logged design](wallets/pool-relay-flooding.md). Fee bands back relayed traffic with pooled fees, and we prove that crowding a payment out of late blocks takes a block of fees, if the miner keeps payment bodies, follows the policy and holds the payment or is offered it by a timely peer that it chose.

## [11. Twelve ledgers](../11-designs.md)

### The three leading designs

- [The recursive design: a hash-based shielded ledger whose proofs merge at any depth](systems/recursive-design.md). Checking sums and signatures inside proofs leaves 352 bytes per payment, before memos, and a 60 kB block proof; the ledger is safe assuming extraction.
- [The logged design: merging proofs with no random oracle in any circuit](systems/logged-design.md). Leaving 0.6 kB of digests per payment on chain lets anyone merge hash-based proofs, with supply integrity proved against classical attackers, given ideal oracles and correct circuits. Given also a collapsing hash, and before merging starts, the proof extends to quantum attackers that call honest parties classically.
- [Lattice folding beside hash-based recursion: what a payment costs](systems/lattice-folding-build.md). The lattice-node wallet proves in about 0.2 s, three to seven times as fast as the recursive design's, and uploads 286 kB, while on-chain bytes are about the same.
- [The lattice-node design: Tachyon's architecture on lattice folding](systems/lattice-node-design.md). Splits a payment into facts held as a polynomial's roots, so anyone can merge or unmerge proofs; funds are safe given witnesses, on one chain with no upgrade, and extraction is assumed.
- [What five ledger designs assume, and what a payment costs in each](systems/design-premises-and-costs.md). Three designs assume extraction and two prove it classically; in busy blocks all take about 0.5–1.0 kB per payment, or 2.3–2.7 kB with a memo.

### The other nine designs

- [The flat design: a pruned shielded ledger without recursion](systems/flat-design.md). Extraction is proved against classical attackers, as validators derive every challenge from digests on chain. The trade-offs are merging, scanning, and uploads of 710 kB with the base parameters, or 287 kB with parameter set A, which uses different coding tests.
- [The prime design: Tachyon's structure on a hash-based recursive proof](systems/prime-design.md). Keeps Tachyon's layout using hashes alone, with sums and signatures inside recursive proofs that leave a 107 kB block proof; Lean proves a model's safety up to collisions and forgeries, assuming extraction.
- [The hash-node design: Tachyon's architecture on hash-based recursion](systems/hash-node-design.md). Treating every statement as a Merkle leaf, with one hidden child per wallet proof, keeps most of Tachyon's workflow on BLAKE3, in 71 kB proofs.
- [The cell design: a shielded pool built from one fixed unit](systems/cell-design.md). Two-action cells and static nullifiers give nearly stateless wallets from hashes and one lattice KEM, at 2,250 bytes per payment, proofs apart, and a full scan.
- [The sealed-cell design: separate proofs for value and spend authority](systems/sealed-cell-design.md). Separate value and authority proofs open one hash commitment, which replaces Zcash's rerandomized key and hides quorums up to fifteen, for 114 kB per payment.
- [The standard-parts design: a shielded pool on ML-DSA-87 and ML-KEM-1024](systems/standard-parts-design.md). Hides three ML-DSA signature checks in one non-recursive proof and delivers by whole ML-KEM calls, for 143 kB of proofs and sometimes linkable addresses.
- [The one-proof design: a 61 kB block proof that hides how it was assembled](systems/one-proof-design.md). Non-recursive wallet proofs aggregate at 3 ms each in large blocks; the supply bound is conditional in an ideal world, heuristic on real hashes.
- [The tower design: a hash-based shielded ledger under four fixed levels of proof](systems/tower-specification.md). The rules from keys to wire format: a two-input payment takes 348 bytes without a memo, and 910 share a 101 kB block proof.
- [The registry design: specification of a hash-based shielded ledger](systems/registry-specification.md). A whole shielded ledger from hashes and one KEM, in which stateful wallets bring a payment over an open channel to 342 on-chain bytes.

### Ledgers built around one idea

- [An unmerged ledger: 22 kB payments and no block prover](systems/unmerged-ledger.md). Each payment keeps two hash-based proofs tied to one hidden key, with a prototype, a classical safety proof and a sketched privacy proof, both modeling the Fiat–Shamir hash as a random oracle and assuming correct circuits.
- [A faster verifier for the unmerged ledger](systems/unmerged-ledger-stages.md). Sharing one weight vector across all Keccak calls cuts a prototype's check of a payment from 20 ms to 2 ms, for 1.2 kB more.
- [How often the unmerged ledger's hiding tests pass](systems/unmerged-ledger-hiding.md). Bounds the pass rates of the rank tests that hiding needs, and shows, for an ideal hash and the shapes used with static nullifiers, that a prover that skips nonces rarely gets stuck.
- [The thin ledger: about 110 bytes per payment](systems/thin-ledger.md). Hidden accounts must walk through their own debits before spending, so a hash-based payment needs only a debit, a credit and one prunable word.
- [Feed-forward notes: shielded payments with no hash in any circuit](systems/feed-forward-notes.md). Each note begins its own spending proof, so supply integrity is provable with random oracles, at the cost of invoices, stateful wallets and linear work.
- [What consensus must check, and swaps without a shared transaction](systems/consensus-checks-swaps.md). Hidden spends are safe unless they overlook each other in a cycle, and the write-once tags that prevent this also settle two-party swaps.
- [A gray-box pool, whose supply does not depend on the cipher in its circuit](systems/gray-box-pool-supply.md). Commitments that bind by counting keep supply intact for every well-formed cipher program, in the random-oracle model; short proofs need batch sessions reading every note.
- [Gap covers: a ledger that locks collateral and checks a sample of proofs](systems/lock-first-ledger.md). A model ledger accepts transactions unverified and stays provably solvent without recursion, at the price of locking several percent of coins; lower bounds explain why.
- [Unlinkable merges at any depth from LWE, and a polylogarithmic ledger](systems/ranked-records-ledger.md). Ranked keys and a hidden counter give fixed-size proofs that merge unlinkably without random oracles or circular security; a feasibility result, at astronomical sizes.
- [A ledger from the soundness of single proofs](systems/one-proof-ledger.md). Encrypted witnesses let supply integrity and spend authority rest on sound wallet and merge proofs, given an extractable block proof and capped merging.

### Costs and assumptions across designs

- [What a payment costs without curves, and which costs are our own](systems/payment-layer-costs.md). Prices ciphertexts, signatures and proofs on the recursive design, compares five wallets' bytes and daily reads, and traces waits and junk mostly to our own rules.
- [What we assume of keyed BLAKE3, and the price of plain hash calls](systems/hash-modes.md). Unkeyed calls stay closer to the published analyses; the flat design loses one bit and some speed, and the recursive design loses room in some circuits.
- [What a wallet reads in a day, by scanning and by private lookup](systems/daily-reads.md). At ten payments per second a scan reads 2 GB, our channel wallet 18–53 MB, by the notes that it holds, Tachyon's flow on the same tables 13–48 MB, and a stateless wallet that needs ledger changes and a proved list 15–25 MB.
- [Wallet provers on 64-bit Arm](systems/arm-wallet-runs.md). With the instructions phones have, one core of an Arm server proves a two-input payment in 1.6 to 3.3 s; downloading the chain is the heavier burden.
- [When honest provers fail, and how a fresh salt keeps it rare](systems/honest-prover-completeness.md). With hashes modeled as random, a 120-bit salt leaves no input that reliably stops a prover; six rules and sketched sums cover the provers of three hash-based designs.
- [Stating the proximity bound in ten lines of Lean](systems/trusting-proximity-bound.md). The implemented form of the polynomial-multiplier test's one-round bound becomes an integer inequality using only Mathlib's definitions, and is followed into three interactive verifiers.

### More on the recursive design

- [A shielded ledger on hashes, rule by rule: the recursive design in full](systems/recursive-design-specification.md). The rules, theorems and costs of a pruned ledger with mergeable 81 kB proofs, safe under assumed extraction, whose wallets can still pay twice.
- [What the recursive design guarantees, and under which assumptions](systems/recursive-safety-statements.md). The exact wording of the main theorems on supply, spend authority, pruning and delivery, with their shared conventions, the extraction assumption and what Lean checks.
- [The recursive design end to end: what follows once extraction is assumed](systems/recursive-design-end-to-end.md). From assumed extraction and assumptions on hashes, circuits and users, the 81 kB variant gets supply integrity and spend authority by classical reductions, and privacy for model wallets, in a modified game, with a heuristic and two sketches on provers' failures.
- [What lattice signers and a one-key KEM add to the recursive design](systems/recursive-lattice-authority.md). Surveys two lattice signers and a one-key KEM, and argues for the first that a separate sumcheck for ordinary proofs and lattice proofs that speak only of signatures and keys keep a bug in the lattice code from creating money. This assumes extraction, that the other circuits are correct and that the ledger's theorems hold for any signature test.
- [Exchanging parts of the recursive design for familiar ones](systems/recursive-design-exchanged-parts.md). A coding bound with a short proof enlarges the mergeable proof from 81 to 128 kB; standard SLH-DSA adds 24 bytes but doubles or triples the proving after approval. A published lattice fold would hand on megabytes of witness.
- [How long the recursive design takes to prove and verify](systems/build-timings.md). On one warm core, the two variants prove a payment from new notes in about 1.5 s and 0.67 s, and verify in 8–11 ms.
- [A validator for the recursive design, and what Lean proves about it](systems/recursive-design-theorem.md). With the witnesses, inflation or an unsigned spend produces a hash collision or preimage; separately, one recursive step is classically sound with an ideal cipher and a uniform key.
- [Checking the recursive design's circuits in Lean](systems/recursive-machine-checks.md). If two mechanical checks pass and extraction holds, an accepted proof's witnesses meet the spending and signing relations, or yield a hash collision or preimage.
- [A pruned shielded ledger from hashes, signatures and proofs](systems/hash-signature-ledger.md). One hash per four actions replaces value commitments and rerandomized keys; we prove integrity given witnesses, and, for one payer and public memos, privacy up to a leak with ideal proofs and a random oracle.
- [Privacy from a fixed hash, and the steps from the pruned ledger to the tower design](systems/hash-signature-ledger-games.md). With ideal proofs, pseudorandomness and preimage resistance replace the ledger's random oracle for indistinguishability, and most integrity guarantees survive ten steps to the tower design.
- [The recursive pruned shielded ledger](systems/recursive-pruned-ledger.md). Assuming extraction, a hash-based ledger stays sound under merging, trusted upgrades, cached history and shared accounts; with ideal proofs, much privacy survives encrypted memos.
- [Two extensions of the recursive ledger: co-payers, and memo privacy for a fixed hash](systems/recursive-pruned-ledger-privacy.md). Co-payers can share outputs without funding any they have not seen; with ideal proofs and early openings, memo privacy needs no random oracle.

### More on the logged design

- [A shielded ledger whose proofs strangers can merge, with no oracle in any circuit](systems/logged-ledger-theorems.md). Specifies the logged design and proves it safe classically, given ideal oracles, a collision-resistant hash and correct circuits: supply integrity gets 120 bits, or 111 with merging.
- [The four proof systems of the logged ledger, and why they are sound](systems/logged-ledger-theorems-soundness.md). Hash-based proofs for a payment's actions, a device's approval, merging and whole blocks, proved sound against classical attackers given ideal oracles and correct circuits.
- [The logged ledger in use: pruning, upgrades, wallets and privacy](systems/logged-ledger-theorems-pruning.md). Extends the logged ledger's safety to pruning and timing-preserving upgrades, shows how a sole owner's wiped wallet can avoid paying twice, and sketches privacy under merging.
- [The logged ledger's two stages: a sharper bound, a quantum bound and the costs](systems/logged-ledger-theorems-stages.md). Before merging begins, supply integrity gets 120 classical bits with ideal oracles, against 111 afterward, and a quantum bound that reaches 1/2 near $2^{63}$ queries, on ideal hash values and estimated running times, leaving out mining and wallets' scans.
- [What the logged ledger's theorems assume, and how much of them Lean checks](systems/logged-design-premises.md). Lists 43 assumptions and the rules for changing timing; Lean checks pruning, and classical supply bounds, under hypotheses that toy instances with a mined payment meet.
- [A validator in Lean, and what its safety theorem leaves to trust](systems/lean-validator-trust.md). Lean reduces inflation, double spends, altered payments and theft on a runnable validator to hash collisions and pseudorandomness, for classical attackers and a random oracle.
- [Reducing supply integrity to hash collisions for a validator written in Lean](systems/lean-supply-reduction.md). For running validator code, Lean checks that classical inflation produces a collision on 255 or 480 bits of TurboSHAKE256, with random-oracle challenges. Under birthday collision costs this gives 120 bits.
- [Beyond safety: spending, hiding and upgrades on a validator in Lean](systems/validator-further-theorems.md). Classical reductions show when an owner can build the next block, that proofs can be simulated, and that safety extends to rules loaded after genesis.
- [Signing without a counter: the logged design's bounds after $2^{64}$ approvals](systems/approval-count-bounds.md). Honest approvals barely move the classical safety bounds; in our sketches they weaken the quantum bound if the devices' time is counted, and the privacy bound's birthday terms can count them as ordinary work if every published wallet format uses wider random values.
- [Closing a log of merged proofs with one succinct proof](systems/closing-merged-logs.md). Keeping the log off chain preserves classical bounds on inflation and theft, given a straight-line extractor for the block proof and the random-oracle heuristic, but takes more proving time than checking the wallet proofs in the block proof.
- [An encrypted witness in the log shortens commitments](systems/closing-merged-logs-bytes.md). A key that the extractor reads from the wallet's hash queries leaves one payment to rewind, and allows 32-byte commitments at about 1 kB of off-chain log per payment.

### More on the flat design

- [A ledger theorem with no random oracle in any circuit](systems/ledger-theorem-no-oracle.md). If validators derive challenges from on-chain digests, rewinding extracts every aggregated proof's witness, giving classical supply integrity and spend authority, with digests twice as long.
- [Rewinding at the last challenge, and other extensions of the ledger theorem](systems/ledger-theorem-extractor.md). A faster extractor for proofs that decode despite wrong columns; the ledger theorem also extends to later oracles, six variants of the format and slow-to-read aggregates.
- [A pruned shielded ledger with no Fiat–Shamir hash in any circuit](systems/flat-ledger-theorems.md). Proves the flat design safe and private against classical attackers in the random-oracle model, without assuming extraction; the bound on inflation is about 112 bits, and those on theft and privacy give less with many users.
- [Supplement: the flat ledger's constraints, block proof and variants](systems/flat-ledger-theorems-details.md). Writes a whole payment as equations on bits, builds a block proof that extracts without rewinding, and explores upgrades, other signers and light wallets.
- [What the flat ledger's theorems assume](systems/flat-ledger-premises.md). Twenty conditions on encodings, chain rules, devices and users, what a user can still lose, and how much of the safety proof Lean checks.
- [Sending the KEM ciphertext once: channel memos and a stateful wallet for the flat design](systems/flat-ledger-memos.md). Stateful wallets cut a full block's repeat payment from 2,076 bytes to 966; supply integrity, spend authority and, for disclosures fixed in advance, privacy up to a listed leak survive lost files, and a wallet that believes its servers reads 9 MB per day at ten payments per second.
- [One format for the flat design, at three digest lengths](systems/flat-parameter-set.md). Combined savings cut the upload from the 366 kB of the quantum parameter set W to a computed 288 kB on set A (287 as built), and shorter digests save up to 216 bytes on chain under stronger assumptions; classical safety has a proof, quantum safety and privacy have sketches.
- [Supplement: further savings and options for the flat design's format](systems/flat-parameter-set-joins.md). Laying the signature's hash chains end to end in the circuit, or doubling an epoch's length, each cuts set A's 288 kB upload by 22 kB, and 32-bit symbols by up to 32 kB.

### More on the prime design

- [The ledger rules of the prime design](systems/prime-design-rules.md). Labeled rules for keys, proof steps, consensus and validators, with a lemma that the circuits' shortcuts admit no new stamp, barring hash collisions and hash outputs of zero.
- [The prime design: a signing device that keeps only its seed](systems/prime-device-spec.md). Rules for a hardware wallet that recomputes what it signs and by default rebuilds payees' ciphertexts, with its owner's duties and the attacks that shaped them.
- [What Lean checks for the prime design](systems/prime-lean-checks.md). Assuming extraction, a Lean model of the ledger keeps funds safe unless its log holds a collision or forgery; simpler models give restricted privacy.
- [What the prime design costs in a prototype](systems/prime-measured-costs.md). A payment from new notes proves in under a second; old notes cost more in sorting than proving, and with equal memos a payment matches Tachyon's size once about 200 share the 107 kB proof.
- [A transparent pool without scripts for the prime design](systems/prime-transparent-spec.md). Public coins hash a threshold policy; assuming extraction and no hash collision or hash output of zero, one induction shows that no coin or note is spent twice on a chain under one set of rules.
- [The builder variant of the prime design: history indexed by proofs](systems/prime-consensus-rules.md). Untrusted builders radix-sort each epoch inside proofs, so one bucket of at most 64 values shows a nullifier absent; exact rules and, given witnesses, a paper proof that funds are safe on one chain under one set of steps.

### More on the cell designs and the tower design

- [A shielded ledger with one end-to-end theorem, and what it costs](systems/end-to-end-theorem.md). In the oracle-free variant of the cell design, validators derive every challenge outside the circuits, so one conditional theorem bounds inflation, double spending and theft, at 101 to 123.8 bits against classical attackers.
- [The cell design's specification: rules, games and theorems](systems/cell-specification.md). One two-action circuit serves every transaction, with supply integrity, spend authority and delivery proved given witnesses, and privacy, for revealed keys fixed in advance, under stated assumptions on the wallet.
- [Carrying the cell design's security through 13 levels of proof](systems/cell-transfer-bounds.md). Granting the random-oracle heuristic at each level, errors only add: in the keyed-data mode, with correct circuits, ideal hashes and no loss from the heuristic, bounds on supply integrity and spend authority keep about 126 classical and 62.8 quantum bits.
- [The cell design on BLAKE3's public interface](systems/cell-standard-blake3-mode.md). Calling BLAKE3 only through its public interface, with a statistically hiding coset commitment, costs a cell 826 hash calls instead of 634, and with correct circuits, ideal hashes and no loss from the random-oracle heuristic at each level of proof, the bounds on supply integrity and spend authority give 122 classical and 62.8 quantum bits.
- [A one-layer block proof cuts nineteen uses of the random-oracle heuristic to two](systems/seal-oracle-steps.md). With SHA-256's compression function modeled as random and used by no wallet proof, and with sound rounds and correct circuits, a ledger with non-recursive block proofs reduces to one with no aggregation.
- [Ledger rules for a block proof without recursion](systems/seal-ledger-rules.md). Blocks carry their own evidence, which anyone may compress once buried; we bound faked depth given limited difficulty growth, and prove, under further rules, with no recursive proof tested alongside and no format withdrawn, that nodes which neither skip nor rejoin agree on validity after pruning differently.
- [The tower design end to end: from four levels of proof to ledger security](systems/tower-design-end-to-end.md). Given correct circuits and heuristics that nearly assume their conclusions, classical ideal-model losses sum to 127.1 bits for supply integrity and 126.4 for spend authority.
- [A verified test of what a proof tower's circuits say](systems/proof-tower-machine-checks.md). Lean proves that circuit files passing one mechanical test hold the verifier of the level below and enforce two short wallet statements; our files pass it in a compiled run.

## [12. Proofs against quantum attackers](../12-quantum-proofs.md)

### Hash functions as random oracles

- [A sharper bound for the quantum indifferentiability of the sponge](quantum-proofs/sponge-quantum-indifferentiability.md). On a random permutation, a sponge of capacity c stays indifferentiable against quantum queries that cost up to about 2^(c/3) permutation calls in all, at every rate; the same argument covers prefix-free Merkle–Damgård chains over a random function.
- [A collapsing bound for sponges with no square root on the capacity](quantum-proofs/sponge-collapsing-bound.md). For a sponge on a random invertible permutation, the quantum collapsing advantage has the order of the collision bound; an appendix treats many prefix keys.
- [Lemmas for random oracles under parallel quantum queries](quantum-proofs/quantum-oracle-kit.md). Explicit bounds, by the attacker's queries and depth, for search, collisions, reprogramming, many secrets opened adaptively, and extractors that follow Merkle trees.
- [The flat ledger's random oracles, built from one-block BLAKE2b calls](quantum-proofs/chained-blake2b-oracles.md). Chaining one-block BLAKE2b calls keeps the simulators fast, so the flat ledger's classical bound on supply integrity loses one bit over a weakly ideal cipher.

### Rewinding a quantum prover

- [Quantum rewinding for Kilian's protocol and interactive BCS in linearly many runs](quantum-proofs/quantum-kilian-rewinding.md). With a collapsing hash, a weakly coupled quantum table recovers Merkle-committed strings without state repair, even for adaptive verifiers, at the price of large constants.
- [Extracting from Merkle trees without repairing the prover's state](quantum-proofs/table-filling-extraction.md). Weak coupling to an empty table extracts from quantum Fiat–Shamir provers, given collapsing and quantum RAM; even a weak guarantee needs about 400-bit nodes.
- [Quantum extraction for one lattice fold](quantum-proofs/quantum-lattice-fold-extraction.md). Extracts a witness from one Fiat–Shamir lattice fold with error quadratic in quantum queries, assuming Module-LWE and a collapsing hash, at the cost of a taller commitment matrix.
- [Short public digests against quantum attackers: the clock test](quantum-proofs/clock-test.md). A reduction for single-challenge proofs shows that, with a round error of about 2^-136, an ideal hash, quantum RAM and a key with a trapdoor, 203 bits keep a 2^64-step attacker below even odds, and 237, with a smaller round error, below 2^-20.

### A whole ledger without recursion

- [Encrypted witnesses give the flat design a quantum reduction](quantum-proofs/flat-ledger-quantum-variants.md). Each payment encrypts its witness under a key that the reduction searches for, bounding inflation with quantum random oracles; set W uploads 366 kB, figures heuristic.
- [Quantum reductions for a shielded ledger without recursion](quantum-proofs/quantum-ledger-reductions.md). Making each payment true or false by itself lets one quantum rewinding reduce inflation and double spends to very slow attacks on a fixed hash.
- [Quantum reductions for the privacy of a shielded ledger](quantum-proofs/quantum-ledger-privacy.md). Proves that the flat ledger stays private against readers of the chain and its relays who turn quantum later, if its keyed hash and memo encryption resist them and nobody's action depends on quantum work, and sketches that two modified ledgers do against attackers who are quantum throughout.
- [Supplement: one parameter set under one quantum theorem](quantum-proofs/quantum-ledger-reductions-set.md). Set W nearly halves the flat ledger's upload, to 366 kB; with ideal hash values, and leaving out mining and wallets' scans, its inflation bound reaches 1/2 near $2^{63}$ quantum queries.
- [Supplement: rewinding by segments, parallel queries, and the numbers](quantum-proofs/quantum-ledger-reductions-segments.md). With quantum RAM, rewinding one segment of the run at a time cuts the slowdown of a quantum rewinding test to about its square root, and ideal hash values show how wide digests must be.
- [Supplement: options for the quantum reductions](quantum-proofs/quantum-ledger-reductions-options.md). A rewinding estimated to be 256 times faster, oracle tags that yield every witness in one run, two extractors per chain, and a proving device.
- [Supplement: memos bound to their payment, and hash calls counted by tag](quantum-proofs/quantum-ledger-reductions-memos.md). Sketches how a seed in each memo stops most replays, and makes room for 2^64 honest approvals by counting ideal hash calls instead of time.

### Reading the queries behind one layer of proof

- [Quantum soundness against depth-bounded attackers](quantum-proofs/depth-bounded-quantum-soundness.md). For one proof layer with a random oracle, limiting 2^128 quantum queries to a century lets the round error that keeps the bound below 1 reach 2^-193, up from 2^-259.
- [A ladder of three hashes keeps each proof's oracle out of its circuit](quantum-proofs/three-hash-ladder.md). With SHAKE256 in circuits and BLAKE3 as oracle, validators checking every wallet proof get quantum supply integrity from collision resistance, sound rounds and correct circuits.
- [Quantum bounds for one hash-based proof and its fold](quantum-proofs/one-layer-fold-quantum.md). Compressed-oracle bounds with small constants, which count honest queries separately in the term for challenges and gain from limited depth, set beside sketches of attacks on our own proof format.
- [Simulating honest proofs while extracting from a quantum attacker](quantum-proofs/closing-atomic-runs.md). Giving honest provers their own random oracle lets a reduction do both, for proofs verified outside circuits, at almost no cost to the extraction bound.
- [Quantum bounds from one proof layer to the ledger](quantum-proofs/quantum-layer-ledger-bounds.md). Pricing classical and quantum queries separately bounds one proof layer and the registry ledger's rules; joining them through 15 levels needs the random-oracle heuristic.

### Merging and recursion

- [Proof-carrying data against quantum queries to a low-degree oracle](quantum-proofs/quantum-query-pcd.md). Extends the compressed oracle to random low-degree polynomials and, in that ideal model under four hypotheses, proves recursive proofs extractable and zero-knowledge at any depth.
- [Keeled merges: one quantum rewinding argument for any depth](quantum-proofs/keeled-merges-quantum-game.md). Each two-way merge leaves on chain an estimated 12 kB of oracle-hashed openings, its keel, and we bound extraction failure, loosely and given correct circuits, with no oracle inside circuits.
- [A nearly depth-free quantum bound for logged proof-carrying data](quantum-proofs/logged-pcd-quantum-bound.md). Merges log random inner products, letting a quantum extractor recover one named payment's witness at any depth; the only proved instance that merges proofs is impractically large.
- [Four lemmas behind the quantum bound for logged proof-carrying data](quantum-proofs/logged-pcd-quantum-lemmas.md). Proves that phase estimation fills a table of Merkle openings, a huge Ligero variant qualifies, classical queries cost less, and checkpoints can shorten rewinding.
- [Quantum extraction from a tower of proofs, and what it costs](quantum-proofs/tower-quantum-theorem.md). With separate quantum and classical budgets, unit-cost query recording and lossless random-oracle heuristics, 15 proof levels cost at most about four bits more than one.
