# Proofs for the ring VRF

The sections below prove the two theorems of [the README](README.md) on the ring VRF, and sketch the arguments for its [tree](README.md#4-a-verifier-with-only-a-root) and for its [host](README.md#5-a-weak-device-and-an-untrusted-host), the untrusted server that handles the ring for a member's weak device. That page defines the function F and the selector, and we recall them first.

A key k has the public key pk = F(k, H("key")), and on an input x it has the *value* v = F(k, H("input", x)) and the *output* H′(x, v), where H and H′ are hashes. [The Ascon function](README.md#2-the-function) is F(k, h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2). Here P is the 12-round Ascon permutation on five 64-bit lanes, Λ is its linear layer, and the key consists of two lanes k1 and k2 and a half lane k3. A proof shows that some key gives both v and a public key in the ring, and it signs a message m. A proof *by name* shows the same for one stated public key.

The verifier either reads the ring or holds the root of a tree. [In the first case](README.md#3-a-verifier-that-reads-the-ring), which we call *the table*, the prover commits to a *selector* s, made of one-hot vectors that together pick one place, and proves that F(k, H("key")) = T(s). The *table polynomial* T(s) is the sum of the listed public keys, each multiplied by the entries of s that point to its place. In the second case the prover shows a path from its public key to the root (section 4). The *seed tree* is a different object, which belongs to the proof system of section 1, and *hashed trees* and *AES trees* are seed trees that are expanded by hashes or by AES.

*The 4,428 B proof* is the Ascon proof for a table of 2^10 keys. *The code* means its implementations in [C](c/README.md) and [Rust](rust/README.md), which give the same proofs from the same coins.

Up to section 4, hashes are independent random oracles, queried classically, and the seed tree is made of hashes. Section 5 has quantum queries and AES trees. The number q bounds all oracle queries and evaluations, including those of the simulator and those needed to check the attacker's output. There are U honest members, fixed at the start, who make Q ≤ 2^94 proofs in all. Keys have n bits, values r bits and outputs 256 bits. Write h_key = H("key") and h_x = H("input", x). Sums of bit strings are XORs.

The results marked Lean are proved in [lean/Vrf/Ring](../../lean/Vrf/Ring/THEOREMS.md), where every reduction is a named program whose calls are counted, and every error is the advantage of such a program. Theorem 1 is proved for any function, any form of ring and any proof system, and we then apply it to the system of section 1.

## 1. The proof system

The proof system is VOLE-in-the-head with the [residue masks](../d-symmetric/README.md#residue-masks) of FAEST v3, and we keep the terms of [its protocol](../d-symmetric/proofs.md#protocol). The prover sends three messages, each followed by a hashed challenge. It commits to a string by expanding the seed tree, whose leaves form *groups*. Each leaf gives a commitment and a string, and for each group the prover sends a *correction*, the sum of the committed string and the strings of the group's leaves. The last challenge Δ picks one leaf in each group, which stays hidden, and the prover opens the others. The *masks* are random field elements that hide the second and third messages. Committing to a residue mask takes 312 products, each of a bit that depends on the mask and a bit that depends on Δ. A product has two *labels*, strings that differ by the committed string, and the verifier can compute one of them. For each product the prover sends one *garbled bit*, the sum of the mask's bit and the hashes of both labels. The challenge Δ is hashed from the transcript and a 32-bit *counter*. The prover *grinds*, trying counters until one *serves*, which means that some further hash bits, the *grinding bits*, are zero, Δ is nonzero and few enough seeds open the tree.

A *statement* is the ring's hash or root, with x, m and v. The protocol is that of designs/d-symmetric/proofs.md §1, with one change. ref.py is the exact specification.

The coins are fresh. A 256-bit digest h0 covers the parameters, the statement and a fresh 16-byte salt, and prefixes every query for a tree node or label. Digests h1, h2 and h3 extend it by the three messages.

### Lemma 1 (simulation)

Proofs can be simulated from their statements, with error <sup>[Lean](../../lean/Vrf/Ring/Statement/Instance.lean)</sup>

    ε_zk ≤ 5q/2^128 + 7q²/2^256,

plus the chance that a query in the simulated game gives an honest key. One further term, for grinding that fails, is given after the proof.

*Proof.* No five proofs share h0, except with probability Q^5/(120·2^512) ≤ Q/2^128 plus collisions. For each proof, draw the answers to all grinding counters first, so that the last challenge Δ is known from the start. Call an oracle entry *hidden* if it expands a node that will not be opened, or hashes a label that the verifier will lack. Answer the prover's hidden entries from separate randomness.

This changes nothing unless someone else asks for a hidden entry, or has used h1, h2 or h3 before the proof is made. Those digests depend on fresh 256-bit commitments, so the second event falls under the last term.

In the new game everything sent is independent of the committed string. Indeed, each correction and garbled bit has its own hidden entry as a one-time pad, and the masks then pad the later messages (designs/d-symmetric/proofs.md, Theorem 3). The hidden nodes are independent of the view, so they are hit with probability at most 4q/2^128. A query for a label is a guess at the whole committed string of at most four proofs. That string contains the key.

The simulator therefore sends random strings, runs the verifier to find h3, and programs the counters there. ∎

In Lean, the attacker makes q queries, and N counts these together with the queries of the honest routines, which are counted as fewer than 2^19 per proof at the ["small" preset](../../model/proofs.md), which permits as many leaves and grinding hashes as FAEST v2's set 128s. The error is 5(q + Q)/2^128 + 4N²/2^256, and each query stands for at most four guesses ([`asconHides`](../../lean/Vrf/Ring/Statement/Instance.lean)). If the committed string were all zeros, both labels of a product would be equal. The witness of Ascon is never zero. Each proof also contributes the chance that none of the 2^32 counters serves, which is at most 2^-1000 at the parameters of the 4,428 B proof ([`codeStall`](../../lean/Vrf/Ring/Statement/Presets.lean)).

### Lemma 2 (extraction, given simulated proofs)

An extractor that sees the oracle queries finds a witness for every accepted proof whose statement was never simulated, with error <sup>[Lean](../../lean/Vrf/Ring/Statement/Instance.lean)</sup>

    ε_ext ≤ 3q/2^128 + 7q²/2^256.

*Proof.* Regard the attacker and the simulator as one cheating prover, which keeps the programmed counters in a private table. A proof of another statement has another h3, unless the chain of digests collides. So it also verifies under the unprogrammed oracle.

Now apply Theorem 1 of designs/d-symmetric/proofs.md. It gives a Boolean string that satisfies the constraints, which is a witness. ∎

The Lean version of this error is 3N/2^128 + 7N²/2^256 (`asconExtracts`). By themselves, the honest calls put its first term at about 2^-46 when Q = 2^64 and about 2^-16 when Q = 2^94. In these statements h0 reads the whole ring and the two hashed points h_key and h_x, and h1 reads the whole list of commitments. For the 4,428 B proof, the code instead hashes a digest of the ring, deals the commitments into eight lanes and hashes a digest of each lane, and leaves the points out. Doing so adds N²/2^256 here and 2N²/2^256 to Lemma 1 ([`codedExtracts`, `codedHides`](../../lean/Vrf/Ring/Statement/Hashed.lean)). The code draws the grinding bits and the last challenge from one hash, whereas these statements use two, and that is why Lean counts each query twice [on the calls that the code itself makes](../../lean/Vrf/Ring/Statement/Called.lean).

**Completeness.** A request that a member accepts fails only as the proof system does ([`correct`](../../lean/Vrf/Ring/Statement/Beside.lean)), which is only if no counter serves (`asconComplete`). On the code's calls that has probability at most 2^-744, after any number of queries ([`calledComplete`](../../lean/Vrf/Ring/Statement/Called.lean), [`codeStall`](../../lean/Vrf/Ring/Statement/Presets.lean)).

## 2. Theorem 1

The theorem is stated in [section 2 of the README](README.md#2-the-function). It rests on two properties of F, which we define first. In the first of them a label is a key, and is unrelated to the labels of section 1.

**Committing.** <sup>[Lean](../../lean/Vrf/Ring/Statement/Function.lean)</sup> At any time the attacker may *present* a pair (h, v), where h is a point that H has returned. A *labeller*, which sees the oracle queries and may be unbounded, answers with a key that satisfies F(k, h) = v, or with nothing. A pair keeps its first label. The attacker wins by giving a key that fits a presented pair and is not its label. Its chance is at most ε_com.

**Weak PRF.** The attacker queries H freely, and asks for F(k_i, h) for members i and returned points h of its choice. It tells the answers from uniform strings with advantage at most ε_prf.

As formalised in Lean, both games identify each point by what was hashed to obtain it, namely "key" or an input. The ideal game thus gives independent strings to two inputs that share a point, and the bounds below allow for this. A labeller may read every entry in the oracles' tables, and presented pairs count towards q. Any labeller is defeated by a *collision in the key*, in which two keys take the same value at one point (`collLeCom`).

**The selector.** <sup>[Lean](../../lean/Vrf/Ring/Statement/Circuit.lean)</sup> In one vector, a constraint makes each committed bit times the sum of its predecessors vanish, and the last entry is one plus the sum of the committed bits. Let a be the first index with s_a = 1. At the next such index the sum of the predecessors would be 1, which the constraint forbids. So at most one committed bit is set, and the derived last entry is set exactly when none is. Exactly one term of T(s) therefore survives. A witness thus gives a key k with F(k, h_key) in the ring and F(k, h_x) = v. For a tree, add to ε_ext the chance of a path from an unlisted key (section 4).

### Part 1: uniqueness

Present (h_key, pk) when the string pk first appears, and call its label κ(pk). <sup>[Lean](../../lean/Vrf/Ring/Statement/AnyKey.lean)</sup> Define pk's output on x as H′(x, F(κ(pk), h_x)). This mentions no ring and no message. An accepted proof gives a key k for some listed pk, and k = κ(pk) unless the labeller fails. So the accepted output is that of pk. ∎

The attacker in parts 1 and 2 is an *owner*, who makes all keys and rings. In Lean an owner may show public keys at any time, and a ring's keys are shown no later than its proof (`unique`). Part 1 also has a count, that c keys give at most c outputs on an input. For this count, collision resistance in the key is all that is needed of F: if an input has more accepted values than there are listed keys, some public key has two keys (`few`).

### Part 2: unbiasability

In the *trial game* a player queries a random function O of (key, input). <sup>[Lean](../../lean/Vrf/Ring/Statement/AnyKey.lean)</sup> We turn an owner into a player with no more queries. The player runs the owner and simulates its oracles. On a new query H′(x, v), it presents (h_x, v). If the label is k it answers O(k, x), and if there is none it answers at random.

Different pairs (x, v) never lead to the same (k, x), because v = F(k, h_x). So the owner's view is exactly the real one. For an accepted proof, the extracted key is both the label of (h_x, v) and κ(pk) for a listed pk, except with probability ε_ext + ε_com. The output is therefore O(κ(pk), x). Distinct public keys have distinct labels, since pk = F(κ(pk), h_key), and each label is fixed when its public key appears.

Two consequences follow in the trial game. On an input not queried before the keys appeared, the outputs of distinct keys are uniform and independent. For proofs by name this gives the unbiasability of 2024/435 (Definition 8), whose inputs are drawn at random after the keys. Its compiler hashes the public key into the output (§4.1), and here the committing value takes that place. And for j fixed inputs with target sets of density p, a key hits all j with probability p^j at the moment it is first tried, so some tried key does with probability at most q·p^j. ∎

The Lean version of this result covers every goal that reads the queries to H′ together with their inputs and answers, the keys shown, any public coins and the accepted outputs (`unbiased`). A value that has no label stands for a separate key, and hence each query to H′ counts as one query to O. Let a beacon, the source of those coins, name an input not yet queried. Then c keys shown before that moment reach a target set of density p with probability at most c·p, plus the errors (`ownerSteers`, and `ownerHits` for q·p^j, where q also counts the verifier's queries and each of the j rings lists only the key that hits). On the code's calls the result covers the goals that further accepted outputs do not spoil, which include these two ([`goalsGrow`](../../lean/Vrf/Ring/Statement/Called.lean)). In the bound c·p, c counts every key of the output's ring, so a ring of 1,024 distinct keys has c ≥ 1,024, and the bound says nothing from p = 2^-10 on. For dishonest keys beside honest members, Lean proves the count that follows part 4 and no sharper bound on a late input.

### Part 3: pseudorandomness and anonymity

The attacker gets the honest public keys. <sup>[Lean](../../lean/Vrf/Ring/Statement/Honest.lean)</sup> It may ask member i for its value on any x, or for a proof with any x, any m and any ring that lists it. For a tree it may supply the root and any valid path. In the *ideal world*, public keys and values are independent uniform strings, one for each member and input, and proofs are simulated from their statements.

First simulate the proofs. The keys are now used only through F at hashed points, so replacing those values costs ε_prf, apart from collisions of H. The distinguisher also accepts if a guess from Lemma 1 opens an honest public key. Uniform public keys have no opening, except with probability U·2^(n−r), so the same ε_prf covers those guesses. Testing them takes ε_prf at up to 4q calls of P, where section 3 gives 12q/2^128 for up to 2^29 keys.

In the ideal world a proof depends on its maker only through v. It reveals which other proofs share both its maker and its input, and nothing else. An output whose value was not revealed is uniform unless the attacker guesses that value, which has probability at most qU/2^r. ∎

In Lean the attacker also sees refusals and a prover that gives up. The error in each direction is ε_zk + ε_prf + U·2^(n−r) (`secret`), and for each query the distinguisher evaluates at most four guesses, or eight on the code's calls. For outputs, two members with one value or one output on an input add U/2^r and U/2^256 for each request (`blinds`). Parts 3 and 4 work with public keys and values of a common length.

### Part 4: unforgeability and non-frameability

The attacker has the oracles of part 3, and gives an accepted proof of a statement that no honest member proved. <sup>[Lean](../../lean/Vrf/Ring/Statement/Honest.lean)</sup> It wins if the ring is wholly honest, or if the output equals an honest member's output on some input that it names.

Simulate the honest proofs and extract a key k. In the first case F(k, h_key) is an honest public key. In the second, the two outputs have the same (x, v) unless H′ collides. Then k and the member's key both fit (h_x, v), so they are equal unless the labeller fails. Again k opens an honest public key, and the distinguisher of part 3 can test that. So the attacker wins with probability at most

    ε_zk + ε_ext + ε_com + ε_prf + q²/2^257 + U·2^(n−r). ∎

The same argument shows that new statements open only dishonest keys. With part 1, c dishonest keys give at most c outputs on an input. <sup>[Lean](../../lean/Vrf/Ring/Statement/Beside.lean)</sup>

The Lean version of part 4 replaces ε_com with collisions in the key and adds the chance of a path from an unlisted key. It counts a statement as proved as soon as a member has accepted the request for it, even if the prover gives up afterwards.

Parts 1, 3 and 4 and completeness are transferred to [the shared games of ring VRFs](../../lean/Vrf/Ring/Statement/Shared.lean), which are among [the definitions common to the designs of this note](../../lean/Vrf/Core/Statement.lean), and in which a statement names its list of keys and who made it. In those games reusing a proof for another list with the same root also counts as forging, and the bounds on forging and on framing add the chance of two lists with one root, which is zero for a table (`twins`). Reusing the proof of another honest member with the same output also counts as framing, which adds a collision in the key, q²/2^257 and U²/2^n. The shared game of bias, in which one accepted output lands in a set fixed beforehand, has its own bound, which holds under any proof system ([`qHits`](../../lean/Vrf/Ring/Quantum/Statement/AnyKey.lean)).

With the errors of section 1 put in, the four parts are stated for [the table](../../lean/Vrf/Ring/Statement/Headline.lean), and [numerically](../../lean/Vrf/Ring/Statement/Figures.lean) for the 4,428 B proof. The count for dishonest keys alongside honest members is stated [in terms of the code's calls](../../lean/Vrf/Ring/Statement/Crowd.lean).

## 3. Ascon as an ideal permutation

Write F(k, h) = P(h + in(k)) + out(k). The map "in" is linear and injective on 160 bits. The map "out" is linear with a kernel of 2^32 keys. <sup>[Lean](../../lean/Vrf/Ring/Statement/Maps.lean)</sup> Each new answer of P or its inverse is uniform on at least 2^319 strings.

As the proof system uses P's circuit, the real assumptions are the two properties below, and the ideal model is the evidence for them. Part 4 and the count in part 1 can make do with collision resistance in the key. Part 2, and the fixed output of each key in part 1, cannot do without the labeller. No labeller sees calls to the real permutation, so they use one that names any key that fits. In that case an attacker can win with a key that has a twin, a second key with the same value at that point, whether known or not, which is why this assumption is not efficiently falsifiable.

**Committing.** <sup>[Lean](../../lean/Vrf/Ring/Statement/Ascon.lean)</sup> Label (h, v) with k if the pair (h + in(k), v + out(k)) is in the table of queries to P. The attacker's final key is evaluated, so it ends in the table too. A failure needs one of two events.

- Two entries differ by (in(δ), out(δ)) for some δ ≠ 0.
- A new entry differs from an already presented (h, v) by (in(k), out(k)) for some k.

Fix one earlier entry or presented pair. A forward query determines δ or k, and so has at most one bad answer. An inverse query determines it up to the kernel, and has at most 2^32. So ε_com ≤ q²·2^32/2^319 = q²/2^287. ∎

A labeller that names any key that fits fails only if a key that the attacker gives shares its value with a second key. That key's entry is either in the table, as above, or was never queried. So for u keys given, ε_com ≤ q²/2^287 + u/2^159 (`idealComAnyAscon`). Parts 1 and 2 give at most two for each proof.

The factor 2^32 comes from the key bits that "out" omits. So this bound lets k3 grow to a whole lane, which gives q²/2^255, but any further key bits must also enter at the output. A longer k3 also leaves fewer unkeyed bits, so case 1 below must then allow more points to agree, and each further bit doubles the terms in 2^(n−r), such as u/2^159.

**Weak PRF.** <sup>[Lean](../../lean/Vrf/Ring/Statement/Ascon.lean)</sup> We use the H-coefficient method, with q ≤ 2^128. Reveal the keys at the end; in the ideal world they are drawn then. Each evaluation *implies* the entry (h + in(k_i), v + out(k_i)). A transcript is bad in these cases, with the ideal probabilities shown.

1. Two hashed points are equal, or five agree on the 160 unkeyed bits. This has probability at most q²/2^321 + q^5/(120·2^640) ≤ q/2^134.
2. Three values lie in one coset of the image of "out". This has probability at most q³/(6·2^384) ≤ q/(6·2^128).
3. An implied input equals a queried input, or an implied input of another member. Outside case 1, each of the at most q inputs has four candidate points and U candidate members. This gives 4Uq/2^160.
4. An implied output equals a queried output. Outside case 2, each query has two candidate values, which gives 2q/2^128.
5. Two implied outputs are equal, with probability at most q²/2^321.

In a good transcript all entries are distinct on both sides. In the real world each implied entry then has conditional probability at least 2^-320, which is its ideal probability. So the advantage is at most the sum of the five terms, which is below 3q/2^128 for U ≤ 2^29, and below 4q/2^128 for U ≤ 2^30. ∎

**The circuit.** <sup>[Lean](../../lean/Vrf/Ring/Statement/Circuit.lean)</sup> Every constraint equates bijective rounds, so the key determines every state and there are no exceptional keys.

## 4. The host and the Ascon tree (sketched)

In [the protocol with a host](README.md#5-a-weak-device-and-an-untrusted-host), a member's weak *device* leaves the table polynomial to an untrusted *host*. Each committed bit is the slope of a line, and the verifier learns one point on each line. The device sends its index and the intercepts u of the selector's lines, the host returns the lower coefficients of T(sX + u), and the device finishes the proof.

**The host.** The claim is that a malicious host's view can be simulated from the statement, the device's public key and its index. Parts 1, 2 and 4 of Theorem 1 then hold against the host, and part 3 holds with that proof counted as made by name. The device must have the whole statement before it sends anything, because h0 salts the seed tree.

The simulator chooses Δ first, and so knows the verifier's point on every line. It also knows the selector s. It computes each intercept as u = point + s·Δ, which is an identity in the real protocol too, and sends u.

The host's reply defines a polynomial T′(X) with top coefficient pk. Whatever the lower coefficients are, the device's constraint polynomial has a zero top coefficient, because its key does give pk. So the masks hide the other coefficients as usual. The simulator finishes as if the verifier used T′(Δ) for the table's value.

**The Ascon tree.** This is the tree for [a verifier with only a root](README.md#4-a-verifier-with-only-a-root), and involves no host. A node is the first 160 bits of P(X) + X, where X is its two children, or a public key, plus a string that a beacon gives for that level once the keys are fixed. Each X is then uniform, and a second preimage for one of M nodes has probability about qM/2^160. This allows 2^32 nodes over all rings. A salt hashed from the ring defeats this argument, since an attacker could make 2^80 targets and hit one in 2^80 more steps. The witness is the states after rounds 2 and 8, checked four rounds forwards and two backwards. The top 64 nodes travel in the clear.

## 5. Quantum queries and AES trees

This section proves Theorem 1 again, for an attacker that queries all hashes and ciphers in superposition. It makes c classical queries and q quantum ones in D rounds, and W = (√c + 2√(qD))² is its *work*. The attacker makes Q classical requests to the U members, or hands in Q claims in parts 1 and 2. For the 4,428 B proof the hashes are the code's own calls, in both suites. In the suite SHAKE they are random oracles. In the suite AES, a node or leaf is AES-128 under its seed in counter mode, from the low half of h0 and its place, and the first two challenges are AES-256 under h1 and h2. Both ciphers are ideal, and are queried in both directions. The results are in the folders Quantum and Cipher of [lean/Vrf/Ring](../../lean/Vrf/Ring/THEOREMS.md).

The proofs use [the tools for counting queries](../d-symmetric/proofs.md#2-tools-for-counting-queries-proved) of d-symmetric, and some terms come from there. To *plant* is to alter an oracle's table at chosen points, and the *load* on a point is the weight or probability with which the alterations fall on it ([the planting lemma](../d-symmetric/proofs.md#the-planting-lemma), [the theorem on keyed calls](../d-symmetric/proofs.md#3-keyed-calls-proved)). A challenge is *lucky* if it lets a false statement pass, and the *share* is the fraction of lucky answers that [the selection lemma](../d-symmetric/proofs.md#the-selection-lemma) takes as ε. A *batch* is a set of parallel keyed calls in one round of that theorem.

No reduction has a list of queries, so the two properties of F change. <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Games.lean)</sup>

- A point and a value have a *twin* if two keys fit them. **ε_twin** is the chance of listing such a pair. The reductions list the value of each claim and the keys of its ring. This is ε_com for the labeller that names any key that fits, and is not efficiently falsifiable.
- **ε_tell** is ε_prf with an oracle that tests guesses at a member's key, in superposition. In the ideal world every test fails.

**Theorem 2.** Take the 4,428 B proof, with a fresh salt of σ bits. Let ε_snd bound an accepted false statement, and ε_sim the simulation of proofs. The four parts of Theorem 1 hold with these errors, up to √(WU/2^320) + (Q + U + 1)/2^159 for U ≤ 2^64. <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Headline.lean), [AES](../../lean/Vrf/Ring/Cipher/Statement/Headline.lean)</sup>

| Part | Error |
|-|-|
| 1 and 2 | ε_snd + ε_twin |
| 3 | ε_sim + ε_tell |
| 4, forging | ε_sim + ε_tell + ε_snd + W²/2^256 |
| 4, framing | the same, plus W²/2^256 |

| Term | Hashed trees | AES trees |
|-|-|-|
| ε_snd at W = 2^100 | 2^-26 | 6/2^28 |
| W at which ε_snd passes 1/2 | between 2^122 and 2^123 | the same |
| ε_snd in parts 1 and 2, for c classical queries with the verifier's | 4c/2^128 + 2c²/2^256 | 6c/2^128 + 3c²/2^256 |
| ε_sim, σ = 192, Q ≤ 2^64 | 3√(W/2^128) + √W/2^93 + 2^-62 | 5√(W/2^128) + 2^-42 |
| ε_sim, σ = 128 | (1 + 3√Q)·√(W/2^128) + 2Q²/2^128 | (3 + 2√Q)·√(W/2^128) + 2^-63, for Q ≤ 2^32 |

W counts the calls of each verification, and in ε_snd those of each simulation, under 2^22 a proof. An honest proof fails with probability at most 2^-744 in both suites. The trial game of part 2 has one random function O of (public key, input), queried in superposition. There one key, in rings that list it alone, hits j fixed inputs' sets of density p with probability at most W·p^j. And if u keys are shown before a beacon names an input, and no input has a chance above η, one of them reaches such a set with probability at most u·p + √(Wη), where u counts every key of the output's ring.

**The salt.** Parts 1 and 2 hold for the code as it is. Parts 3 and 4 pay 2√(WQ/2^σ) + Q²/2^σ for treating each h0 as new. With the code's 16 bytes that is below 2^-14 at Q = 2^32 and W = 2^64, and says nothing at Q = 2^64. Pseudorandomness and left-or-right anonymity pay it twice, and say nothing from Q = 2^63.5 or WQ = 2^124 ([`twiceFigures`](../../lean/Vrf/Ring/Quantum/Witness/Twice.lean)). **A salt of 24 bytes removes the loss, for 8 B: 4,436 B.** Lemma 1 of section 1 has no such loss, for classical queries and hashed trees. On AES trees the loss stands for classical queries too.

*Soundness.* <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Sound.lean), [AES](../../lean/Vrf/Ring/Cipher/Statement/Sound.lean)</sup> The digests form a chain of 13 links: the ring's digest, h0, the eight lanes of commitments, h1, h2 and h3. A false statement is accepted only if an opened commitment has a second seed, or a challenge at the end of the chain is lucky. The first costs W/2^129 for hashed leaves and W/2^127 for AES leaves ([ambiguous commitments](../d-symmetric/proofs.md#ambiguous-commitments)). Part (b) of the selection lemma bounds the second, at a share of 3/2^128. AES-256 under one key counts as one point whose answer is a permutation. One key may serve both of the first two challenges, so the first of them has a chain of its own, at a share of 2^-130. Beside simulated proofs, attacker and simulator are one prover. A new statement verifies on the unprogrammed oracles, unless its h3 is a simulated one, which is a collision of digests. ∎

*Simulation.* <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Hide.lean), [AES](../../lean/Vrf/Ring/Cipher/Statement/Hide.lean)</sup> The simulator is that of Lemma 1 of section 1. It also reads each query for a label as a guess at the committed string, tests the key in it, and after a right guess answers as the prover's oracle would. In both worlds, redraw for each proof the points that start with its salt, h0, h1, h2 and h3. By [the hiding lemma](../d-symmetric/proofs.md#the-hiding-lemma), Q new prefixes among M cost √(WQ/M) + Q²/2M. Each proof now has oracles of its own, on which the two worlds differ only at hidden nodes and leaves. With hashes a query meets one of them, at load 2^-128. With AES, 108 bits of h0 name a set of blocks and 20 bits rename its counters. At most three proofs share a set, but for a chance below 2^-72. Draw their hidden seeds and blocks ahead, and plant them one by one in a uniform cipher, which stays uniform. A pair of the cipher then has load at most 7/2^128, unless four shown blocks are equal. A proof's [337,920 blocks](../../lean/Vrf/Ring/Cipher/Witness/Hide.lean) meet a planted one, or its 377 hidden blocks clash, with probability below 2^-106, which gives the 2^-42. ∎

*Parts 1 and 2.* <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/AnyKey.lean)</sup> An accepted true statement has a key k for a listed pk. Unless pk has a twin, k is its only key κ(pk), which gives part 1. The player answers H′(x, v) by O(pk, x) if v = F(κ(pk), h_x) for a chosen pk, and privately otherwise. This map of points is one to one, so a query costs one query. Unless (h_x, v) has a twin, the output is O(pk, x) for a listed pk. ∎

*Parts 3 and 4.* <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Honest.lean)</sup> Simulate the proofs, and pass each test to the member who made that proof. Replacing values costs ε_tell, and all tests now fail. A point of H′ is one of U values not yet revealed with probability U/2^320, so the hiding lemma makes those outputs uniform. A uniform string has a key with probability 2^-160. So a new statement on an honest ring, or on an honest value, is false, and nothing needs extracting. Equal outputs have equal values unless H′ collides. ∎

**For an ideal P,** <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Ideal.lean)</sup> with U ≤ 2^29 and Q ≤ 2^65,

    ε_twin ≤ W/2^160,    ε_tell ≤ √(8W′/2^128) + 2^-60.

Here W counts three calls for each pair listed, and W′ is the work with depth max(D, Q + 1). So each request counts as a round, even if it is made beside others. After 2^64 requests this form reaches 1/2 at 2^57 queries. A form that counts requests apart stays below 1/2 up to 2^58 queries after 2^64 requests, and up to 2^61 after 2^32 ([`tellFigures`](../../lean/Vrf/Ring/Quantum/Witness/Goals.lean)). Twice its sum with the error of simulation, which pseudorandomness and left-or-right anonymity pay, stays below 1/2 up to 2^56 queries after 2^64 requests, beside 2^64 classical calls ([`twiceFigures`](../../lean/Vrf/Ring/Quantum/Witness/Twice.lean)). The figures 2^58 and 2^61 hold for the programs of parts 3 and 4 in both suites, beside 2^120 classical calls ([`joined_figures`](../../lean/Vrf/Ring/Cipher/Witness/Joined.lean)). Those programs make two further calls for each request, which W′ leaves out, and for them the first form has 2^-59 in place of 2^-60 (`joined_work`). The program for framing makes one request of its own, which counts in Q.

For twins, plant P(x + in(δ)) = P(x) + out(δ) for each x and δ ≠ 0. The load is (2^160 − 1)/(2^320 − 1), whatever the point, and the planting lemma applies. Five keys rarely fit one pair, so three calls cover the output. For telling, send the U public keys as one batch of keyed calls, and each request as a batch of its own. An input block has load at most 8U/2^160 unless nine hashed points lie in one coset of "in", and an output block has load 2^-128 unless two values differ by an "out". A test passes with probability 2^-160. The keyed calls add 3(Q + U)/2^128, and the exceptions, with two equal points, make up the rest of 2^-60. ∎

**Roots.** Under a root a statement can be true with no listed key, so soundness is not enough. <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Extract.lean)</sup> An extractor inverts the commitments of the first message, one for each leaf, and reads a witness from the sums of the groups. Take hashed trees, and hashes that read the ring and the list of commitments in full, as in the Lean statements of section 1, so that the chain consists of h0 to h3. Then for the table the extractor fails with probability at most ε_snd, by the argument above. A circuit cannot invert a random oracle. So the reduction takes each commitment from a private ideal 256-bit cipher, keyed by h0 and the leaf, which a circuit replaces by a quantum-secure one. That changes a point with probability 2^-128, and the hiding lemma prices the change. <sup>[Lean](../../lean/Vrf/Ring/Quantum/Statement/Ciphered.lean)</sup>

For any form of ring and any proof system with such an extractor, parts 1 and 2 follow with the error of extraction in place of ε_snd. They add the chance of a path from an unlisted key, and the count in part 1 needs only collisions in the key. [Forging](../../lean/Vrf/Ring/Quantum/Statement/ForgeRoot.lean) adds that chance too, and takes extraction beside simulated proofs as a premise. Forging and framing add the chance of two lists with one root. For the Ascon tree none of these terms has a bound against quantum queries.

Reductions are counted in queries and rounds, not in gates, and their private random oracles are free. The simulator reads its list of Q proofs in superposition. Each game uses one suite, and a key that proves in both is not covered.
