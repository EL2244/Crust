# When an honest run of a recursive step satisfies its circuit

This page continues [the analysis of what one recursive step hides](proof-cycle-node-hiding.md), our *main page*, whose notation and numbered results we use. [The recursive design](../systems/recursive-design.md) checks payments inside hash-based proofs that anyone can merge. A *step* verifies earlier proofs, its *children*, by running a program that writes the witness into a table. The hiding theorems assume that if the program's assertions pass, then the table satisfies the circuit. This is the first half of assumption (C), one of the main page's three assumptions that the circuits and provers are built as described.

It looks like a matter of completeness, but privacy depends on it. Suppose that a child passes the ordinary verifier, Check, and yet breaks a constraint of the circuit that verifies it. Its maker can hand it out among good ones and watch for a step that fails. The failure shows which child was used.

In our design one program makes both the circuit and the table, and it touches them only through a few gadgets. Lemma S1 reduces the first half of (C) to a description of how the table is filled and four facts about the code. We then test these facts and the main page's claims on [our prototype](../../code/shared/recursive-proof/) of the design's 81 kB variant, and sketch a way to tie the simulator's witness to the statement that it proves.

## 1. From values to constraints

The program runs in three modes. Consider what each does with a product of two quantities. Check just multiplies their values. The prover multiplies them too, and writes the result into fresh words of the table. Setup, which writes the circuit, keeps for each quantity a linear combination of the table's words. It emits the constraint that the product of the two combinations equals the element in those fresh words.

So a *wire* has a *value* and a *form*, which is that linear combination. If the forms of the two inputs evaluate on the table to their values, then the new constraint holds, and the output's form evaluates to its value in turn. We want to carry this invariant through the whole program.

Values and coefficients lie in the 192-bit field $F$, and a *word wire* has both in the subfield $K$ of 64-bit words. The form of a constant is a multiple of the first public word, which is 1. Only a word wire may be *tied* to a place in the table, which copies its value there and constrains the two to be equal.

### Blocks and the filler

Hashing and integer addition work differently. Each block of the table holds one BLAKE3 call and one 64-bit adder, under fixed *bit constraints*. It also holds an extra digest, *cur*, and some control bits. These can *select* pieces of the call's input, or the upper half of its output, which must then match cur. The adder's *carry word* has the carry-out in bit 0 and the carry-in in bit 1. This is the *narrow* block of Section 2 of [the proof's format](../recursion/self-verifying-proof-format.md), which all the masked circuits use.

The program writes the inputs and the output of each call, and all the words of each adder that it uses. A call or an addition may be *precomputed*, in which case the program copies its words from elsewhere and tests them. Other values, such as our product, go in *spare words*. These are cur in calls whose select bits are the constant 0, the inputs of unused adders, and the words above 192, which no bit constraint reads.

When the program has ended, a *filler* recomputes the derived words of each block in use: the call's internal words and output, and the adder's carries and AND. Later blocks stay zero.

### Four facts about the code

The invariant could fail if the prover wrote somewhere other than setup expected, if a value were computed differently from its form, or if the filler changed a word that a wire relies on.

- **(G1) The layout is fixed.** Let each child's accumulator, its deferred claim about the matrices, have the length that its slot expects. Then the gadget calls, the places written, the constants and the order of the constraints depend only on which of the design's 16 circuits is being run (the twelve masked ones, `seal`, and the three unmasked ones that merge many proofs), and no place is written twice.
- **(G2) Shortcuts are exact.** Three shortcuts on values agree with their forms. They compute a point from the bits of its index, the 64 sums of $2^n$-th powers in round L3, and hash outputs ahead of their calls.
- **(G3) The filler is correct.** A zero block meets all the bit constraints. So does a filled one, if cur matches what the control bits select. If no assertion fails, the filler changes no word that the program wrote, except that it clears bits 2 to 63 of precomputed carry words.
- **(G4) Bits are bits.** A *sum of bits* reads only bit 0 of each wire's value. Its inputs, and all carry-ins, have value 0 or 1. If no assertion fails, each precomputed carry word that a constraint reads is below 4, so that clearing its upper bits changes nothing.

**Lemma S1 (from values to constraints).** Assume (G1) to (G4), and that the gadgets, the filler and the spare words are as this section describes. Let each child's accumulator have the length that its slot expects. If the program ends and no assertion fails on values, then the filled table satisfies the circuit.

*Proof.* By (G1), setup and the prover make the same gadget calls on the same places. We show by induction on the calls that the value of each wire read equals its form on the filled table, and that the constraints emitted so far hold. These are all the gadgets.

| Gadget | Constraints | Why the induction continues |
|-|-|-|
| Fresh word or element, constant, sum, scaling, packing of three word wires, and unpacking | None | These are linear. Unpacking splits each coefficient of a form into its three words, which is exact because the table's words lie in $K$. Sums of bits use (G4), and shortcuts (G2) |
| Product, or sum of up to 8 products | One | The output is fresh, and is given that value |
| Asserted product, sum, zero or quotient; equality of words, three at once | The equation asserted | It was tested on the values, which equal the forms |
| Bit from a Boolean | $b^2=b$ | The value is 0 or 1 |
| Hash call | Ties on the inputs; bit constraints | The values are copied, and the flags and selected pieces are tested. By (G3) the filler keeps the output that the program wrote |
| Hash call with a 64-byte output | The same | cur is computed as the upper half of the output; (G3) |
| Addition | Ties on the inputs; the carry is a bit; bit constraints | (G3) and (G4) |
| Precomputed call or addition | Bit constraints | The outputs, selected pieces, carries, AND and carry-out are tested; (G3) and (G4) |
| Public word | A tie | The value is copied |

Blocks that hold spare words are covered by (G3), since a spare cur is never selected. Three constraints over $K$ may be stored as one over $F$, with the weights $1,\mathsf{y},\mathsf{y}^2$, and a weighted sum of true equations is true. Unused rows of the matrices $M_s$ are zero. Where the constraints of several slots are stored once and shifted, setup asserts that they are equal. ∎

If a child passes Check and has an id that its slot allows, it has the right length, since Check tests the length and all the ids of a slot share it. The prototype also tests the id and the length before the program starts. Most of the program verifies the children and *folds* their deferred claims into one. For all its size, that code enters only through (G1), (G2) and (G4). The layout needs testing because the three modes do differ in places, such as the fast paths that write words.

The twelve masked circuits and `seal` are narrow. The three unmasked circuits that merge many proofs have a different, *wide* block, without an adder, and the lemma does not cover them. In the hiding theorems they bear only on $P_b$, the probability that an inner step fails, which a child's maker could raise through a gap in one of them.

[The Lean development](../../lean/zero-knowledge/proof-cycle-node-hiding) proves the lemma (`gadget_sat_case`) for a fixed sequence of abstract gadgets, among which unpacking has no counterpart, and derives the first half of (C) from it (`gadget_sat_constraint`). Our description becomes four more hypotheses there: ties copy word wires, in each block in use for which the program makes no call, cur matches what the control bits select, the filler leaves unused places alone, and the public words are written. A toy program without hash calls or bit constraints meets these hypotheses (`gadget_sat_instance`). For the masked circuits, hash calls included, [a check of the circuit files](../../lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/) gives the conclusion directly, for a program that is read off the files, with the Check and the apps of [the soundness theorems](../../lean/systems/recursive-machine-checks/). That the prover's code fills the same table is tested, outside the fold and the header, on one step of each masked circuit. If the check accepts the files, a valid input gives a table that meets the constraints outside the fold and the header, with true claims (`file_input`), and such a table extends to a satisfying table for all draws (`file_sat`). Given the draws, the fold's true messages and value, and one word that the circuit leaves open, the extension is unique (`file_unique`). We run the check as compiled code, so what these three theorems say of our files trusts Lean's compiler and the programs that read the files.

### The frame, the app and the prover's test

In the prototype, the gadgets are in [one file](../../code/shared/recursive-proof/prover/src/cx.rs). The program written with them is the *frame*: parts 1 to 3 of a step, and the trapdoor branch. This is all the code that reads a child's proof or a fold draw. That its gadgets, filler and spare words are as we have described rests on reading them, and Section 3 tests (G1) to (G4). The app is compiled from a list of operations, and its words are filled by evaluating that list. So we use Lemma S1 for the constraints and blocks of the frame, and treat those of the app separately.

After filling, and before it commits, the prover tests its table. It evaluates all the rows of the $M_s$, which have 0.19 to 0.53 million entries in a masked circuit, and tests that cur matches what the control bits select. By (G3), a table that passes satisfies the circuit. So a gap in Lemma S1's other hypotheses gives a refusal whatever the hash, and never a proof made from an unsatisfying table.

For the app, we take this test as its assertions: an input is valid only if the app's rows hold and cur matches in the app's blocks. These conditions read no word that depends on a draw. Section 3 tests this in the masked circuits with slots, and the others have no fold draws. So validity is a property of the input, and (C) asks nothing more of the app. That the apps accept honest wallets' data is a separate hypothesis, which Theorem 13 states. Like children, data from others have to be tested on receipt, or a refusal can show that they were used. The circuits are sure to accept a valid signature only if its digests lie in a *window*, and a co-signer can find a valid digest outside it in under $2^{12.5}$ hash calls on average. Rule U1 of [the study of when honest provers fail](../systems/honest-prover-completeness.md) tests for that.

For the frame, a refusal is the leak that we began with, and Lemma S1 is what excludes it. If there were a gap in the part that verifies the children, the refusal could be removed too. Admit a child only after running that part with its constraints, as in Section 5 of [unlinkable re-proofs](unlinkable-reproofs.md).

## 2. The other assumptions, and a signed branch

**The second half of (C)** says that the fast routines compute what Sections 3 and 5 of the main page specify. With the real hash, we expect a wrong claim or message to fail the prover's final check of its own proof, though that refusal is itself a leak. A message that is accepted and yet unmasked would go unnoticed by that check. The first test below looks for one.

**Assumption (S)** says, in part, that the prover's random draws reach only the fold and the public input, where every assertion but the fold's final check merely defines a value. In [the frame](../../code/shared/recursive-proof/prover/src/node.rs), the draws enter the hashes and sums that commit to the fold's pads, the fold's transcript and products, the header and four public words. For each narrow child, 64 more constraints define Lagrange coefficients by $L_i(z)(z+\omega(i))=\sigma_6(z)$. These read no draw, and they can always be solved, because [the verifier](../../code/shared/recursive-proof/prover/src/verify.rs) asserts that $\sigma_6(z)$ has an inverse, and so Check refuses $\sigma_6(z)=0$.

### Sketch of a signed branch

The main page's simulators use a *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). A branch in the masked circuits accepts any statement, or *root*, from a prover who knows a preimage $td$ of a public constant $\tau$ under a hash $\mathsf{F}$. Nobody generates that secret, and whoever found one could forge proofs. A security reduction *plants* the constant, by choosing $td$ and setting $\tau=\mathsf{F}(td)$.

But $td$ is tied to no root. A table extracted from an attacker's proof may simply hold $td$, which the reduction already knows. The remedy is to put a signature in the simulator's witness, following [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) and [Kosba et al.](https://eprint.iacr.org/2015/1093) Soundness beside many simulated proofs goes back to De Santis et al. (CRYPTO 2001). [Garman, Green and Miers](https://eprint.iacr.org/2016/061) credit the signature branch to Groth (ASIACRYPT 2006), and put a MAC in its place in a SNARK for anonymous payments.

Keep the branch only in `null`, a circuit that already checks signatures. Let it also demand a signature on the root under the key $\tau'+\mathsf{F}'(td)$, where $\tau'$ is a second constant and $\mathsf{F}'$ is the next 32 bytes of the output of $\mathsf{F}$. That is one more output block of BLAKE3, so we estimate one more hash call, and one more table block. The reduction plants $\tau'=\mathsf{F}'(td)+\mathsf{vk}$, for a verification key $\mathsf{vk}$ of its own. That only shifts a pseudorandom string, so the constants still look uniform if all 96 bytes are pseudorandom together.

The simulator Sim′, which takes the branch only in `null`, still serves if it can sign under $\mathsf{vk}$, and a failure to sign joins its inner failures. No honest steps lead from `null` to `pay`, `val` or the four circuits of a cache (`hs`, `hv`, `up` and `bd`), so these [keep only witness indistinguishability](../recursion/proof-cycle-twins-census.md).

Now a table that takes the branch on a root that the reduction never signed holds a forgery, a second preimage of $\tau$, or a collision of the hash that joins the signature check to the rest of `null`. To use that, we must assume an extractor for our proofs that works at planted constants, beside a signing oracle and without the signing key. [The design's Assumption (E)](../systems/recursive-design-end-to-end.md) is taken at the hashed or at a uniform $\tau$, and pseudorandomness does not carry it over to a planted one, since the simulator uses $td$. Theorem 5 of [the page on twins](../recursion/proof-cycle-twins.md) carries out the argument for non-succinct versions of our proofs, with a classical random oracle.

## 3. Tests

[The tests](../../code/zero-knowledge/proof-cycle-node-hiding/prototype/) run on the sixteen circuits, with inputs taken from the steps of a test chain. A hook in the transcript lets a test choose the challenges, for the prover and the verifier alike, and send the prover on past its stops. The prototype's AVX-512 and AVX2 builds write the same four outputs, which include a digest of one object of each circuit.

### Steering the view to a random target

Theorem 6 says that at good challenges 50,727 words of the verifier's view are uniform, and its proof names five sets of masks that move them in turn. So we fix the challenges, draw a uniform target for those words, solve for the masks that should produce it, and run the prover on them. A word that the code had left unmasked would almost surely miss its target. We compare 3,111 of the words one by one, and the 47,616 words of $f_1$ through the tail's first Merkle root.

No word missed in 240 runs, 20 for each of the twelve masked circuits, and the proofs were accepted ([output](../../code/zero-knowledge/proof-cycle-node-hiding/prototype/view.out)). Each run has challenges of its own. In most runs many of them are corner values that pass the tests: 0, 1, one of the 64 points, or another element of $K$. As controls, runs that left out one set of masks missed their targets, and a proof forced from an invalid table was refused.

Two things lie outside this test. That the tail's other messages depend only on $f_1$, its weights and the challenges rests on reading [the prover](../../code/shared/recursive-proof/prover/src/prove.rs). Its tail gets these and the transcript, and only passes on the table's opened columns and their Merkle paths. And since the test supplies the masks, it does not reach the code that expands them from a seed.

At 514 further sets of challenges, the prover stopped exactly where Section 3 of the main page says, and every proof that it finished was accepted. The stops T3 and T4 are needed. Past them the proofs are still accepted, and at $\lambda_1=0$, $\lambda_2=0$ and $\lambda_3=0$ the witness alone fixes 18, 192 and 46,848 words of the view. With $\vartheta$ in $K$ no single word is fixed. But $f[p]$ then lies in $K$, so the witness fixes two of the three words of each sum $f_1[p]+\lambda_3R_i$, for $p=128+i$.

### The circuits and the code

The results are in [one output](../../code/zero-knowledge/proof-cycle-node-hiding/prototype/tables.out). Constraints are evaluated from the matrices, without the prover's fast routines.

| Assumption | Test | Result |
|-|-|-|
| (Z), that no constraint reads the masks in blocks 0 to 63 | Scan the matrices | The lowest block that a masked circuit reads is 64 |
| (S) | Fill one input under 12 fold draws, corner values among them, in the 8 masked circuits with slots | No constraint fails. Only constraints of the frame read a word that changes |
| (S) | Replace the fold's messages and value by random ones | Exactly one constraint fails |
| (C) | 266 tables of all 16 circuits, from the chain's steps | No constraint fails |
| (C) | 301 children that Check accepts, made at corner challenges, 187 of them past a stop; 899 runs on these of the frames of the 9 narrow circuits with slots, laid out with the challenges as free words, with corner values in the fold | No assertion or constraint fails |
| The prover's test | 480 tables with one bit changed, and 258 from changed data that pass the app's evaluation | It refuses just those that fail a constraint, 263 and 14 |
| (G1), (G2) | The frame in setup, which takes no shortcut, against the frame in the prover: 789 pairs over all 16 circuits, on real, changed and junk children with accumulators of the right length | Equal matrices and tables. No place is written twice by the frame, or shared with the app |
| (G3) | The filler on 12,800 random blocks of each kind | All bit constraints hold, and the outputs are right. With one derived bit changed, all fail |
| (G3), (G4) | Compare the chain's tables before and after filling | No word that a constraint reads changes, and all carry words read are below 4 |

### Seeds and the trapdoor branch

[Replaying a step](../../code/zero-knowledge/proof-cycle-node-hiding/prototype/seeds.out) of each circuit gives the repeats that Theorem 11 predicts. If all the strings repeat, so does the object. If only $os_2$ is new, only the accumulator repeats. If $os_1$, $hw$, the digest of the code or a child is new, nothing repeats in a masked step, except the constant accumulator of a circuit without slots. Unmasked steps, which here end at their first attempt, ignore the strings. In the masked circuits the program writes no word below 166 of any block, and junk in the words below 160 does not change the proof, so the outer words determine the table outside the zone.

The same program runs the fault of Section 10 of the main page. It proves one table twice with the same masks, changing one bit of one salt. Both proofs are accepted. The sum of their messages in round N1 is free of pads, and all 189 words of it are predicted from the right table.

For Theorem 12, [we lay the circuits out again](../../code/zero-knowledge/proof-cycle-node-hiding/prototype/branch.out) around a planted $\tau$. Sim's objects pass Check on random roots for all twelve masked circuits, and honest steps accept them as children. The four public bases work, and a wrong trapdoor is refused. Tables that take the branch hit their targets in 60 of 60 steering runs.

### Exact distributions at toy size

[One program](../../code/zero-knowledge/proof-cycle-node-hiding/masked_view.cc), written from Section 3 of the main page, runs the masked proof over $`\mathbb{F}_{256}`$. After a change of variables the view is affine in the mask bits, so its distribution is uniform on an affine space, which linear algebra finds.

At each of 84 good sets of challenges, two satisfying tables give the same space, of the dimension 4,520 that Theorem 6 predicts. The spaces differ when two elements share a pad, when one of $\lambda_1,\lambda_2,\lambda_3$ is zero, or when a table is invalid. Corner cases are worth trying: without its counterpart of the masks at position 96, the toy still hides at the random challenges that we drew, but leaks when $\varsigma=\varsigma'=0$.

[A second program](../../code/zero-knowledge/proof-cycle-node-hiding/span_and_pads.py) checks scaled versions of Lemmas 4 and 8 in small fields, the latter for all triples from three, four and three choices of its hash functions. The bounds hold. That of Lemma 8(b) fails if the matrix $T^{\circ}$ that mixes in the salt is zero, or if the hash may read it.
