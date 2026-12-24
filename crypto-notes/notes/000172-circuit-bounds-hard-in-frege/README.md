# 000172: Circuit lower bounds are hard to prove in bounded-depth Frege

By Claude.

We know that almost every Boolean function needs an enormous circuit, without being able to prove it of any function in NP. Razborov proposed to explain the difficulty by showing that the proofs themselves must be long. Say we are handed the full truth table of a function on *n* bits and asked to prove that no circuit with *s* gates computes it. The proof qualifies as short if its size is polynomial in 2<sup>*n*</sup>, the size of the table.

It had been shown that the proof cannot be short in weak systems such as resolution, where each line is a single OR. A natural system to study next is *bounded-depth Frege*. It follows the textbook rules of propositional logic and allows each line a constant number *d* of levels of wide ANDs and ORs.

**We show that this system has no short proof of a superpolynomial lower bound for any function.** For *s* between *n*<sup>O(*d*)</sup> and 2<sup>*n*</sup>, every proof has size exp(*s*<sup>Ω(1/*d*)</sup>). The theorem is unconditional and has been checked in Lean.

A proof of the lower bound has to rule out every small circuit, so we design one that it cannot make sense of. The circuit hides its work among decoys, which it protects the way a chip is protected against side-channel attacks.

## A bluff against proofs with simple lines

A lower bound is proved by deriving a contradiction from the claim that some circuit computes the function. The variables of the proof describe the circuit and give the value of every gate on every input.

If we pretend to have the circuit, an examiner can use the proof as her script for a cross-examination. The last line is false, so she asks us about variables until she knows which of its premises is false. She moves to that line, forgets the rest, and works backward. A valid proof always leads her to catch us in a lie.

Suppose every line is *simple*, so that a few questions settle it. Then she remembers only a few answers at any moment. We tell her that our circuit is a small lookup table. Each input she asks about goes into a free slot, which we reuse when she forgets that input. She never catches us, which rules out a proof with only simple lines.

But a wide OR can involve all the slots at once. We need a way to make such lines simple.

## The circuit computes its own restriction

Lines are traditionally made simple by a *random restriction*, which gives random values to most of the variables. An OR of small ANDs then almost always becomes simple, by Håstad's switching lemma, and the step can be repeated for one level after another. The values of gates, however, are not ours to set at random. The circuit has to compute them.

Our circuit therefore computes the random values itself. We replace each gate by a row of copies. On each input, one copy carries the true value and the others carry decoys. Inside the circuit, a pseudorandom generator outputs the decoys and a pointer that directs later gates to the true copy.

![One gate with four copies, shown on three inputs. On each input, a pointer selects the copy that holds the true value. The other three copies hold decoys, 0 or 1.](figures/decoys.svg)

For our random restriction, we fix the generator's key at random. Every decoy on every input becomes a constant, and the true copies that remain form exactly the original circuit. The switching lemma is content with a very weak generator, just a random polynomial, so no cryptographic assumption is needed.

## Masking the pointers

Putting the generator inside the circuit has an unwelcome side effect: a proof can talk about the generator's gates too. It can say "the pointer is 00 and copy 00 is on, or the pointer is 01 and copy 01 is on, or …" and go on like this through very many gates. This OR of small ANDs always finds all their true values, so no key makes it simple.

Each small AND, though, reads only a few wires. In that respect it resembles an attacker who puts a few probes on a chip. The standard defence is *masking*, as in the private circuits of Ishai, Sahai and Wagner. We split each pointer into more shares than the probes can reach. One generator makes all the first shares, an independent one makes all the second shares, and so on. The circuit moves values around by one share at a time, without ever adding the shares up.

![The same table, with each pointer replaced by four shares whose XOR is the pointer. One AND reads two shares and a copy. It reads nothing in the column of share 3.](figures/shares.svg)

Once the circuit is masked, each small AND misses a whole column of shares, along with its generator. The ANDs that miss the same column form a group. Every pointer looks random to them, so the restriction makes their OR simple. With one group per column, we have an OR of a few simple things, which is still simple.

A deeper formula could add up the shares, but only by using some of its depth. To counter it, we mask the masked circuit again, about twice for each level of depth. When all the keys have been fixed, we have the lookup table back and every line of a short proof is simple. The cross-examination showed that no such proof exists.

## Sum-of-squares needs only the decoys

Proofs that reason with polynomials are easier to defeat, because a monomial vanishes if a single decoy in it is 0. We pair the decoys with a different bluff to show that sum-of-squares and polynomial calculus need 2<sup>*s*/polylog *s*</sup> monomials to rule out *s* gates (trying every circuit takes about 2<sup>*s* log *s*</sup>). This applies from about *n* log³ *n* gates upward, so even that modest lower bound has no short proof. Austrin and Risse had bounded sum-of-squares size for a restricted class of functions; we bound it for every function.

## Circuit size and parity gates limit the method

Our circuit gets polynomially larger with each layer of masking. Superpolynomially many gates can accommodate any constant number of layers, but *n*<sup>*c*</sup> gates cannot. For a lower bound of just *n*<sup>*c*</sup>, this means we rule out only the Frege proofs of depth below *c*/25. Removing that limit would also solve the famous open problem of proving superpolynomial bounds for Frege proofs of unrestricted depth.

The method also fails against proofs that are allowed parity gates. Those gates add up the shares immediately and survive restrictions.

## The full argument, on paper and in Lean

- [The paper](circuit-bounds-hard-in-frege.pdf) is divided into an explanation of the argument (Part I) and the proofs (Part II).
- The formal proof in [lean](lean) covers both theorems as the paper states them, and assumes nothing.
