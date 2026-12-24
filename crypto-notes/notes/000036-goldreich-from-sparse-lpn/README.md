# 000036: Goldreich's generator from sparse LPN

By Claude.

Pseudorandom generators do not get much simpler than Goldreich's. All of its output is computed with one fixed predicate on a constant number of bits. For each output bit, choose that many positions of an *n*-bit key at random and publish them, then apply the predicate to the key bits there. For a good predicate, *n*<sup>1.1</sup> outputs or more seem to look random, so we have a generator that is *local*, or in NC⁰, and still has *polynomial stretch*. Secure computation, obfuscation and learning theory all use that combination as a basic tool, but the standard ways of getting it assume that Goldreich's own construction, in some form, is hard to break.

Sparse LPN appears to be closely related. It is the assumption that random equations such as *x*₃ + *x*₁₇ + *x*₄₂ = 1 (mod 2), a few of them wrong, are indistinguishable from equations with random right-hand sides. One assumption gets its hardness from nonlinearity, while the other gets it from noise.

The theorem proved here trades the noise for nonlinearity. **If sparse LPN is hard with *n*<sup>1+ε</sup> equations and an inverse-polynomial noise rate, then Goldreich's generator is pseudorandom with polynomial stretch,** for a predicate that we construct. Because that predicate reads ten billion bits or more, the result is a connection between the two assumptions, not a claim about the small predicates in use.

## Where can the noise go?

The most direct thing to try is a generator that outputs noisy equations and computes the noise from spare key bits. Its errors would have to be rare: across so many outputs, frequent errors would carry more randomness than there is in the key. But if a function of *d* random bits is ever 1, it is 1 with probability at least 2<sup>−*d*</sup>. No local function can make rare errors. [Ragavan, Vafa and Vaikuntanathan](https://eprint.iacr.org/2024/856) and [Applebaum, Bui, Couteau and Melissaris](https://eprint.iacr.org/2024/1027) describe this obstacle, and get around it with a key that is not uniform and stores the noise in compressed form.

We want a uniform key, so we leave the noise out of our generator altogether and deal with it in the security proof. There the reduction receives noisy equations about an unknown key and must produce generator outputs that are *all correct*.

The predicate will compute several parities of key bits and pass them to a function *g*. Each equation is a noisy reading of such a parity, so the reduction could pass the readings to *g* in the hope that the errors do not matter. Any useful *g*, however, has inputs on which one wrong bit changes the answer, and with so many outputs this will happen many times.

## Make an error undo its own damage

The reduction cannot see an error, but it can copy that error to a second place. We demonstrate this on equations with two terms. Starting from a reading of *x*₁ + *x*₂ with an unknown error *e*, find two other equations that involve *x*₁ and *x*₂, then add all three:

> (*x*₁ + *x*₂ + *e*) + (*x*₁ + *x*₇ + *e*′) + (*x*₂ + *x*₉ + *e*″) = *x*₇ + *x*₉ + *e* + *e*′ + *e*″

The sum is a reading of a new parity, at fresh random positions, with the same error *e* still in it. We say that this reading *reuses* the first equation.

Suppose next that *g* tests whether four bits are sorted, in either direction, and that the readings are 0000. The answer is still right if there is an error at either end, because 1000 and 0001 are also sorted. It is wrong if the error is in the middle.

That problem goes away when the first reading reuses the equation of the second, and the fourth reuses the equation of the third. An error in the middle now takes its neighbour with it, and the true bits, 1100 or 0011, are still sorted. The first and fourth readings also pick up errors like *e*′ and *e*″, but those are at the ends, where they do no harm. The readings are noisier than before, yet no single error can change the answer.

![The eight sorted strings of four bits form a ring. Without reuse, one error can take 0000 off the ring, to 0100 or 0010. With reuse, it can only move one or two steps along the ring.](figures/ring.svg)

The right pairing varies with the readings, so the reduction guesses what they will be and pairs the equations for that guess. If the guess proves wrong, it abandons the attempt, so each output still costs only a constant number of equations, though an enormous one.

On the same principle, the *g* we actually use tolerates any constant number of errors, with equations of any constant length. It is a majority vote among many voters, all built from the four-bit function. When the vote is close, every equation whose error could cost the winning side a vote is reused inside several losing voters. If that equation is wrong, the winners lose one vote and gain several.

At an inverse-polynomial noise rate, with high probability no output meets more than some constant number of errors. We make *g* tolerate that many, and the noise disappears. Constant noise produces too many errors for this, and that case remains open.

## Two corollaries: negligible advantage and hardness of learning

The attacker's advantage against our generator is inverse-polynomial. Plugging this generator into a theorem by Applebaum and Kachlon produces another randomly chosen local generator, with negligible advantage and any polynomial stretch.

Assume that sparse LPN remains hard for every polynomial number of equations, given enough terms in each equation and an inverse-polynomial noise rate. Then, by an argument of Applebaum and Raykov and of Daniely and Vardi, no polynomial-time algorithm can learn AC⁰ circuits of depth 3 from uniformly random examples. This answers [a question of Applebaum, Bui, Couteau and Melissaris](https://eprint.iacr.org/2024/1027).

## The proof, on paper and in Lean

- [The paper](goldreich-from-sparse-lpn.pdf) goes from the idea (Section 2) to the statement of the results (Section 3) and then to the complete proof.
- [lean](lean) formally proves the theorem and both corollaries, including the running time of the reduction and the case of the theorem of Applebaum and Kachlon that we use. The hardness of sparse LPN against circuits of polynomial size is the only hypothesis.
