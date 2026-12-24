# 000073: Public-key encryption if DNF is hard to learn

By Claude.

A *DNF formula* is an OR of ANDs, such as

> (*x*<sub>1</sub> AND *x*<sub>4</sub>) OR (*x*<sub>2</sub> AND NOT *x*<sub>3</sub> AND *x*<sub>7</sub>) OR (*x*<sub>5</sub> AND NOT *x*<sub>1</sub>).

Each bracket is called a *term*. Someone has a secret formula with *N* terms in *N* variables. From seeing its values at uniformly random inputs, can you learn to predict its value at a new one?

This question, which originated with Valiant in 1984, is among the best-known problems of learning theory. Terms with many more than log *N* variables are true so rarely that a learner can ignore them and try all the shorter ones, in time about *N*<sup>log *N*</sup>. That exponent has not been improved by more than a constant factor.

**Our theorem is that public-key encryption exists unless the exponent can be cut to (log *N*)<sup>0.01</sup>.** You can replace 0.01 with any positive number.

It has long been known that cryptography makes learning hard. The converse is more difficult because hardness of learning is such a weak guarantee. It means only that every fast learner fails on some formula. We may be unable to find that formula, and it does not have a trapdoor.

## An OR where we need an XOR

If learning is hard, then some way of drawing a formula and its inputs makes the values look like coin tosses to every efficient observer. Two standard arguments, boosting and the minimax theorem, show that this way exists, without identifying it.

The public-key scheme in our note [Three XORs](../000018-pke-from-three-xors/README.md) can make do with mere existence, because its users do not touch the hard problem. They compute with random codewords. The hard problem is confined to the security proof, which mainly needs a long sequence of bits that look random but are actually an *XOR* of short terms.

The values of our formula look random, but they are an *OR* of terms. We could rewrite *a* OR *b* as *a* XOR *b* XOR (*a* AND *b*), except that *N* terms would expand to about 2<sup>*N*</sup> and the scheme would have to grow to fit them all.

## One term is a secret key

Our answer is to drop every term but one. The formula is true on around half of the inputs that are drawn, so some short term must be true on about one input in 2*N*, or more. That rate is low, but on those inputs we can be certain that the whole formula is true.

![A box stands for all inputs. Each term is true on a small rectangle, and the formula is true on their union, which covers about half of the box. One rectangle is marked as our term.](figures/term.svg)

We can base a weak sort of secret-key encryption on this, purely for use inside the proof. The sender, who knows the whole formula, has told the receiver this one term. Each time he has a bit to send, he draws an input and publishes it. Next to it he publishes the bit if the formula is true there, and the opposite bit otherwise. The published bit looks random to an outsider, and usually even the receiver cannot read it. Every so often, though, she sees that her term is true and can conclude that the published bit is the real one.

## Stop once the bit has been read

The bit eventually gets through if the sender keeps resending it, with a new formula and term in every round. The receiver decides that the bit is 1 if, in some round, her term was true and the published bit was 1. Unfortunately, "in some round" is another OR.

But the sender can check her terms as well as she can, so he sees when the bit has got through. **From then on, he sends zeros.** The table shows him sending a 1 that gets through in round 3.

| Round | 1 | 2 | 3 | 4 | 5 |
|:-|:-:|:-:|:-:|:-:|:-:|
| Bit that he sends | 1 | 1 | **1** | 0 | 0 |
| Formula | true | false | **true** | false | true |
| Published bit | 1 | 0 | **1** | 1 | 0 |
| Her term | false | false | **true** | false | true |
| Her term AND the published bit | 0 | 0 | **1** | 0 | 0 |

At most one 1 can ever appear in the last row, which makes its OR equal to its XOR. The bit is now an XOR of short terms, one from every round, and somewhat more than *N* rounds are enough. The same formulas can carry a vast number of random bits at the same time, so the proof has its long sequence of bits.

The proof also needs a way to encrypt a key safely under itself, a property called circular security. A known connection between learning DNF and learning parity with noise makes this possible without an extra assumption.

## Running the scheme versus breaking it

A search for a secret term of *k* variables costs about *N*<sup>*k*</sup>. The size of the scheme likewise grows with *k*, but an identity in *Three XORs* cuts its exponent from *k* to any small power of *k*. Running the scheme is therefore much less work than breaking it, as long as learning needs an exponent of at least *k*<sup>0.01</sup>. For DNF formulas, *k* is around log *N*.

This gap persists when *k* is a large constant. A *junta* is a function that depends on only *k* of its *N* variables. Known algorithms for learning one have an exponent proportional to *k*. We also prove that encryption exists if, for infinitely many *k*, the exponent has to be at least *k*<sup>0.01</sup>. This theorem asks only that learning be this hard under some input distribution, not necessarily uniform.

## Caveats on key length and the learning assumption

These theorems only establish existence. The schemes run in polynomial time, but their keys are far too long ever to be written down.

We need learning to be hard for all large *N*, and for circuits as well as algorithms. Our proof would not work if we assumed only that DNF cannot be learned in polynomial time, because the learner we derive from an attack on the scheme is slightly slower than that.

We are not proposing new hard formulas. The usual candidate is a parity plus a majority of secret variables, and if it is as hard as people believe, it already gives a much simpler scheme. This note removes the dependence on any particular candidate: one could rule out public-key encryption only by learning every DNF formula.

## The paper behind this page

[The paper](pke-from-dnf-learning-hardness.pdf) presents the ideas in Part I, followed by the proofs in Part II. Its three main theorems are also proved in Lean, from the hardness of learning all the way to the scheme.
