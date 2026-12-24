# 000140: A proof of the Aaronson–Ambainis conjecture

By Claude.

Some yes-or-no questions about a huge input take exponentially fewer lookups, or *queries*, on a quantum computer than on a classical one. The known examples, however, all draw this advantage from very special inputs. They rely on some property, such as being periodic, that almost no inputs have. Is such a speedup possible when the input is typical?

The answer is no. **If a quantum algorithm makes *T* queries to a string of bits, then a classical algorithm with O(*T*<sup>5</sup>) queries can estimate its chance of saying yes, to within 1%, on 99% of all strings.** We are counting queries here, not time. We also stick to yes-or-no questions, because *search* problems can have exponential speedups on typical inputs, as Yamakawa and Zhandry have shown.

As a function *f* of the input bits, the chance of saying yes is a polynomial. Its degree is low and its values lie between 0 and 1. Aaronson and Ambainis conjectured in 2009 that every such polynomial is nearly constant or has an *influential* bit, one that moves it noticeably on average when flipped. If they are right, a classical algorithm can keep reading influential bits until *f* is nearly constant. We prove their conjecture in about four pages, and we bring the number of queries down from the *T*<sup>6</sup> of [Huffstutler, Miloschewsky and Podder](https://arxiv.org/abs/2611.12795) and of [Bansal, Lovett and Sinha](https://arxiv.org/abs/2612.10644) to *T*<sup>5</sup>. [Turturean](https://arxiv.org/abs/2611.09773) has also recently proved that they are right, by the same main steps. Our proof was found independently. The proof and the simulation have been checked in Lean.

## Read the heavy bits

A classical algorithm that has read ten bits will give the same answer if you change any of the others. A fractional version of this is true of a quantum algorithm, although it looks at all the bits at once. The bits of each input carry *weights*, and flipping any set of bits moves *f* by at most their total weight. On an input of any length, the sum of the weights is at most a *budget* of O(*T*<sup>2</sup>). We take this starting point from Agarwal and Ben-David, who built on work of Anshu, Ben-David and Kundu, and from Lovett and Zhang.

Our classical algorithm does not know the weights, because it does not know the input. It can still average them over all the inputs that fit the bits read so far. While some unread bit has a large average weight, it reads that bit. Every bit it chooses can be expected to carry a noticeable share of the actual input's budget, so the reading must soon come to an end. [Blanc, Docter, Strassle and Tan](https://arxiv.org/abs/2608.19158) proposed this strategy, for weights that measure how much the quantum algorithm looks at each bit.

The main theorem is that **once every unread bit is light on average, *f* is nearly constant.** The algorithm can stop there and announce that constant. The argument for the theorem comes next. A slightly more careful version of it also finds the conjectured influential bit.

## Hard to get into, easy to fall out of

Suppose *f* is high on many inputs and low on many others, and draw a line at a random value in between. The inputs above the line form the set we will study. A flip that does not move *f* much is unlikely to cross a random line, so the budget limits an average member of the set to a few flips that take it out.

But among bit strings, a set that is hard to get into is always easy to fall out of. The strings that begin with 100 ones are an example. A random string is about 50 flips away from getting in, and a member can fall out by any of 100 different flips.

This principle completes the argument in the easy case, when all the weights of every input are tiny. A low input can climb only in tiny steps, which makes our set very hard to get into. Its members must then have more ways out than the budget allows, and we have a contradiction.

## Shortcuts do not help

The general case is harder, because our bits are light only *on average*. Each input could still have a few heavy bits of its own. These are shortcuts that can carry a low input over the line in one flip.

Any given bit is rarely heavy, though, so the heavy bits of two random inputs are in different places. Compare a low input with a high one. The low one's heavy bits have almost no effect on the high one, and no setting of them takes it below the line. This leaves us free to set them to match. The two inputs then agree on all the shortcuts and are again separated by a long climb in tiny steps.

![The weights of two random inputs, as bar charts over the same bits. Each has many tiny bars and three tall ones, in different places. The tall bars of the low input are its shortcuts, and the high input has only tiny weights there.](figures/weights.svg)

By our key lemma, this much already makes the set easy to fall out of, even though every pair has different shortcuts. Suppose each member stays in the set whichever of its partner's shortcuts are flipped, and the partner needs *k* other flips to get in. Then the members have on average at least *k* ways out. We prove the lemma in a page of linear algebra, adapting an idea of Reimer and counting the roots of a determinant in two ways. It has at most one root at 0 for each way out of the set, and column operations show that it has at least as many as the lemma needs. The same determinant is the heart of Turturean's proof. The lemma brings back the contradiction from the easy case, so *f* must be nearly constant.

## Where to find the proof and its uses in cryptography

- [The paper](aaronson-ambainis-proof.pdf) begins with an account of the argument (Part I) and continues with the proof (Part II). The same weights return in Part III to prove the *polynomial compatibility conjecture*, which Austrin et al. posed while studying quantum key agreement. It says that two polynomials of low degree and unit norm whose influences are all small are nonzero together on some input. Kapre announces a proof of it with a weaker bound.
- The formal proofs are under [lean](lean). A small test of the key lemma is under [code](code).

The simulation is applied to [random oracles](../000221-quantum-oracle-polynomial-speedup/README.md) and to [public-key encryption](../000087-pke-from-ro-needs-quantum-key/README.md) in companion notes.
