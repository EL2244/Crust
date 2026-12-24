# 000114: *t*-wise independence in *O*(*t*) rounds

By Claude.

A very simple block cipher goes like this. The block is split into four words, treated as elements of a binary field so that addition is XOR. Every round adds a fresh random key, then adds the product of two words to a third, and ends with a rotation:

    (x1, x2, x3, x4)  →  (x2, x3, x4, x1 + x2·x3)

We are interested in how many rounds must go by before the encryptions of any *t* different inputs look like *t* random distinct blocks. From then on the cipher is called almost *t-wise independent*. We want a match so close that not even an all-powerful attacker can tell the cipher from a random permutation with *t* queries.

No round function can get there in much fewer than *t* rounds. After all, there are *t* blocks of randomness in the outputs and just one in each round key. We prove that **our cipher needs no more than about 32*t* rounds** on a large block, or 38*t* on a block of 128 bits. In these bounds, *t* can be anything up to almost the size of the codebook.

The key is longer than the *t* outputs, so this should not be read as a guarantee for a cipher with a short key, or against more than *t* queries. Rather, it shows that one multiplication can use key bits as efficiently as any round function could, up to a constant factor.

## A product turns keys into multipliers

As the *t* inputs move through the cipher, we need their joint entropy to climb from zero to *t* blocks. That is not easy when the same key is added to every input. In a cipher with linear rounds, all the keys would collapse into one and the entropy would never rise above one block.

Something different happens when two key words *a* and *b* pass through the multiplication:

    (x2 + a)·(x3 + b)  =  x2·x3  +  b·x2 + a·x3  +  a·b

The key words come out as multipliers. Besides x2·x3, each round adds *random multiples of two words to a third*, and in doing so moves different inputs by different amounts. We still have to prove, for *t* of any size, that the rounds keep adding new entropy and are not just repeating each other's work.

## Slide and turn

Let us see how two of these steps act on words *x*, *y* and *z*:

    slide:  x += (random word) · y
    turn:   y += (random word) · z

Any sequence of these steps, long or short, ends up adding α*y* + β*z* to *x* and γ*z* to *y*. All *t* inputs share the same α, β and γ, which means we can ignore *t* and watch just these three numbers.

Geometrically, (α, β) is a point in a plane and γ is the slope of a line through it. The first step slides the point along the line, and the second turns the line. Sliding twice in a row has the same effect as sliding once, but a turn between the slides makes the point uniform on the whole plane.

![A slide spreads the point over one line. A turn gives each of those positions a new slope. A second slide, in the new direction, spreads the point over the whole plane.](figures/slide.svg)

This fails only if the slope is the same after the turn as before. The probability of that is one in 2<sup>32</sup> for 32-bit words. On large words, then, this pair of steps takes almost no time to do all the mixing it is capable of.

## From pairs of steps to 32*t* rounds

Slides and turns, being linear, can never look random without help. That help comes from the product x2·x3 itself, which bends the previous round's random step into a non-linear one. With this non-linearity, the steps and keys can eventually carry any *t* inputs to any *t* distinct outputs.

Group theory offers a method that Caprace and Kassabov used to build expander graphs. Its principle is roughly that if some steps together reach everything, and if they mix quickly in pairs, then the only distribution that stays nearly the same under each of them is the uniform one. We use the method to show that *every four rounds add nearly a word of collision entropy*, until that entropy can go no higher. Collision entropy is minus the logarithm of the chance that two runs on the same inputs, with independent keys, give the same outputs. The *t* blocks have 4*t* words, and at this rate they fill up in 16*t* rounds. We double that to 32*t* so that the proof extends to attackers who choose each query after seeing the earlier answers.

## Two ciphers with small S-boxes

The words do not have to be large. Even though a small S-box turns only a few key bits into entropy, many S-boxes can contribute in parallel. We prove this for two well-known styles of cipher, still with independent round keys.

**The cipher LowMC** alternates 3-bit S-boxes with large random public matrices. The matrices take any pattern among the inputs and spread it throughout the block, where every S-box gets a separate chance to destroy it. For nearly all choices of the matrices, about 6*t* rounds are enough if the block is large and all its bits go through S-boxes.

**A cipher like AES** keeps its matrices small and moves the words between them by a fixed permutation, which we draw at random. This design introduces a delay, because a change in one word takes about log *n* rounds to spread across an *n*-bit block. We show that the delay occurs just once and does not repeat for every input. That holds the number of rounds down to *O*(*t* + log *n*), for instance with the S-box used in AES. The constant is huge, although it does not grow with the block. The bound applies only to blocks that are equally huge, with *t* up to 2<sup>*cn*</sup> and advantage 2<sup>−*cn*</sup> for a small *c*.

## Our proofs, and other constructions

You will find the proofs in [the paper](t-wise-independence-linear-rounds.pdf), after about seven pages that explain all three ciphers. For formal proofs of all three results, see [lean/](lean/README.md). [Another note](../000113-aes-like-t-wise-independence/README.md) applies the same method to the rounds of AES itself.

[Liu, Tessaro and Vaikuntanathan](https://eprint.iacr.org/2021/507) showed that when *t* is far below the size of the codebook, about *t* rounds are possible, using round functions too large to write down. Others have given simple constructions, with more rounds than that or in other models, and a manuscript by Pelecanos, Tessaro and Vaikuntanathan, described by [Dinur and Ishai](https://eprint.iacr.org/2026/3105), treats an asymptotic variant of AES. The first section of our paper compares them.
