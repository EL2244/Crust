# 000151: Majority needs superquadratic formulas

By Claude.

A formula built from AND, OR and NOT can compute whether most of *n* bits are 1. We study how short such a formula can be, measuring *size* by the number of times a variable is written.

Khrapchenko proved in 1971 that the size is at least *n*²/4. Later lower bounds for majority are also quadratic, even for *monotone* formulas, which have no NOT. The bounds in this note show that the size grows faster than quadratically.

| | Our lower bound | Best known construction |
|:-|:-|:-|
| Monotone formulas | *n*<sup>2.5</sup>/1500 | O(*n*<sup>5.3</sup>) |
| All formulas | Ω(*n*² (log *n*)<sup>0.000002</sup>) | O(*n*<sup>3.64</sup>) |

The constructions are due to Valiant and to Sergeev. The first bound overtakes Khrapchenko's near *n* = 140,000. The second does not do so until the sizes are astronomical.

Both bounds start from one observation. The classical arguments make no distinction between majority and the XOR of *n* bits, whose true size is quadratic. A stronger argument has to set XOR aside.

## XOR holds the exponent at 2

The *sensitivity* of a function at an input is the number of bits that would change the output if flipped alone. In the closest possible vote, half of the voters could each swing the result. Squaring that number gives Khrapchenko's bound, and our goal is to replace the square with a higher power.

To try for an exponent such as 2.5, raise a function's sensitivity to that power and average over all inputs. The average is the function's *score*. A lone variable scores 1. If the AND or OR of two functions never scores more than the two together, then every formula scores at most its size.

![The four inputs of two variables, drawn as a square. For AND, the sensitivities are 2, 1, 1 and 0, and the score is 1.91, less than its size of 2. For XOR they are all 2, and the score is 5.66, more than its size of 4.](figures/squares.svg)

The AND of two variables passes this test. But their XOR has sensitivity 2 everywhere and can be written in size 4 using NOT. That one little formula is a counterexample for every exponent above 2.

## Without NOT, the exponent rises to 2.5

The AND of two functions *f* and *g* can gain score in only one way. At some input where both are true, flipping one bit must break only *f*, and flipping another must break only *g*.

Look next at the input with both bits flipped. In a formula that uses NOT, both functions might be true again there, and we would have an XOR. A monotone formula does not allow this, because each flip took a 1 to a 0, which can never make anything true. So on this square of four inputs, the gate looks just like the AND in the picture. It gains score at the top corner and loses some at the other three, where one of the two functions is false and hides the sensitivity of the other.

When there are many variables, the squares overlap and have to share each corner's loss. The decisive step of the proof is to check, in a short calculation, that the losses still cover the gains. At the exponent 2.5 they do, by a small margin.

We need that margin because close votes are rare and have almost no weight in a plain average. The calculation only balances inputs that are near each other, so we can use the margin to tilt the average gently towards close votes. The score of majority under this tilt is a constant times *n*<sup>2.5</sup>.

## Large formulas mean large secret shares

Threshold cryptography sometimes replaces Shamir's scheme, where each party holds one value, with the Benaloh–Leichter scheme, which avoids large coefficients. The latter is built from a monotone formula and hands a party one value for every occurrence of its variable. For majority, that means an average share of Ω(*n*<sup>1.5</sup>) values even with the best choice of formula.

A monotone formula with exponent about 2.41 is sometimes quoted for this purpose, but that exponent would violate our bound. As Boudgoust and Scholl noticed, the construction in question is a *circuit*, which may reuse the values it has computed.

## With NOT, give the XORs away

The bound for general formulas builds on another classical argument. Fix variables at random, leaving a fraction *p* free, for a *p* that is not too small. This shrinks any large formula to about *p*² times its size or less, while majority essentially becomes majority on *pn* bits. If formulas always shrank by much more, majority would need more than quadratic size. Once again the obstacle is XOR, which shrinks by just *p*².

A shorthand removes this obstacle: the shrunken formula may write any XOR of variables as if it were one variable. See what happens to *ab* ⊕ *cd* ⊕ *ef* ⊕ ⋯, an XOR of ANDs. When *p* is small, nearly every surviving term has lost one of its two variables, and the shorthand merges all those terms into one. We prove that every large formula collapses in a similar way, to far less than *p*² times its size, if we pick the right *p* for that formula.

Majority, however, still needs quadratic size with this shorthand. The key to that bound is a theorem on approximating formulas by polynomials with small coefficients, which we prove and which Wang has also proved. A formula that still needs quadratic size after collapsing must have started out larger than quadratic.

The old arguments were limited by XOR, the lowest bit of the number of ones. This one is limited by the second-lowest bit, a function that it treats no differently from majority and that has formulas of size about *n*² log² *n*. Any proof of a higher power of *n* will have to add something new.

## Circuits miss their XORs too

A circuit can count the votes with O(*n*) gates, using XORs that flip back and forth as the votes come in. A monotone gate can flip only once. We use this in a separate argument to prove a superlinear bound for monotone majority circuits, Ω(*n* log log *n*). Again the improvement shows up only at astronomical sizes.

Read the first ten pages of [the paper](majority-superquadratic-formulas.pdf) to see how the three arguments work, and the later pages for their proofs. [Lean](lean) checks all three bounds and the paper's other theorems, with nothing assumed. [A short program](code) tests some lemmas on small cases.
