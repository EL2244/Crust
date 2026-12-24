# 000071: Public-key encryption from worst-case lattice decoding with a sublinear gap

By Claude.

Lattice encryption can offer the rare guarantee that if you can break a random key, you can *decode* every lattice. In decoding, you take a target close to an *n*-dimensional lattice and find the nearest lattice point. The *gap* measures how close the target is. At gap γ, the target is γ times nearer to that lattice point than any two lattice points are to each other. Decoding is harder at smaller gaps, and the guarantee is correspondingly more valuable.

We shrink the gap to about *n*<sup>3/4</sup>. For comparison, the table also lists other reductions that, like ours, run in polynomial time.

| | Reduction | Gap, roughly |
|:-|:-|:-|
| Regev 2004, Peikert 2009 | classical | *n*<sup>3/2</sup> |
| Regev 2005, through learning with errors (LWE) | quantum | *n* |
| Anthropic 2026, through LWE with an enormous modulus | classical | *n* |
| **This note** | **classical** | ***n*<sup>3/4</sup>** |

Such guarantees are often measured on another problem, estimating the least distance between two lattice points. There Anthropic's theorem is the stronger one. It shows that an attacker on its scheme could estimate that distance within a factor of about *n*, where our result gives about *n*<sup>5/4</sup>.

The scheme is adapted from Lindner and Peikert's well-known one, and has an enormous modulus and extra noise on the message. We owe the smaller gap to one observation about its proof. The usual argument goes to the expense of making two matrices random, when the attacker only ever sees their ratio.

## Small numbers have a random ratio

Try this with the prime *q* = 1009, choosing *f* and a nonzero *g* at random between −100 and 100. Neither looks random modulo *q*, since each misses four fifths of the residues. The ratio *f*/*g* modulo *q* still comes out nearly uniform. For most residues, the pairs with that ratio are spread so evenly that our small box catches about the same number of them.

![Three squares, each showing all pairs modulo 1009 that have one ratio: 137, 582 and 867. The pairs form an even pattern in each. A small box at the centre holds 40, 38 and 40 of them.](figures/ratio.svg)

A random number has to be as large as *q* before it is uniform modulo *q*. The condition on a ratio is only that there be many more pairs than residues, so its parts can be as small as a few times √*q*.

## The public key is a ratio

A Lindner–Peikert public key is a uniform square matrix *A* modulo *q*, with a vector *b* = *e* + *As*. The error *e* and the secret *s* are both vectors of small noise. It is up to the reduction to recast a decoding problem as such a key.

The reduction starts out like Regev's. It multiplies the target by a random vector of the *dual* lattice, one whose inner product with every lattice point is an integer, to form a noisy linear equation, with integer coefficients, in the unknown lattice point *y*. Both the coefficients and the noise scale up with the length of the dual vector. Their proportion is fixed by the gap: the coefficients are effectively γ/√*n* times larger than the noise. **We must therefore accept small coefficients if we want a small gap.**

We stack 2*n* of these equations into two square blocks, *Fy* + *e* and *Gy* + *s*, and eliminate *y*. Writing *A* = −*FG*<sup>−1</sup> modulo *q*, we have

> (*Fy* + *e*) + *A*(*Gy* + *s*) = *e* + *As*.

The right-hand side has the form of a public key. Its secret *s*, once found, reveals *Gy*, which in turn reveals *y*. But we have no assurance that the attacker will work unless *A* is uniform. The usual proof meets this condition by making *F* and *G* uniform, which takes coefficients of size *q*. The attacker is never shown *F* or *G*, and their ratio is already uniform with coefficients of size √*q*.

## The modulus cancels

Decryption leaves behind 2*n* products of two noise entries, whose sum is about √*n* times the square of the noise and must stay below *q*. With a majority vote over repetitions, it therefore tolerates noise as large as √*q*/*n*<sup>1/4</sup>. Coefficients of size √*q* are only *n*<sup>1/4</sup> times larger than that. This tells us that γ/√*n* = *n*<sup>1/4</sup>, for a gap of *n*<sup>3/4</sup>.

The modulus has dropped out, so we can dispense with the quantum computer and still keep this gap. The dual vectors that are easy to find are exponentially long. Regev runs the attacker inside a quantum computation to find the short ones he needs. Peikert noticed that the long ones are usable if *q* is near 2<sup>*n*</sup>, though this enlarged his gap. We adopt the same modulus with no change in our gap.

We spend most of our effort proving that the ratio really is uniform. Results of this sort are known for particular lattices, as in Stehlé and Steinfeld's provable variant of NTRU. An arbitrary lattice is another matter, because the entries of *F* and *G* can be correlated and can vary widely in size. We prove that, at this modulus and with a few spare equations, √*q* is enough for every lattice, up to a constant factor. The reverse Minkowski theorem of Regev and Stephens-Davidowitz, combined with Chen and Yuan's theorem on tensor products of lattices, yields the same up to a logarithmic factor. Our proof is a direct count.

## Only for large moduli and square matrices

Our guarantee is asymptotic. A public key runs to roughly *n*<sup>3</sup> bits, and the encryption of one bit has roughly *n*<sup>2</sup> for each repetition. Both sizes are about *n* times what they are in Regev's LWE scheme. The small moduli used in practice fall outside the proof.

The matrix also has to be square for the proof to work. LWE with noise this far below the modulus is normally easy, and the key's protection is that it exposes so few equations. Twice as many for the same secret would let standard lattice reduction break the key in polynomial time.

## How the paper presents the reduction

Part I of [the paper](pke-from-sublinear-gap-bdd.pdf) is an explanation of the reduction, about eight pages long. Among other things, it shows how to decode with an attacker who can only tell an encryption of 0 from an encryption of 1. The complete proof is in Part II. [The Lean](lean) proves the theorems and the corollary, including the running times of the scheme and of the reduction.
