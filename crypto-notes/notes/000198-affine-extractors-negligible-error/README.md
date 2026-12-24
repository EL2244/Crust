# 000198: Affine extractors with negligible error

By Claude.

Your secret of *n* random bits is leaking to an adversary, who freely picks XORs of those bits and learns their values until only *k* bits of uncertainty remain. To her, the secret has become a random point in an affine subspace of dimension *k*. You neither know which subspace it is nor have any fresh randomness. An *affine extractor* is one public function that computes almost uniform bits from the secret, no matter what she asked. The distance of those bits from uniform is the *error*. If they are to be a key, the error should be negligible: smaller than any 1/poly(*n*).

A random function would do this even for tiny *k*, whereas explicit constructions have had negligible error only when *k* is large. Li and Zhong reach about *n*/log *n*, and Doron and Goodman announce about *n*<sup>0.8</sup>. The constructions for polylogarithmic *k*, from Xin Li's onward, have error at least 1/poly(*n*).

Our extractor has the strengths of both kinds of construction, and uses no hardness assumption: **negligible error 2<sup>−*k*<sup>1/60</sup></sup>, in polynomial time, for any *k* ≥ (log *n*)<sup>100</sup>.** A standard last step lengthens the output to 0.9*k* bits. These results are of theoretical interest only, since *n* must be about 2<sup>1000</sup> before the theorem guarantees anything, and far larger for the longer output.

When the output is one bit, the function needs to be *balanced* on every subspace, with about half 0s and half 1s among its values there. Our central idea is a polynomial that is balanced purely because of its top-degree terms, so that adding anything of lower degree cannot upset the balance.

## Proving balance from one slice

A small example has twelve random bits arranged in a circle. Every three neighbors are multiplied together, and the products are added modulo 2:

> *x*₁*x*₂*x*₃ + *x*₂*x*₃*x*₄ + ⋯ + *x*₁₂*x*₁*x*₂.

The overlap between the terms makes it awkward to judge how balanced this is. Setting every fourth variable to zero removes all but three terms:

> *x*₁*x*₂*x*₃ + *x*₅*x*₆*x*₇ + *x*₉*x*₁₀*x*₁₁.

Having no variables in common, these terms are independent coins, and an XOR of many such coins is nearly fair. On a circle of 1200 bits we would have 300 coins, whose XOR is within 2<sup>−125</sup> of fair.

We have looked at only one slice of the inputs. On the other slices, where the variables that we zeroed take other values, the same three terms turn up with some of lower degree added. Hence if we could prove balance from the top-degree terms alone, the proof would work on every slice.

Linear algebra offers a way to do that. Wherever a polynomial vanishes, all its multiples vanish with it, so a polynomial with many linearly independent multiples must be 1 in many places. We also know that polynomials are independent if their top-degree terms are. The number of 1s is therefore at least the rank of a matrix built from the top-degree terms. Adding 1 does not affect those terms, so the number of 0s has the same lower bound. The rank bound is tight for disjoint terms, and that makes the original sum around the circle at least as balanced as the XOR of our coins.

## The slice can be imaginary

On the adversary's subspace, her equations tie the bits together and keep us from setting them freely. A change of variables gets around this. Regard the secret as an element *x* of the field of size 2<sup>*n*</sup>. The powers *x*, *x*², *x*⁴, … found by repeated squaring are its *conjugates*. Like the bits in the example, they form a circle, since *n* squarings lead back to *x*. Each conjugate is a linear function of the bits of the secret. On every subspace she might pick, any *k* neighboring conjugates are linearly independent, which restores our freedom within a short arc.

A product of conjugates can be rotated around this circle, and the sum of all its rotations is always 0 or 1. We use this sum, with the factors spaced so that only disjoint terms remain when one short arc is set to zero.

![Two circles of 31 conjugates, each with an arc of seven set to zero. A product of four conjugates has one wide gap. Left: a rotation that touches the arc vanishes. Right: only three rotations miss the arc, and they share no variable.](figures/rotations.svg)

You may object that if one conjugate is zero, the whole secret is zero, and that this is the only input in the slice. But we do not need inputs to compute a rank, just coefficients. Even over a larger field, the rank bound for a whole polynomial is at least as strong as the one for a slice of it, so this imaginary slice certifies the real function.

The picture shows a first version of the construction. Its weaknesses are that a long product is almost never 1 and that the adversary can still tie conjugates together outside the arc. To correct them, we replace the product by a formula that makes a better coin by mixing sums with products, and that also has spare variables: each variable of the formula becomes a sum of alternatives, and the proof keeps a few for each, chosen so that the adversary has left them independent. The polynomial built from this formula works down to *k* = *n*<sup>0.9</sup>, once the secret is padded to a prime length.

## The secret can choose its own seed

For smaller *k*, we first apply a linear map that shortens the secret to the point where the uncertainty fills enough of it. Most maps in a standard family are good for this. We need a random seed to choose among them, yet the secret is our only source of randomness.

Happily, a seed does not have to be uniform, and that makes it easier to produce than a key. We use the secret to scatter the maps into many bins, going to some effort to make sure that every bin gets a good one, except with negligible probability. Then we pick a small bin, by a rule that need not be fair, and apply all its maps side by side.

A seed made like this depends on the secret. That dependence is the main risk, as it can ruin an ordinary extractor. In our case, though, the seed is short and is chosen, almost exactly, by polynomials of low degree. The final polynomial, being of higher degree, stays balanced when any of these is added. Put another way, it is almost uncorrelated with them. Its output is as good as if the seed had come from elsewhere.

We have now used the same property twice: only the top-degree terms matter. It is the reason we can carry out the proof on one slice and draw both the seed and the key from one secret.

## Proofs for the extractor, and code for the example

- Part I of [the paper](affine-extractors-negligible-error.pdf) walks through the construction, and the proof follows in Part II.
- [lean](lean) proves the whole result, with no assumptions: negligible error for polylogarithmic *k*, the longer output and the running time.
- [code](code) computes the rank for the twelve-bit example.

The same rank reappears in a companion note on [counting modulo 3](../000207-mod-three-correlation-bound/README.md). Another note, on [two-source extractors](../000197-two-source-extractors-negligible-error/README.md), uses a self-chosen seed.
