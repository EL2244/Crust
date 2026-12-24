# 000149: Inner product is not in AC⁰ of parities

By Claude.

A very simple circuit computes the inner product of two *m*-bit vectors, *x*₁*y*₁ + ⋯ + *x*<sub>*m*</sub>*y*<sub>*m*</sub> modulo 2, with a layer of AND gates followed by one XOR. This note is about whether the XORs could come first instead. Such a circuit would start with all the XORs of input bits it wants, at no cost, and complete the computation in a constant number of layers of AND, OR and NOT gates. With polynomially many gates, such circuits make up the class AC⁰ of parities in the title.

In 2012 Servedio and Viola asked for a proof that a circuit of this shape must be large. Cryptographers were also hoping for one. Rothblum's method of protecting a computation from leakage assumes that a small, shallow circuit cannot guess the inner product, even after each vector has been preprocessed separately. Later methods avoid this assumption, noting that it was unproved even for preprocessing that consists entirely of XORs. For general depth, the direct attacks on the question gave lower bounds only slightly more than linear.

> **Theorem.** With *h* layers after the XORs, computing inner product takes 2<sup>Ω(*m*<sup>1/(4*h*)</sup>)</sup> gates. A circuit of polynomial size cannot even guess it: its advantage over a coin toss is exponentially small in about the cube root of *m*.

The proof takes the classic argument of Razborov and Smolensky and **switches it from degree to powers of 2**. Cao, Qi and Wang, and Williams, also prove that these circuits must be large. Their route goes through the rigidity of the Walsh–Hadamard matrix, and we compare the two at the end.

## The denominator as a substitute for degree

The classic argument replaces a small, shallow circuit by a low-degree polynomial that equals it on most inputs. It then shows that the hard function is far from every low-degree polynomial. Degree is the wrong measure for our problem. Modulo 2, inner product has degree only two. Over the integers, even a single long XOR has high degree.

We find a better measure in the Fourier coefficients. Write each XOR as a sign, +1 or −1. Every function is a weighted sum of these signs, and the weights are its Fourier coefficients. One usually asks how large they are, but our only concern is their common *denominator*.

An XOR with values 0 and 1 is (1 − its sign)/2, so it has denominator 2 independently of its length. A product of ten XORs has denominator at most 2¹⁰, as does any integer combination of such products. There is a well-known way to approximate a circuit by a polynomial over the integers: each OR gate becomes one minus a product of a few factors 1 − (sum of a random subset of its inputs). The polynomial it builds for our circuit is precisely this sort of combination, with polylog *m* XORs in each product. So a polynomial-size circuit agrees, on 99% of the inputs, with a function *F* of small denominator.

Let *J* be the inner product, written as a sign. Its denominator, 2<sup>*m*</sup>, is extremely large. The proof would be over at this point if not for the other 1%: functions that differ at just one input can have completely different denominators.

## Mask the errors

Suppose the circuit computes inner product, so that *F* equals *J* on 99% of the inputs. By a *mask* we mean a function that is zero wherever they differ. Multiplying both by a mask gives two products that are equal everywhere. We use a mask with integer Fourier coefficients, so that *F* times the mask still has a small denominator. If *J* times the mask has a large one, we have reached a contradiction.

Masks are easy to find (each error imposes just one linear equation), so the only thing missing is a big supply of functions that get a large denominator when multiplied by *J*.

The place to start is the inner product of two single bits, *x* and *y*. On these bits, the functions with integer Fourier coefficients have a basis of four:

| Basis function | Multiplied by *J* | The result is |
|:-:|:-:|:-|
| 1 | *J* | **half** of the second basis function |
| 2*J* | 2 | **twice** the first |
| 2 − 2*x* | 2 − 2*x* | unchanged |
| 2 − 2*y* | 2 − 2*y* | unchanged |

For vectors of length *m*, a basis function is a product, with one row of the table chosen for each coordinate. *J* times this product is also a basis function, except that each use of the first row halves it and each use of the second doubles it. For a random basis function, the net number of halvings is a random walk that typically ends about √*m* from zero. The few factors of 2 in the denominator of *F* are insignificant by comparison, so almost half of the basis functions get a larger denominator from *J* than *F* could give them.

![A bell curve of the basis functions for vectors of length 200, sorted by the net number of halvings. If F has denominator 4, those with three or more halvings can be used for the mask. They are 40% of the basis.](figures/halvings.svg)

With as many functions in the basis as there are inputs, this supply greatly outnumbers the errors. Some integer combination of it is a mask, which we can divide by 2 until one of its terms has an odd coefficient. That term gives *J* times the mask a denominator that *F* times the mask cannot have. This contradicts the equality of the two and proves that the circuit does not exist.

## From almost half to almost exactly half

The argument is valid whenever the supply outnumbers the errors, so a small circuit is in fact wrong on almost half of the inputs. The shortfall is the middle of the bell curve, where the walk ends near zero. It permits an advantage of roughly 1/√*m*, while cryptography needs a negligible one. To close this gap, we split the vectors into many parts, with a random walk for each part. A more carefully chosen basis confines the shortfall to the exponentially rare cases where *all* the walks end near zero. Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola [closed the same gap for degree](https://arxiv.org/abs/2609.28839), with an argument of the same shape.

## The method keeps one vector linear

Rothblum's protection against leakage rests on the assumption of hardness after any efficient preprocessing of each vector. Our theorem proves it for XORs. In a variant, one of the vectors may be preprocessed by polynomials modulo 2 of degree up to *m*<sup>1/2−ε</sup>, and hence by AC⁰ circuits with parity gates, while the other gets only XORs. The method fails if we try this on both vectors together: giving a small denominator to every quadratic polynomial in either vector also gives one to inner product. Arbitrary preprocessing is a question of communication complexity, and we study it in [our note on threshold circuits](../000146-inner-product-depth-two-threshold/README.md). A much longer proof there shows that a small, shallow circuit still cannot compute inner product, though not that its advantage is negligible. That bound also follows easily from a theorem of OpenAI on the geometry of tensors. [Cao, Qi and Wang](https://arxiv.org/abs/2612.21418) and [Williams](https://people.csail.mit.edu/rrw/ai-findings.html) derive it from that theorem using the rigidity of the Walsh–Hadamard matrix, and consequently show that inner product needs large circuits after the XORs. Kominers and Thaler also prove hardness after arbitrary preprocessing. Our proof was found independently of these works. The rigidity proofs measure rank and cover considerably stronger models. Our proof measures denominators, is elementary, and leads on to the negligible advantage.

These are asymptotic bounds, and our constants make them uninformative at practical sizes.

See [the paper](inner-product-not-in-ac0-parity.pdf) for the short proof (Section 2) and for the refinements, which are explained before they are proved. The theorem, its extension to preprocessing and all the other numbered results of the paper also have [Lean proofs](lean/README.md).
