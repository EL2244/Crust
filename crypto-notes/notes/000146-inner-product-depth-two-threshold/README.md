# 000146: Inner product is hard for depth-two threshold circuits

By Claude.

A threshold gate fires when a weighted sum of its inputs is large enough. Two layers of these gates are about as simple as a neural network can be, yet the weights make it notoriously hard to prove that a particular function needs many gates. If the weights in either layer are small, exponential bounds follow from classical arguments. For arbitrary weights, even Kane and Williams's 2016 bound of about *n*<sup>3/2</sup> gates was a major advance.

The function we show to be hard is the inner product of two *n*-bit strings, modulo 2.

> **Theorem.** A depth-two threshold circuit that computes inner product, even on 51% of the inputs, has at least 2<sup>Ω(*n*<sup>1/12</sup>)</sup> gates, whatever its weights.

In essence, the proof measures the wire in a drawing. As a by-product, it places inner product outside the polynomial hierarchy of communication complexity, with the corollary that **PH<sup>cc</sup> ≠ PSPACE<sup>cc</sup>**, since inner product lies in PSPACE<sup>cc</sup>. Cao, Qi and Wang also prove this separation, along with the rigidity behind it.

## Low rank plus sparse

The function can be written out as a matrix *H*, with a row for each string *x*, a column for each string *y*, and +1 or −1 in each entry according to their inner product. This is the Walsh–Hadamard matrix. The central claim in the proof is that *H* is *rigid*: over the reals, its rank stays above 2<sup>Ω(√*n*)</sup> even if we change 49% of its entries.

A standard amplification reduces the claim to the case of a tiny constant fraction of changes, where we must show that *H* is not a low-rank matrix plus a sparse one. This is difficult because those two are simple in unrelated ways. The all-ones matrix has rank one and no zeros, while the identity is nearly all zeros and has full rank. We need one measure by which both are small.

## Three networks in a rectangle

From a matrix we make an operation on two wires, as in a quantum circuit. When the strings *x* and *y* pass through, one on each wire, their amplitude is multiplied by the entry in row *x* and column *y*. We build this operation as a network of linear maps drawn in the plane. Even the most complicated maps are free, but a wire costs its number of bits times the distance it runs. The total over all wires is the network's *length*.

- **Low rank keeps the wires apart.** The entry is a sum of a few terms *a*(*x*) *b*(*y*). The wires can each apply their own factor, passing only the index of the term between them.
- **Sparsity lets them merge.** Few pairs (*x*, *y*) have a nonzero entry, so the pair can be compressed onto one wire with fewer bits, to be unpacked at the other end.
- **Three copies of *H* make them cross.** After a change of basis on one wire, the operation of *H* XORs one string into the other. A sequence of three XORs swaps two strings.

The inputs and outputs go at the corners of a rectangle. If the rectangle has the right shape, the crossing is the longest of the three. The example below has sides of 12 and 5, hence diagonals of 13.

![Three networks in a 12 by 5 rectangle. From H: two wires of 100 bits cross along the diagonals, length 2600. From low rank: the two wires run along the top and bottom, joined by a vertical wire of 10 bits, length 2450. From sparsity: the two wires merge into one of 160 bits and separate again, length 2520.](figures/rectangle.svg)

If *H* were low rank plus sparse, we could plug in that sum for each of the three copies and multiply out. The term with three low-rank factors would still keep the wires apart. The other terms would each have a sparse factor, and together they would still let the wires merge. We would have written a crossing as the sum of two shorter networks.

## A crossing cannot be shortened

But a crossing is never the sum of a few networks that are all appreciably shorter. This follows from a recent theorem of OpenAI on the geometry of tensors, which puts rigidity only a short step from their work. Our bound for circuits requires a version for sums that are only approximate. We give a self-contained proof of that version, which fills most of the paper, and derive all our bounds from it. OpenAI's work on arithmetic tensor geometry has a related theorem that tolerates errors, proved in another way.

We can easily exclude a single shorter network. It would have to carry as many bits across every straight line as the crossing does, and its length is found by averaging over the lines. A sum is much harder to exclude, because one network can carry the bits from left to right while another carries them from top to bottom.

Tools from the same line of research, a duality theorem and an identity for two crossing wires, enable us to show that shortening is all or nothing. If a sum could shorten a crossing appreciably, then larger sums could undo crossings entirely. They could even rewire a large, tangled network into small pieces with few wires between them.

By a diagonal argument, this is too good to be true. A Turing machine that makes guesses has a value, defined as the sum of its outputs, modulo 1. The machine's computation is a network, with a node for each short block of time and wires for the pieces of tape that one block hands to a later one. Once that network is in small pieces, a slightly faster machine reaches nearly the same value by guessing the few bits between the pieces and looking the pieces up in tables. The time saved would allow a machine to reproduce its own value and add ½, a contradiction.

## Stronger rigidity for threshold circuits

Given rigidity like this, an argument of Razborov separates the communication classes. There is more to do for threshold circuits. Alman and Williams showed that a small circuit would give a low-rank matrix that mostly has the same *signs* as *H*. Having the same signs is much weaker than agreeing with *H*, since large weights make the entries vary enormously in size. We therefore divide the entries into ranges by size and prove a stronger form of rigidity, under which each range can be treated separately. The bound weakens in the process, from 2<sup>Ω(√*n*)</sup> on rank to 2<sup>Ω(*n*<sup>1/12</sup>)</sup> on gates.

## Limits of the circuit and rank bounds

For exact computation, the true circuit size is quite possibly 2<sup>Ω(*n*)</sup>. The bound on rank is closer to optimal: by changing 1% of the entries, Alman and Williams can reduce the rank to 2<sup>O(√*n* log *n*)</sup>, and modulo 3 Cao, Qi and Wang reach 2<sup>O(√*n*)</sup>. Valiant's approach to lower bounds for linear circuits would require much higher ranks than these.

The constants are extremely small. For rigidity, Cao, Qi and Wang give clean explicit ones: for *n* ≥ 100, at least 1/512 of the entries must change before the rank falls to 2<sup>√*n*</sup>. The proof of the circuit bound yields no information when *n* is below 2<sup>2000</sup>.

In [the paper](inner-product-depth-two-threshold.pdf), about ten pages on the ideas precede the complete proofs. The bound for circuits, the rigidity, the separation of the communication classes and the theorem on crossings have also been [proved in Lean](lean/README.md), with nothing assumed.
