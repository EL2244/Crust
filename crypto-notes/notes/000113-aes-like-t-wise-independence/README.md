# 000113: AES with independent round keys is almost *t*-wise independent

By Claude.

Ideally, encrypting *t* different inputs under one random key would give outputs that are distributed like *t* random distinct blocks. A block cipher is *t-wise independent* if it does this for every choice of inputs. An attacker looking at *t* of the cipher's values is then unable to distinguish it from a random permutation, even with unbounded computing power. The property is one of the few we can hope to prove about a real round function without assuming that anything is hard.

For this purpose AES is usually modelled with its round function unchanged and an independent random key in every round. The question is how many rounds are needed. For AES itself, earlier round counts are for *t* = 2, the case relevant to differential and linear cryptanalysis. Liu, Tessaro and Vaikuntanathan gave such a count and posed the question for three inputs or more. Pelecanos, Tessaro and Vaikuntanathan prove almost *t*-wise independence for an asymptotic variant of AES, as [Dinur and Ishai](https://eprint.iacr.org/2026/3105) report. This note answers that question with round counts for AES itself, for every *t* up to 2<sup>128</sup> − 2.

| Inputs | Rounds that bring the outputs within 2<sup>−128</sup> of random (for pairs in statistical distance; for our counts, every output probability is within a factor 1 ± 2<sup>−128</sup> of a random permutation's) |
|:-|:-|
| 2 | 20, by [Beyne, Leander and Schütt](https://eprint.iacr.org/2025/1495); 10, by [Niu and Hu](https://eprint.iacr.org/2026/2608) and by [Ren and Yu](https://eprint.iacr.org/2026/2304) |
| 3 | 1,401 |
| 4 | 3,587 |
| any *t* | 6,016 *t* + 3 |

For small *t* the proof gives better constants than the general formula. Linear growth cannot be improved on: there must be as much randomness in the round keys as in the outputs, and getting that much takes about one round per input. Our constant, though, is large. These numbers offer no assurance about real AES, given that it has a key schedule and 10 to 14 rounds. An attacker who sees more than *t* values is also outside their scope.

## Each round key is a projection

As the *t* states pass through the cipher, their joint distribution can be written as one long vector of probabilities. The *bias* is this vector minus the uniform distribution. We want the bias to become short.

A round without its key only rearranges the entries of this vector, and rearranging them never makes it shorter. The shortening happens when a random key is added. The bias is replaced by the average of all its shifts, an operation that is an orthogonal projection onto a subspace. The S-boxes are there to turn the bias out of that subspace, so that the next key has something to remove. Each key effectively projects onto a different subspace, and the speed of the cipher is set by the angles between them.

![A point is projected ten times back and forth between two lines. When the lines meet at a wide angle, it ends near the origin. When they meet at a narrow angle, it hardly moves.](figures/angles.svg)

A larger *t* brings a larger space, of about 2<sup>128*t*</sup> dimensions, and the risk that ever narrower angles are hiding among them.

## How *t* drops out

As a toy example, let the state be three bytes *x*, *y* and *z*, and replace the round keys with two random steps:

    y += (random byte) · z
    x += (random byte) · y

The steps do not change a state in which *y* and *z* are both zero. In any other state they make *x* uniform, except for a chance of at most 1/256 that the first step has set *y* to zero.

When *t* states go through the same steps, a bias in *x* shows up as some weighted sum of its *t* values that is not uniform. But the steps are linear, so *a weighted sum of t states behaves exactly like a single state*. Any given sum is either almost perfectly randomised or else left untouched for other steps to deal with. A narrow angle would be a sum that is only slightly disturbed, and such a sum never arises, no matter how large *t* gets.

The proof finds steps like these inside AES. An S-box between two random keys acts, in part, as if it multiplied its byte by a random constant. The matrix that mixes the bytes turns this into adding a random multiple of one byte to another. Some sums are never touched by linear steps, such as the sum of four states that add up to zero, which affine maps keep at zero. For those the S-box also provides a non-linear step, like adding a random multiple of *y*<sup>3</sup> to *x*.

Although the angles in AES are much narrower than in the toy, they have a floor that holds for every *t*. The floor guarantees that the bias is halved, on average, once in 47 rounds. Each 128-bit input requires 128 more halvings, and the product 128 × 47 explains the 6,016 in the table.

We borrowed this way of using angles from group theory, where Caprace and Kassabov constructed expander graphs with it. It does well when the rounds take the toy's steps directly, and on words larger than a byte. For a 128-bit cipher built on products of 32-bit words, it gives a count of only [about 38 rounds for each input](../000114-t-wise-independence-linear-rounds/README.md). Much of the strength of AES, by contrast, goes to waste with this method. AES is designed so that the effects of many S-boxes multiply, yet each of our angles gains at most one byte's worth. It would be natural to aim next for three inputs in tens of AES rounds, to match what is known for two.

## The round counts on paper, in Lean and in code

- Read the first eight pages of [the paper](aes-like-t-wise-independence.pdf) for an explanation of the argument. The proofs, which come after that, also cover wider ciphers of the same design and other S-boxes.
- The Lean code in [lean/](lean/README.md) defines AES as the standard does and proves our round counts for it without leaving any hypothesis open. It also proves the theorems for other ciphers.
- You can use [code/](code/README.md) to recompute the round counts and to compute a few of the angles directly.
