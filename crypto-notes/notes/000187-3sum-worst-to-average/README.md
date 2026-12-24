# 000187: A worst-case to average-case reduction for 3SUM

By Claude.

A list of *n* integers drawn at random between −*n*³ and *n*³ has about one chance in sixteen of containing three that add up to zero. The search for such a triple is the problem *3SUM*, for which the textbook algorithm runs in time *n*². Cryptographers have built on the widespread belief that random lists are as hard as any. For all anyone could prove, though, the worst lists might be very hard and random ones solvable in linear time.

The theorem of this note connects the two cases. **If an algorithm running in time *n*<sup>2−ε</sup> finds a triple in a random list even one time in a thousand, then every list of *n* polynomially bounded integers can be solved in time about *n*<sup>2−ε/6</sup>.** A lower bound of *n*<sup>1.9</sup> on the worst-case time, for example, would mean a lower bound of *n*<sup>1.4</sup> for random lists.

## Surround the input with random copies

The idea is clearest if we switch from integers to bit strings and take addition to be XOR. A *solution* is three strings with sum zero. We have a *solver* for random lists, but our input is in no way random. The solver can be made reliable, so on this page we speak as if it found every solution.

The input would be random if we added a *mask*, which is a list with one random string for every entry. The solver can handle the masked list, but the solutions it finds there have no connection with the input's solutions.

We can still put the solver's answers to use. Suppose we have several masks and make one copy of the input for every combination of them. Two masks give four copies. One is the unmasked input. The other three are each perfectly random when viewed individually, so the solver can find their solutions. If only we knew how many solutions the four copies have in total, we could subtract.

![Four copies of the input. The three masked copies have two, one and one solutions, which the solver finds. The total is five, so the input has one.](figures/copies.svg)

## Four copies are easier to count than one

Let us follow one triple of entries through the copies. Say its three strings have sum 10000 in the first mask and 01000 in the second. The table shows the triple's sum in each copy, for two different inputs.

| No mask | First mask | Second mask | Both masks |
|:-:|:-:|:-:|:-:|
| 10 110 | 00 110 | 11 110 | 01 110 |
| 11 000 | 01 000 | 10 000 | **00 000** |

From any starting value in the input, the first two bits run through all four possibilities. That makes the triple a solution in exactly one copy if its last three bits are zero, and in no copy if they are not. The first two bits have no bearing on the total. The same happens in a suitable basis whenever the masks' sums on the triple are linearly independent, which random masks almost always are: each mask shortens the triple's strings by one bit.

Shorter strings are useful because a fast Fourier transform can count solutions without finding them, in time proportional to the number of possible strings. With every mask, then, the solver's work doubles and the time for the total is halved. A fast solver can take on extra work, so we bring in more masks until the total is also fast to compute. Then we subtract the solutions the solver has found, and any that remain belong to the input.

## The solver's saving shrinks by a factor of six

Half of the solver's saving ε is lost to those extra copies. The rest is divided by three because we never run the solver on the whole input. A transform can count triples together only if they are masked alike, so we split the input into pieces that all share the same masks. The best length for a piece works out to *n*<sup>1/3</sup>, and on lists that short the solver's saving is only (*n*<sup>1/3</sup>)<sup>ε</sup> = *n*<sup>ε/3</sup>.

The loss would once have looked unimportant. Under the long-standing conjecture that 3SUM needs essentially *n*² time, the theorem would give the same *n*² for random lists. But Alman and Vassilevska Williams have announced a polynomially faster algorithm, and for each step down in the worst-case exponent, our lower bound for random lists drops six steps. If the worst case ever falls to about *n*<sup>1.83</sup>, the bound will be linear and therefore trivial. All the algorithms we know of are slower than *n*<sup>1.9</sup> (Carmel, building on Chan, Itakura, Ma and Yu, reaches *n*<sup>1.921</sup>), though new methods tend to improve. It is not yet known whether random lists are exactly as hard as the worst ones.

## Random inputs and overcounting in earlier work

The reduction joins two older ideas. Like Beaver, Feigenbaum and Lipton, we surround an input with random ones. They did this to show that polynomials of low degree are as hard to evaluate on average as in the worst case. We also count too much and subtract the excess, as Carmosino et al. do to certify that a list has no solution. In [a companion note](../000076-merkle-puzzles-from-3sum-apsp/README.md), that subtraction makes it possible to base a version of Merkle's puzzles on worst-case 3SUM.

Before the proof, [the paper](3sum-worst-to-average.pdf) devotes five pages to explaining the complete reduction, including some hashing skipped here and the return from XOR to integers, which writes the integers as vectors of digits and tries every possible pattern of carries. A similar reduction, also in the paper, goes from all-pairs shortest paths to finding a triangle of weight zero in a graph with random weights.

The folder [lean](lean/README.md) proves both reductions in Lean with Mathlib, down to the steps of a program and the gates of a circuit. It takes one published result on trust, a bound on matrix multiplication, and only in the reduction for graphs. Without the bound, that reduction is still proved, with a smaller saving in the exponent.
