# 000076: Merkle's puzzles from worst-case 3SUM and shortest paths

By Claude.

Merkle's puzzles are the oldest key exchange. Alice and Bob each do *M* work, and they make an eavesdropper do *M*². The proof assumes a random oracle. This note drops the oracle and gets a smaller gap from an ordinary problem in algorithms.

The problem is *3SUM*. Given three lists of *N* integers of *O*(log *N*) bits, can we pick one from each to make a total of zero? The textbook algorithm answers in time *N*². **If every algorithm, randomized or not, needs time *N*<sup>1.9</sup> on some inputs of each size, then an explicit version of Merkle's protocol takes time at least *M*<sup>1.66</sup> to break.** We can change 1.9 to any exponent *τ* between 1.75 and 2 and still have a polynomial gap: for every *E* below (5*τ* − 8)/(*τ* − 1), the protocol with tables of a suitable size takes time at least *M*<sup>*E*</sup> to break. There is a similar theorem for all-pairs shortest paths on *n* vertices, with integer weights of *O*(log *n*) bits. It needs hardness above *n*<sup>2.865</sup>, and hardness *n*<sup>2.95</sup> makes breaking the protocol take time at least *M*<sup>1.34</sup>.

Since these problems are solvable in polynomial time, cryptography built on them might exist even if P = NP. But earlier key exchanges from problems like these had to assume that *random* inputs are hard. We assume hardness only in the worst case. Ball, Rosen, Sabin and Vasudevan asked whether such an assumption gives even a function that is polynomially harder to invert than to compute.

## A shared secret from a public table

The protocol is slightly simplified on this page. We switch from integers to bit strings, so "sum" means XOR from this point on.

A *table* consists of three arrays of strings, *A*, *B* and *C*. Any two positions *i* and *k* identify a *triple* *A*[*i*], *B*[*k*], *C*[*i* ⊕ *k*]. Arrays of length *M* have *M*² pairs of positions, and that many triples.

Alice publishes a random table. She secretly picks about *M* of its triples and publishes a list of their sums. Bob tries about *M* triples for himself. By the birthday paradox one of his sums is on her list. He announces which sum it is, and the triple behind it is their shared secret.

So an eavesdropper, whom we call Eve, is an algorithm for finding a triple with a given sum in a *random* table. The proof has to use her to solve an input that is in no way random.

## Eve finds only wrong answers

Standard hashing maps any input to a table *W*. Each string is stored at a position given by a random linear hash of itself, so three strings with sum zero sit at the positions of a triple. A solution is then a triple of *W* with sum zero. We make *W* random by adding a random table *R* as a *mask*. Eve can then find the zero sums of *W* ⊕ *R*. But the solutions are the zero sums of *W* itself, and the mask has hidden them from her.

Her answers are still worth having. Call a triple a *candidate* if its sum in *W* is either zero or equal to its sum in *R*. In the first case the candidate is a solution. Candidates in the second case are *false positives*, and Eve finds exactly these.

| Triple | Sum in *W* | Sum in *R* | Sum in *W* ⊕ *R* | |
|:-|:-|:-|:-|:-|
| 1 | 110 | 101 | 011 | |
| 2 | 011 | 011 | **000** | a false positive: Eve finds it |
| 3 | 101 | 010 | 111 | |
| 4 | **000** | 100 | 100 | a solution: Eve sees nothing |

We put Eve to work listing the false positives, and ask her many times in fresh disguises to make sure that she gets them all. If we can also *count* the candidates, the rest is subtraction. The example above has two candidates. Eve lists one, so the other must be a solution.

## Why candidates are easy to count

A solution must have sum zero, but a candidate may also have the mask's sum. A check that allows two values has one bit less to examine. With several masks we allow every combination of their sums, so each mask doubles the allowed values and takes off another bit. Eventually we are down to checking that short fingerprints of the three strings add up to zero. Zero sums of *short* strings are quick to count with a Fourier transform, which does not have to find them. (In the real protocol Alice lists fingerprints of her sums, so that Eve's task matches.)

A transform can handle many triples at once only if they have the same allowed values. So we break the input into small tables, called *pieces*, and give them all the same masks. Then one transform handles the first triple of every piece, another the second, and so on. The picture puts the counting and the listing together.

![The triples of the input, drawn twice as a grid of sixteen pieces. On the left, Fourier transforms count eight candidates. On the right, Eve lists seven false positives. The difference is the solution.](figures/count-and-list.svg)

The resulting algorithm solves the worst case faster as Eve gets faster. If her time is only *M*<sup>1.66</sup>, then the algorithm's time is below *N*<sup>1.9</sup>, and the assumption is false.

Carmosino, Gao, Impagliazzo, Mihajlin, Paturi and Schneider came up with the idea of counting and subtracting. They ask an all-powerful prover for the false positives. The masks turn that prover's job into random puzzles, which an eavesdropper can solve.

## The gap is limited and may shrink

The assumption could prove to be wrong. It was long conjectured that 3SUM needs essentially *N*² time, but Alman and Vassilevska Williams have announced polynomially faster algorithms for it and for shortest paths. Carmel has announced a 3SUM algorithm running in time *N*<sup>1.921</sup>, based on work of Chan, Itakura, Ma and Yu. No algorithm known to us reaches *N*<sup>1.9</sup>. Still, new algorithms tend to improve, and each improvement narrows the gap that the theorem can give.

Eve can try every possible secret, so the gap is no larger than Merkle's. Give her a quantum computer with random-access memory, and the gap closes altogether. The bound that we prove on her advantage in guessing a key bit is polynomially small, but not negligible. The proof is also asymptotic, and guarantees nothing at any size that a computer could run.

## The reduction on paper, in Lean and in code

- [The paper](merkle-puzzles-from-3sum-apsp.pdf) opens with about eight pages on the reduction and the attacks (Part I), and continues with the exact protocols and the proofs (Part II).
- The results for 3SUM and for shortest paths are proved formally in [lean](lean/README.md), at the level of the gates of a circuit and the steps of a program. The formalization assumes a single published result, a bound on matrix multiplication, and uses it only to obtain numerical exponents for graphs.
- [code](code) demonstrates the counting, listing and subtracting on a toy input.
