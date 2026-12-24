# 000077: Key agreement from finding a triangle

By Claude.

The fastest known method for deciding whether a dense graph on *n* vertices contains a triangle is still the one from the 1970s: square the adjacency matrix. It runs in time *n*<sup>ω</sup>, where ω is the exponent of matrix multiplication, a number somewhere between 2 and 2.38 (an upper bound of 2.25 has been announced). This note proves that at least one of the following is true.

1. ω = 2, so matrices can be multiplied almost as fast as they can be read.
2. A triangle can be found polynomially faster than matrices can be multiplied.
3. Alice and Bob can agree on a secret bit in public, by a protocol that takes polynomially longer to break than to run.

Either of the first two would be a breakthrough in algorithms. The third is security in the sense of Merkle's puzzles, which take *M* work for the parties to run and *M*² for Eve, the eavesdropper, to break. Our gap is much smaller, below *M*<sup>1.19</sup>, and appears only at sizes vastly beyond anything practical. It is of interest because so little is assumed. Merkle assumed an ideal hash function, whereas we need nothing more than *worst-case* hardness: that some graphs are hard, however rare they may be. Triangles can be found in polynomial time, so the assumption might hold even if P = NP.

## Agreeing on an index by comparing values

Alice publishes three random *s* × *s* matrices *X*, *Y* and *Z* over a large finite field. The *value* of an index *i* is the *i*-th diagonal entry of the product *XYZ*, plus a public random offset. The *s* values are all publicly computable, but each one takes effort.

Alice secretly picks about √*s* indices and sends only their values. Bob makes his own selection of about √*s* indices and computes their values. By the birthday paradox he finds one of his values on her list, and he points to it. The index behind that value is known to them both and becomes the source of their bit.

Eve sees the value and wants the index. A straightforward attack computes all *s* values. Each costs *s*² in schoolbook arithmetic, so her work is *s*³, against *s*<sup>2.5</sup> for the parties. Fast matrix multiplication reduces her work to *s*<sup>ω</sup>, but the parties benefit as well and keep their lead as long as ω > 2. The parties' exponent is at least 2, so Eve's exceeds theirs by a factor of at most ω/2, which is below 1.19. A security proof has to show that she has no shortcut.

## Eve can find a triangle

We are given an arbitrary graph with a triangle in it. Standard tricks bring us to the case where it has exactly one, and where its vertices fall into three classes that each contain a corner of the triangle. Let *x*, *y* and *z* be the adjacency matrices between the classes. The diagonal of *xyz* counts the triangles through each vertex of the first class, so it looks like this:

> 0 0 0 0 0 **1** 0 0

We know this much before multiplying anything. Only the position of the 1 is missing. Locating it means finding the index of a known value, the very problem Eve solves. We pose it to her as a fake conversation: Alice lists some 0s and the 1, and Bob points to the 1. If Eve breaks the protocol, we learn a corner of the triangle from her.

Of course, Eve is not guaranteed to succeed unless the conversation looks random. The 0s and the 1 are easy to disguise. The matrices need a disguise too, so we add a random *mask* to each and publish *x* + *U*, *y* + *V* and *z* + *W*. Their product is *xyz* plus *cross terms*, such as *Uyz*, which corrupt the diagonal we knew. The real protocol provides for this by adding a public random offset to each value. In the fake conversation, we choose the offsets to cancel the cross terms.

Unfortunately, we must compute the cross terms before we can cancel them. That takes a matrix multiplication, which would have let us find the triangle ourselves.

## Use the same masks every time

Divide each class into *k* blocks of *s* vertices. The blocks form *k*³ triples, each with its own small adjacency matrices *x*, *y* and *z*, and the triangle lies in one of the triples. We run Eve on every triple, **always with the same three masks**. It is safe to reuse a one-time pad here because she starts from scratch each time. The matrices she sees in any one run are perfectly random.

The cross term *Uyz* shows the benefit. The mask *U* is fixed and *y* depends on only two of the three blocks, so there are just *k*² different products *Uy*, each shared by *k* triples. The remaining multiplication by *z* is cheap, since we want only the diagonal. The other cross terms each contain a mask as well, so the trick works for all of them.

![A cube of 4 × 4 × 4 small cubes, one for each triple of blocks. The 16 products Uy sit on its front face, and each is shared by the row of four triples behind it.](figures/cube.svg)

If Eve has a shortcut that runs in time *s*<sup>β</sup> for some β < ω, we save time overall.

| Task | Time | |
|:-|:-|:-|
| Multiplying the whole graph's matrices | *k*<sup>ω</sup> · *s*<sup>ω</sup> | the time to beat |
| Computing all the cross terms | *k*² · *s*<sup>ω</sup> | less, if ω > 2 |
| Running Eve on all the triples | *k*³ · *s*<sup>β</sup> | less, once we choose *k* to be a small enough power of *s* |

Shared masks make it less work to hide a graph than to search it. It follows that if Eve is quick on *random* conversations, she finds a triangle in *any* graph, faster than matrices can be multiplied.

## Limits of basing security on triangles

If ω = 2, as has often been conjectured, Eve is as fast as the parties. (A lower bound for arithmetic circuits that matches the announced 2.25 has also been announced, but our ω allows algorithms of any kind.) Our ω is that of matrices over the field with two elements, where the known upper bounds hold as well. A new algorithm for triangles would be less damaging. The proof can accommodate a slightly faster one, and we do not know that even a much faster one would break the protocol.

Eve is passive and classical, and her advantage over a blind guess is polynomially small but not negligible. Security is proved for infinitely many sizes of the matrices. For security at every large size, one has to assume that triangles are hard to find at every large size.

## Where to read and check the triangle reduction

- [The paper](key-agreement-from-triangle-detection.pdf). Part I, about eight pages long, is an account of the reduction and its limits. In Part II the reduction is proved for any small pattern and applied both to triangles and to cliques of four vertices.
- [code](code) demonstrates the reduction on a toy graph and checks the paper's numerical bounds on matrix multiplication.
- [lean](lean) formally proves the theorems, for Boolean circuits and for programs, together with the appendix's bounds on matrix multiplication.

Ball, Rosen, Sabin and Vasudevan asked for cryptography from worst-case problems in P, and Nogler, Sheffield and Xi suggested hiding an index among the entries of a matrix product. The paper's Section 6 has more on related work.

For larger gaps, see [a companion note](../000076-merkle-puzzles-from-3sum-apsp/README.md), where a different reduction starts from problems about numbers such as 3SUM.
