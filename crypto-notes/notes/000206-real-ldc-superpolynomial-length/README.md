# 000206: Linear locally decodable codes over the reals have superpolynomial length

By Claude.

Locally decodable codes store a message of *k* symbols in *n* positions. A decoder can recover any one symbol by querying just a few positions, even after 1% of all the positions have been corrupted. Can the length *n* be polynomial in *k* while the number of queries stays constant? For three or more queries, the published constructions greatly exceed that length, whereas the published lower bounds are small polynomials.

We show that a constant number of queries rules out polynomial length for linear codes whose symbols are arbitrary real or complex numbers, to be recovered exactly.

> **Theorem.** Fix *q* ≥ 2. A linear code over ℝ or ℂ that is locally decodable with *q* queries, from a constant fraction of errors, has length *k*<sup>*t*</sup>, where *t* = Ω((log *k*)<sup>1/(*q*−1)</sup> / log log *k*).

For three queries the exponent grows at least roughly like √log *k*. Woodruff proved an exponent of 2, over every field. We improve on it only asymptotically, since our constants delay any gain until log *k* exceeds 2<sup>48</sup>.

In outline, we argue that a decoder can work only if its queries nearly cancel, and that so much cancellation is impossible in a short code. The argument depends on lengths and angles, so it does not apply to codes over finite fields.

## Decoding is cancellation

We illustrate with a very long code that has two queries. It stores all 2<sup>*k*</sup> sums ±*x*₁ ± *x*₂ ± … of the message symbols. The decoder for *x*₃ queries a random sum and subtracts the one that differs from it only in the sign of *x*₃:

(*x*₁ − *x*₂ + *x*₃ + *x*₄ − *x*₅) − (*x*₁ − *x*₂ − *x*₃ + *x*₄ − *x*₅) = 2*x*₃.

The two sums are almost identical and cancel except for a small remainder, which is the answer.

This way of decoding is unavoidable in any linear code. Identify a position with its vector of coefficients, in a space with one axis for each message symbol. Decoding a symbol means combining a few of these vectors into one that points along its axis. The queries for each symbol must range over a constant fraction of all the positions if they are to avoid the errors. Queries that range this widely reuse the same position for a large number of symbols. No vector can be close to that many axes, so the queried vectors are nearly perpendicular to the very axis they must produce. Their only way of producing it is to nearly cancel.

## A short code has no room to turn

We continue with two queries, where cancelling means being nearly parallel. This case already has a known exponential bound, but it shows the idea most clearly.

Follow a random walk that steps from each position to one queried together with it. The vector turns by a tiny angle with every step. The code above is long enough for the vector to turn right around as the walk crosses it. Imagine instead a code whose length is only *k*<sup>10</sup>. The walk has about *k* choices per step, enough to get anywhere in ten steps or so if the code is well connected. Ten tiny turns still amount to a tiny angle, so almost all the vectors must lie in one narrow bundle.

Next, shrink space along the bundle until the vectors fan out.

![On the left, a narrow bundle of long vectors. Two of them are queried together, and their difference is short and perpendicular to the bundle. On the right, space has been shrunk along the bundle. The vectors form a wide fan, and the difference is unchanged.](figures/shrink.svg)

Linear relations are preserved under a linear map, and most of the axes barely change when one direction out of *k* is shrunk. The fan therefore decodes almost as the bundle did, with the same pairs of queries. This contradicts our conclusion a moment ago that any vectors which do so must form a narrow bundle.

If the code is not well connected, we first cut it into pieces that are connected well enough. The shrinking then involves a few directions in each piece, far fewer than *k*.

## Three queries make a Venn diagram

Three vectors can cancel without forming a bundle. Suppose that each position is the difference of two long vectors, plus a tiny vector *z* unique to that position. The decoder adds three positions whose long parts are *p* − *r*, *r* − *s* and *s* − *p*. The directions of *p*, *r*, *s* and the three *z*'s are assumed to be unrelated. The long vectors of the code may fill the space, so shrinking all of them together is not an option.

![A Venn diagram of three queries, p − r + z₁, r − s + z₂ and s − p + z₃. The long vectors p, r and s each lie in the overlap of two circles. Each tiny vector z lies in one circle alone.](figures/venn.svg)

Nevertheless, this design for a code cannot work either. The three vectors in a position are the same for every symbol it helps to decode, which forces them to be nearly perpendicular to most of those axes. Typically, then, all six vectors in the diagram miss the axis being decoded. When a few vectors miss an axis and are nearly perpendicular to each other, no combination of them produces it.

The bulk of the proof shows how to find a diagram like this in any short code, with a small subspace in each region. We cut the code into pieces differently for each set of queries. Inside each piece, we shrink only the few directions that those queries share there. A sizeable correlation left between two regions would allow a random walk to find yet another shared direction, the way it found the bundle. The subspaces are small because the walks are short.

## A limit on matching vector families

Codes of subexponential length with constantly many queries can be built from *matching vector families*. A family consists of two lists of vectors in ℤ<sub>*m*</sub><sup>*d*</sup>, such that the *i*th vector of one list is orthogonal to the *j*th of the other exactly when *i* = *j*. The modulus *m* is fixed and has two or more distinct prime factors, like 6. Every family also defines a code over ℂ with *m* queries and length *m*<sup>*d*</sup>, and through that code the theorem, with *q* = *m*, limits the length of the lists to exp(O((*d* log *d*)<sup>1−1/*m*</sup>)). The limit of Bhowmick, Dvir and Lovett, exp(O(*d* / log *d*)), has an exponent almost linear in *d*. In special cases, counting collisions among sums of the vectors gives the stronger limit exp(O(√(*d* log *d*))). This limit is proved by Aggarwal and Obremski, and by Saraogi, when the inner products take only three values, and by Peng and Wu for all families modulo 6.

Our bounds do not come close to the known constructions, either for codes or for families. [The paper](real-ldc-superpolynomial-length.pdf) leads up to its complete, self-contained proof with about four pages that explain the argument. The theorem and the limit on matching vector families are also proved in [Lean](lean/README.md), with no further assumptions.
