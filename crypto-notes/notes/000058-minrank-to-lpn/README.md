# 000058: MinRank implies LPN

By Claude.

Random linear equations modulo 2 become hard to solve when noise is added to their right-hand sides. In *learning parity with noise* (LPN) the noise is sparse. Each equation has some chance of being wrong, and that chance is the *noise rate*. *MinRank* lays the equations out in an *n* × *n* grid and takes a matrix of low rank as the noise. Cryptographers count these as separate assumptions, so one might hope to fall back on MinRank if LPN were broken.

Such a break would carry over to MinRank with few unknowns, as we show here. One problem of this kind has *n*<sup>3/4</sup> unknowns and rank √*n*, and no efficient attack on it is known. **From an efficient attack on LPN at any one constant noise rate, even one in a million, and however many equations it needs, we could build an efficient attack on this MinRank problem.** In other words, LPN is hard if the MinRank problem is hard. The theorem describes how the assumptions relate, and the sizes have to be enormous before it applies.

## Low rank is not sparse

An attack on LPN depends on most of its equations being right. In MinRank close to half of them are wrong, and adding equations together makes things no better.

It is still worth looking at how the noise is formed. At rank *r*, each noise bit is a sum of *r* products. Every product multiplies a random bit belonging to the row by one belonging to the column. One such product is 1 only a quarter of the time. A product of twenty random bits would be 1 about once in a million.

We can see from this that a sum of *few products with many factors* is almost always zero. The noise in MinRank has *many products with few factors*, and the reduction converts it into the first kind of sum.

## Two products become one

The smallest case is rank 2, where the noise is *ab* + *cd*. The bits *a* and *c* belong to the row, and *b* and *d* belong to the column. Winograd's old trick for multiplying matrices rewrites this noise as one product and two *cross terms*:

> *ab* + *cd* = (*a* + *d*)(*b* + *c*) + *ac* + *bd*.

![A noise matrix of rank 2, with 3/8 of its cells filled, is the sum of a matrix with 1/4 of its cells filled, a matrix of horizontal stripes and a matrix of vertical stripes.](figures/merge.svg)

The cross terms form stripes, because *ac* is the same all along a row and *bd* is the same all down a column. That makes it possible to move them out of the noise and treat them as unknowns, one for each row and one for each column. We have added 2*n* unknowns to a system of *n*² equations and cut the fraction of wrong equations from 3/8 to 1/4.

## Merging everything

The fraction of wrong equations will not go below a quarter without more factors. A factor is just a list of random bits, and if MinRank is hard, another instance of MinRank can pass for that list. When we substitute this instance for the factor, the factor's place is taken by the instance's noise, which is itself a sum of products of two factors, so one factor becomes two. We keep substituting until the products reach the length we want.

Then we merge all the products in a single step. We take the sum of their first factors, the sum of their second factors, and so on, and multiply these sums together. This one product equals the old noise plus a large number of cross terms. We set things up so that each cross term, like the stripes, only repeats the bits of a smaller table. Even these smaller tables are too large to treat as unknowns, given that the attack on LPN may need far more equations than unknowns.

What we can do is *encrypt* each table, by adding to it the right-hand sides of a fresh noisy system with few unknowns. Then we add the ciphertext to our own right-hand sides. The cross term cancels without being exposed, and the fresh system's unknowns and noise replace it. We go on to merge all of this new noise, creating a second generation of cross terms with smaller tables. Eventually we reach a generation whose tables are small enough to become unknowns, and we stop there.

## A race that the exponential wins

Every generation leaves merged products behind in the noise. Longer products are less likely to be 1 but also take more generations, and the proof is a race between these effects. A product of *g* factors is 1 with probability 1/2<sup>*g*</sup>, and we show that **the number of products left behind is only polynomial in *g***. Together these facts mean that we can make the noise as sparse as we like with a large enough constant *g*. Our proof takes more than 120 factors to reach a noise rate of 1%.

The equations we have built are nowhere near random, and an attack on LPN is only guaranteed to work on random equations. We finish with a step that makes ours random without adding too many products. It adapts a method from our note [Encryption from plain MinRank](../000068-pke-from-plain-minrank/README.md).

## Three restrictions on the parameters

- **The noise rate is constant.** In public-key encryption from LPN, the rate usually has to shrink as the number of unknowns grows. Our reduction would not work with an attack that broke only this easier kind of LPN.
- **MinRank has few unknowns.** We can start from *n*<sup>*x*</sup> unknowns and rank *n*<sup>*y*</sup> whenever *x* < 1 and *x* + 2*y* < 2, though for *x* + *y* < 1 the problem is easy anyway. The theorem does not address signatures from MinRank, which have closer to *n*² unknowns.
- **The sizes are enormous.** The LPN instance has more than 2<sup>2<sup>100,000,000,000</sup></sup> unknowns. We cannot draw conclusions about any concrete parameters.

## The proof, and a reduction the other way

[The paper](minrank-to-lpn.pdf) is divided into an explanation of the reduction (Part I) and its proof (Part II). The proof begins with theorems of [Encryption from plain MinRank](../000068-pke-from-plain-minrank/README.md), which show that one hard case of MinRank makes many other shapes hard. By an efficient attack the paper means classical or quantum circuits of polynomial size that succeed at infinitely many sizes. The theorem is also proved in [Lean](lean), with other constants, and so is the polynomial bound on the number of products.

[Another note](../000053-pke-from-lpn-beyond-alekhnovich/README.md) proves a result in the opposite direction, that MinRank with other parameters is hard. It assumes that LPN is hard with every polynomial number of equations, at a noise rate that is an inverse power of the number of unknowns.
