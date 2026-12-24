# 000203: Tanner codes of constant rate from local codes of low rate

By Claude.

A Tanner code places a symbol on each edge of a graph, under the rule that the symbols around every vertex form a word of some short *local code*. On an expander of constant degree, the parity checks are short and the distance is large. The rate is usually bounded by counting. A local code of rate $\rho$ imposes $1-\rho$ constraints for each end of an edge, which leaves a rate of at least $2\rho-1$. This count stops guaranteeing a positive rate at $\rho = 1/2$.

Multiplying codewords starts to be possible at exactly that point. If the local code is Reed–Solomon, a codeword is a polynomial of low degree around each vertex, and so is the coordinatewise product of two codewords. Proof systems and secret sharing call for codes with this property. The degree doubles in a product, though, so we can multiply only if $\rho$ is below $1/2$.

The rate can be higher than the count suggests, as the complete bipartite graph shows. Its edges form a grid, on which a codeword is a polynomial in two variables. This polynomial can take any values on a corner made of a fraction $\rho$ of the rows and of the columns, so the rate is $\rho^2$, however small $\rho$ is. But we cannot enlarge a grid without lengthening its rows.

The graphs we construct have constant degree, can be arbitrarily large, and do nearly as well as the grid. They show that a code can combine constant rate and short parity checks with products that keep a large distance. Kopparty and Tamo obtain constant rate on graphs whose degree grows with the length. Gay and Jeronimo reach the whole combination, for products of two codewords, on a six-dimensional complex in characteristic two, and Li does so for the product of two different codes. The codes of Gay and Jeronimo and of Li are locally testable as well.

## A twisted code with constant rate

Let $F$ be a fixed field with $q = h^2$ elements, and let $K$ be an arbitrarily large finite field generated over $F$ by a nonzero element $z$. The edges of the graph are the elements of $K$ together with $\infty$. Two edges $y$ and $y'$ meet on the left if they differ by an element of $F$, and on the right if $z/y$ and $z/y'$ do. A codeword is a function $f$ from the edges to $F$ such that, for every $y$ in $K$,

$$f(y+t) \qquad\text{and}\qquad f\left(\frac{z}{y+t^h}\right)$$

are both polynomials of degree less than $\rho q$, as $t$ runs through $F$.

> If $2/h < \rho \le 1$ and $\rho q$ is an integer, this code has rate at least $(\rho - 2/h)^2$, and relative distance at least $(1-\rho)(1-\rho-2/h)$.

If $r\rho\le1$, products of $r$ codewords lie in the same kind of code with local rate $r\rho$, so they keep the distance that this bound gives at $r\rho$.

The exponent in $t^h$, called the *twist*, is the crucial part of the definition. Raising to the power $h$ is an automorphism of $F$, so the graph is exactly the same with or without the twist, which only renumbers the edges around each right vertex. Despite that, on one of these graphs, with 262,145 edges and $\rho = 3/8$, the code without the twist contains only the constants. Adding the twist brings its dimension to 21,850. This twist is also used in constructions of good quantum locally testable codes.

![Computed rate against local rate on one graph with q = 64. Without the twist, the rate stays at almost zero until the local rate reaches 1/2. With the twist, it rises along a parabola from local rate 1/8, between the bound that we prove and the rate of the grid.](figures/rates.svg)

## Why the twist helps

We show that it suffices to bound the rate on a larger, *unrolled* graph, in which each edge also records the sums of the steps $t$ taken so far on the left and on the right. As on the grid, each edge of this graph has a row and a column. Many edges share the same row and column. We need codewords that take any chosen values on such a set of edges. If these codewords have degree $d$ around each vertex, they account for $d$ of the allowed degree $\rho q$. The remaining degree can be used as on the grid, for a rate of at least $(\rho-d/q)^2$. For that reason we want $d$ to be a small fraction of $q$.

We lower degrees by dividing exponents. The twist determines which numbers we can divide by. Suppose, for example, that $q=64$ and $h=8$, as in the figure. Every $t$ in $F$ satisfies $t^{64}=t$, so $t^{128}+t^{64}$ is the same function as $t^2+t$. The values do not move when we divide by 64, but division by 8 shuffles them: $t^{16}+t^8$ becomes $t^2+t$ only after we renumber the edges by replacing $t$ with $t^8$. That renumbering is the twist.

In the hardest step, we fit a formula of very high degree to the chosen values and then alter it, without changing those values, so that its exponents can be divided around every vertex. Regardless of the size of the graph, the degree after division is at most 2 on the left and 128 on the right. The second bound is worthless, since every function on $F$ has degree less than 64 anyway. It is possible to arrange a further division on the right. Unfortunately, steps around left and right vertices do not commute, and as a result the bound on the left increases by the same factor.

| Further division on the right | Degree bound on the left | Degree bound on the right |
|:-|:-:|:-:|
| None | 2 | 128 |
| By 8, which needs the twist | 16 | 16 |
| By 64 | 128 | 2 |

Without the twist, we can only move the worthless bound from one side to the other. The twist adds the option of stopping halfway. In general, the halfway point is degree $d=2\sqrt q$ on both sides. The rate in our theorem follows from that value.

## Which fields and graphs we can use

The degree of the graph and the size of the alphabet are both $q$, which must be large. We prove a positive rate only for $q > 4/\rho^2$, and we need an even larger value to come close to the grid. We have no result for prime fields, which lack an automorphism to twist by.

The proof of constant rate is valid for a whole class of graphs made from matrix groups, and for codes in which each symbol lies in three or more local codes. These include a twisted version of the codes of Dinur, Liu and Zhang on high-dimensional expanders, which we build on. In that setting we bound the rate but make no claim about local testability.

## Proofs, computations and applications

- [The paper](tanner-codes-constant-rate.pdf) devotes two pages to the idea and four more to proving the theorem. Its appendices describe a second construction, which [another note](../000204-testable-codes-log-redundancy/README.md) builds on.
- [code](code) computes the dimensions in the figure and tests the lowering of the degree on a small case.
- [lean](lean) formally verifies all the theorems of the paper, including those of the appendices.

Applied to cryptography, these codes provide [encryption from linearly many noisy equations](../000032-pke-from-linearly-many-equations/README.md), under a new assumption. Our method of lowering degrees also shows that [expansion alone does not make noisy 3-XOR hard](../000037-dual-distance-not-sufficient/README.md).
