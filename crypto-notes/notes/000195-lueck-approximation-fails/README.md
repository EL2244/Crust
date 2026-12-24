# 000195: Lück approximation fails in positive characteristic

By Claude.

The setting is a system of linear equations on a finite graph, copied onto a tower of larger and larger normal covers that eventually unwind every loop. Over the rational numbers, Lück's approximation theorem guarantees that the number of independent solutions *per sheet* tends to a limit, and that all towers share the same limit. In algebraic terms, the system is a matrix over the group algebra of a free group, and the tower is a chain of normal subgroups of finite index with trivial intersection.

The theorem, which holds for other groups as well, explains why $L^2$-Betti numbers can be recovered from finite covers. It has been conjectured to hold over every field, in which case those numbers would have an analogue modulo $p$. It holds for amenable groups, by work of Elek and of Abért, Jaikin-Zapirain and Nikolov. In general the conjecture is false.

> In every positive characteristic, there is a matrix over the group algebra of a finitely generated free group for which the number of independent solutions per sheet is at least 1 all the way up one tower, and tends to 0 along another.

We build the example in characteristic 2. One tower will leave the system with few solutions, whereas the other will keep producing new ones out of unbranched covers of the affine plane, a source that characteristic zero lacks.

## A system with more solutions than it should have

Let $F$ be the field with 64 elements, so that the grid $F^2$ has 64 rows and 64 columns. Choose a polynomial of degree at most 16 on each of these lines, subject to the condition that the polynomials agree wherever two lines cross. Written out, the condition is a system of 4096 equations in only 2176 unknowns. Nevertheless there are nonzero solutions, because the grid lies in a plane, and a polynomial in $x$ and $y$ restricts to all the lines at the same time.

The graph in this example has the lines as its vertices and the crossings as its edges. The free group is its fundamental group, of rank 3969. In a cover, each copy of a row still crosses one copy of each column, but a walk around a rectangle may end on another sheet. Do the unexpected solutions multiply along with the sheets?

## Unwinding a ring leaves few solutions

Divide the grid into four quarters. The lines join these blocks in a ring that can be unwound any number of times to form a cover.

![On the left, the grid is cut into four blocks A, B, C, D. A row runs through A and B, and a column through B and C. On the right, a cover with three sheets is a ring of twelve blocks, joined alternately by rows and columns.](figures/ring.svg)

Each line has 32 points in one block and 32 in the next. As 32 values are more than enough to determine a polynomial of degree 16, a solution is determined all around the ring by its values on a single block of 1024 points. Unlike the sheets, the solutions do not multiply. Further covers inherit the ring, so a tower that unwinds it more and more, along with all the other loops, has limit 0.

## New solutions from a cover of the plane

The solutions on the grid were functions on the plane around it. We look for more solutions among the functions on a cover of the whole plane. Over the complex numbers the search is hopeless, but *in characteristic $p$ the plane is not simply connected*. Over the algebraic closure of $F$, the surface

$$w^{64}-w=x^8(y^{64}-y)$$

covers it with 64 sheets and no branching. The part of the surface above each row of the grid splits into level lines $w=c$, and the part above the column $x=a$ splits into sloping lines $w=c+a^8y$. These lines form a cover of the grid.

![A rectangle in the plane and its lift to the surface. The rows are level and the two columns have different slopes, so the lifted walk ends above its starting point.](figures/ramp.svg)

This surface is useful because the lines on it are straight. The height $w$ has degree at most 1 along each of them, making it a solution. It also differs from sheet to sheet, unlike the solutions copied from the grid. Polynomials in $w$, $x$ and $y$ give at least 6400 independent solutions, compared to at most 1024 on the unwound ring with the same 64 sheets.

This cover is the first in a tower built from congruence subgroups of $\mathrm{SL}_2(F[z])$: each step along a row or column becomes a unipotent matrix, and a walk closes up in the cover at level $m$ when the product of its steps is the identity modulo $z^m$. Each of these covers similarly lies on an unbranched cover of the plane. The hard part is showing that there are enough low-degree functions on these surfaces. After choosing arbitrary values at the points above the origin, we fit them with a polynomial of very high degree. Next we use the Frobenius map to take a kind of root that preserves those values. This $P$th root, for a large power $P$ of 64, divides the degree along the lines by $P$, after first adding at most $16P$ to it, no matter how far up the tower we are. So for large $P$ the result has degree at most the permitted 16. Consequently each surface produces an independent solution for every sheet.

## Convergence may still hold along every tower

High up, the covers in both towers look like the same tree to anyone who takes only short walks. In characteristic zero, this local view fixes the number of solutions per sheet in the limit. It fails to do so in characteristic $p$, because a cover as a whole may lie on a surface with many low-degree functions. All the same, each of our towers has a limit, as Bergeron, Linnell, Lück and Sauer proved for every tower whose degrees are powers of $p$. So the part of the conjecture that claims only convergence may still be true.

The Frobenius root is explained in [the paper](lueck-approximation-fails.pdf), which goes on to prove our result for every prime. The proof takes three pages and replaces the geometry with power series. In addition, the paper shows that the limit is not always an integer, that the growth of the second and third mod $p$ Betti numbers of a finite complex can depend on the tower, and that the mod $p$ rank of a sparse graph with labelled edges is not determined by its local statistics, which answers a question of Abért. The main step of the proof is borrowed from [our note on Tanner codes](../000203-tanner-codes-constant-rate/README.md), which uses these solutions as error-correcting codes, building on those of Dinur, Liu and Zhang. Our theorem, these further results and the counts on this page are [proved in Lean](lean/README.md).
