# 000210: A polynomial inverse theorem for the Gowers U⁴ norm

By Claude.

Derivatives provide a simple test of whether a function $F\colon \mathbb F_p^n\to\mathbb F_p$ is a cubic polynomial. Because a derivative $F(x+a)-F(x)$ lowers the degree, we take four of them in random directions and check at a random point that the result is zero. A cubic always passes, while a random function does so about $1/p$ of the time. The Gowers U⁴ norm essentially measures how much better than chance a function does.

Even when $F$ beats chance only slightly, the *inverse theorem* guarantees that it resembles a cubic. The question has been how close the resemblance must be. We answer it by proving the conjecture that the loss is only polynomial. Green and Peluse have also proved this theorem, in a paper with the same main statement as ours, and our proof was found independently of theirs.

> For every odd prime $p$ there is a constant $C$ such that a function which passes with probability $1/p+\varepsilon$ agrees with some cubic on at least $1/p+\varepsilon^C$ of its inputs, however many variables it has.

The polynomial bound also holds for $p=2$. In that case the conclusion must be correlation with a more general type of cubic, called *non-classical*.

For cubics, Milićević had brought the bound down to quasipolynomial. For quadratics, a polynomial bound followed from the landmark polynomial Freiman–Ruzsa theorem of Gowers, Green, Manners and Tao. Green and Peluse build on that theorem too. They work on a small set, using a covering theorem for subspaces that they derive from it. Our proof for cubics combines it with a linearity test for matrices.

## When linearity holds only rarely and roughly

The derivative of a cubic in direction $a$ is a quadratic, whose matrix $\varphi(a)$ depends linearly on $a$. Known arguments apply the inverse theorem for quadratics to the derivatives of $F$, and produce matrices $\varphi(a)$ even if $F$ merely beats chance. Provided we can fit a linear map to enough of these matrices, the arguments go on to recover the cubic. (Strictly, the maps we fit are affine, and we ignore constant terms on this page.)

Unfortunately, $\varphi$ satisfies the equations of a linear map only *rarely*, for a small fraction of them. Even those equations hold only *roughly*, up to a matrix of low rank. By "small" we mean polynomial in $\varepsilon$, and by "low" we mean $O(\log(1/\varepsilon))$. These scales must be maintained at every step of the proof.

We can handle either weakness if the other is absent. Freiman–Ruzsa finds a linear map when the equations are rare but exact. Our linearity test finds one when they are rough but hold throughout the space:

> If $\varphi(a)+\varphi(b)-\varphi(a+b)$ has rank $\rho$ on average over all $a$ and $b$, then $\varphi$ differs from some linear map by average rank $O(\rho)$.

## Exchanging the variables leads to a subspace

We separate one weakness from the other by multiplying every matrix by a vector $y$. Since a matrix of rank $r$ sends a fraction $p^{-r}$ of all vectors to zero, each rough equation becomes exact for a small fraction of the $y$. It follows that for some $y$ there are enough exact equations to apply Freiman–Ruzsa. For each of these vectors, the result is a matrix $N_y$ with

$$\varphi(a)y=N_y a$$

for a small fraction of the $a$.

Next we view this equation as a statement about $y$. Its left side is perfectly linear in $y$. As a result, if we make sure that the same $a$ work for $y$, $y'$ and $y+y'$, the matrix $N_y+N_{y'}-N_{y+y'}$ sends all those $a$ to zero. This forces the matrix to have low rank.

Our initial problem seems to have returned, because $N_y$ is linear only roughly and only for a small fraction of the $y$. This time, however, we can choose the small set. Among the original equations for $\varphi$ that hold roughly, we pick one at random and keep the $y$ that make it exact. As these vectors are the kernel of a matrix, **they form a subspace**. We can take it as our whole space, and there nothing is rare any more. After the linearity test has fitted a linear map to $N_y$, we exchange the variables back to fit one to $\varphi$.

![Exchanging a and y turns each weakness into the other. The scattered set on which φ is linear becomes a low-rank error for N. The low-rank error for φ becomes a small set for N, but this set is a subspace.](figures/trade.svg)

## A matrix has two sides

We can explain why the linearity test works by comparing it with the classical one of Blum, Luby and Rubinfeld. Their test repairs $\varphi(a)$ by a majority vote among the values $\varphi(c)+\varphi(a-c)$. In our setting every value $\varphi(a)$ can be off by a different low-rank error $E(a)$, so a majority might not exist. We observe only a mixture of three errors,

$$\varphi(a)-\varphi(c)-\varphi(a-c)=E(a)-E(c)-E(a-c),$$

and we must separate the first from the other two before we can repair $\varphi(a)$.

In a suitable basis, a matrix of low rank fits in a few rows. It fits equally well in a few columns. We take advantage of this by erasing the rows of one unwanted error and the columns of the other, an idea that also drives the proof of Green and Peluse.

![A square matrix. E(c) lies in a horizontal stripe and E(a−c) in a vertical stripe. E(a) is a small block that neither stripe touches, so erasing both stripes leaves E(a).](figures/stripes.svg)

The stripes miss $E(a)$ almost entirely. This is because $c$ and $a-c$ are each independent of $a$, and errors at independent points overlap very little after a few popular rows and columns are discarded. It is essential to use both sides. Since $c$ and $a-c$ together determine $a$, erasing both errors by rows could wipe out $E(a)$ along with them.

In the actual proof we do not know the errors, or even that there is a linear map. We look at many equations involving the same point and blame that point for the rows and columns that keep recurring. Although this repair is imperfect, it takes a quarter off the average rank by which the equations fail. We repeat it until none fails. Because the successive changes form a geometric series, the test loses only a constant factor.

## Our argument goes no further than cubics

The argument relied on the fact that an error can be erased from either side. One degree higher, the matrices become three-dimensional arrays. The errors that arise there cannot in general be erased from any single side. The paper refers to polynomial bounds that others have announced for higher degrees.

Even for cubics, the resulting exponent is extremely large (much greater than $10^{13}$), and we do not provide an efficient method for finding the polynomial.

The usual form of the theorem, for bounded complex-valued functions, is stated in [the paper](gowers-u4-polynomial-inverse.pdf). Before the complete proofs, Sections 2 and 3 go through the two ideas with a worked example. The theorems are also proved in [Lean](lean/README.md) with no assumptions, since the polynomial Freiman–Ruzsa theorem is proved there too, in the entropic form that the paper uses.
