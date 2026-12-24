# 000212: Fröberg's series is a lower bound in every degree

By Claude.

When 20 homogeneous quadratic equations in 14 variables are each multiplied by every monomial of degree 3, they become 11,200 linear equations in the 8,568 monomials of degree 5. It looks as if this many equations should eliminate all the monomials. However, any two of the quadratics satisfy *fg* = *gf*, and multiplying these identities by a variable produces 2,660 dependencies. Taking those into account, we expect Gaussian elimination to leave 8,568 − 11,200 + 2,660 = 28 independent monomials.

A similar count for equations of degrees *d*₁, …, *d*<sub>*m*</sub> in *n* variables predicts how many monomials are left in every degree. The predictions are the coefficients of

> (1 − *z*<sup>*d*₁</sup>) ⋯ (1 − *z*<sup>*d*<sub>*m*</sub></sup>) / (1 − *z*)<sup>*n*</sup>

as long as these stay positive, and zero from then on. Together the predictions form *Fröberg's series*. Fröberg conjectured in 1985 that it is exact for generic equations, and cryptographers use it to estimate the cost of algebraic attacks.

Special equations can leave more by having further dependencies. It is not clear from the count whether any equations can leave fewer. The 2,660 dependencies may overlap, and if they do, we have added back too much. In higher degrees there are ever more corrections, of both signs. We prove that no equations leave fewer than predicted, a statement known as the *weak Fröberg conjecture*.

> **Theorem.** Over any field, any homogeneous equations leave at least as many monomials in every degree as Fröberg's series predicts.

## Comparing the best system with its derivative

We sketch the idea for *n* or more quadratics. In each degree where the prediction is positive, a system has a *ratio*, namely what it leaves divided by what is predicted. The ratios begin at exactly 1 in degree 0, and we need to show that they are all at least 1.

If you differentiate Fröberg's product, you find an identity with no minus signs. It expresses the prediction for degree 4, say, as a positive combination of the predictions for degrees 0 to 5. We imitate this with the equations themselves. From any system we build a new system, called its *derivative*, that has as many variables and equations. What the derivative leaves in degree 4 is at most the same combination of what the original leaves. Put another way, **the derivative's ratio is at most a weighted average of the original's ratios,** up to the next degree.

Among the systems with the given numbers of variables and equations, the *best* system is the one with the lowest ratios. If its ratios ever dropped, there would be a peak just before the first drop. The average would be lower than this peak, so in that degree the derivative would be even better than the best system.

![Imagined ratios of the best system rise from 1 in degree 0 to a peak in degree 4, and drop in degree 5. Their weighted average, which bounds the derivative's ratio in degree 4, lies below the peak.](figures/ratios.svg)

The best ratios therefore never drop. Having started at 1, they stay at least 1.

## The derivative needs matrices

Fröberg's series for our example begins 1 + 14*z*, counting the constant 1 and the 14 variables, so its derivative begins with 14. A system that imitates this needs 14 monomials of degree 0, but polynomials have only one.

A *vector* of polynomials, though, has one in each coordinate, so we can always get more by taking longer vectors. That is our reason for allowing the equations to be *matrices* of quadratics acting on such vectors. We count what these equations leave per coordinate. The argument above takes place among systems of commuting matrices in which *n* of the quadratics are squares of the variables. This is possible because every quadratic is the square of a matrix of linear forms, so *n* of them can serve as the variables. The "best system" is a limit of such systems. We extend the bound to ordinary systems by showing that they do no better.

For equations of arbitrary degrees we need a second, longer argument. It adds the equations one at a time, which needs a matching upper bound as well. We prove that upper bound for matrices: suitable commuting complex matrices come arbitrarily close to the series in every degree. The rest of Fröberg's conjecture asserts that ordinary polynomials can attain the series. We do not prove that part.

## The degree of regularity in algebraic attacks

The first degree in which nothing is left is the *degree of regularity*. For equations that are not homogeneous, the definition applies to their top-degree terms. Estimates for Gröbner basis attacks over large fields assume that Fröberg's series predicts this degree correctly. The theorem gives one side of that assumption: no system, structured or not, has a lower degree of regularity than predicted.

Boolean systems, where *x*² = *x*, have a different series. For *n*/2 or more quadratic equations, we prove that this series is again a lower bound. For a single equation it need not be one, as an example of Hodges, Molina and Schlather shows.

These results do not make a system hard to solve, since easy systems satisfy the theorem like any others. By finding new equations when top terms cancel, an attack can finish far below the degree of regularity. The HFE cryptosystem was broken that way, and the low "degree of regularity" reported for it is a different quantity with the same name. For heavily overdetermined random systems of Boolean quadratics, [another note](../000093-no-early-degree-falls/README.md) shows that this does not happen much below the predicted degree.

## Where the bounds are proved

- The complete proofs are in [the paper](weak-froberg-conjecture.pdf), which leads up to them by working through the arguments for quadratics and for arbitrary degrees on the example above.
- The theorem, the Boolean bound, their consequences for the degree of regularity, and the fact that matrices come arbitrarily close to the series are proved formally in the [lean](lean) folder.
- Scripts in [code](code) recompute the numbers in the examples and produce the figure.
