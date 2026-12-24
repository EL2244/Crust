import PolynomialFactoring.NeverStuck
import PolynomialFactoring.RunningTime
import PolynomialFactoring.Schemes.ConstantWidth

/-!
# Factoring in time `n ^ O(log log n)`

The paper's proof has two halves, which share only the notion of a closed configuration. A third part proves the known
consequence of the generalized Riemann hypothesis that the paper cites.

**The algorithm** (`RunningTime`; Section 9). At width `w` it takes time polynomial in `n ^ w` and `log q`, and it
finds a factor unless it reaches a closed configuration.
* `Arithmetic`: computing with polynomials, and splitting a set of roots that a given polynomial permutes. Only this
  step needs nonresidues.
* `Algorithm`: computing with sets of tuples of unknown roots, and the three rules: counting, permutations and
  recursion.
* `Berlekamp`: from splitting sets of roots modulo `p` to factoring over any finite field.

**It is never stuck** at width `C log log n` (`NeverStuck`; Sections 10 to 14).
* `Rank`: in a stuck coloring there are few classes, sizes are powers of `n`, and few means one. `Tactic` automates the
  arguments about invariance and dimension that the paper uses without comment.
* `Mixing`: the number of classes keeps squaring unless many quadruples are correlated.
* `Group`: the correlated quadruples give a group, and the group gives a vector space.
* `Fourier` and `Linear`: in a vector space the density of an invariant set keeps squaring, which is impossible.

**Under GRH nonresidues can be found** (`Nonresidues/Table`; Theorem 9.1, due to Huang).
* `Zeta`: the zeta function of a number field continues to the right half-plane, and a half-plane free of zeros, which
  GRH provides, gives a prime ideal theorem that is uniform in the field. So `p` is not an `r`th power modulo some
  small prime (`Zeta/SmallPrime`).
* `Nonresidues`: a Gauss sum modulo that prime gives an `r`th nonresidue, and the nonresidues for smaller primes give
  the `r`th roots of unity.
-/

namespace PolynomialFactoring

theorem factoring_from_half_plane : FactoringFromHalfPlane := factoring_of_neverStuck never_stuck

/-- **Theorem 1.1.** -/
theorem factoring : Factoring := fun grh => factoring_from_half_plane grh.zeroFreeHalfPlane

theorem polynomial_time_under_schemes_conjecture : PolynomialTimeUnderSchemesConjecture :=
  fun nonresidues conjecture => polynomial_time_at_constant_width nonresidues conjecture.constant_width

end PolynomialFactoring
