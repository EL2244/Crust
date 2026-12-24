import LatticeGap.Decoder.Rounds
import LatticeGap.Sanity.Cubic
import LatticeGap.Sanity.Easy
import LatticeGap.Sanity.Problems
import LatticeGap.Sanity.Scheme
import LatticeGap.Sanity.Security
/-!
# Checks on the definitions

These theorems answer questions that a reader of the statements may have.

* Are the minimum distance and the dual lattice the usual ones? `isShortest_iff`, `mem_dual`.
* Is the noise really Gaussian? `floorGaussian_is_floor`.
* Does decoding have instances, and is its answer determined? `exists_bdd`, `exists_bdd_on`, `closest_is_unique`.
* Must a solver look at the target? `exists_bdd_pr_lt`.
* Do the other problems have instances? `exists_hasUniqueShortest`, `gapSVP_has_both_answers`.
* Are the problems easy where they are known to be? With the factor `2 ^ n`, by LLL reduction and the nearest-plane
  algorithm: `easy_two_pow`.
* Can a `Reduction` hide work? No: with a polynomial-time oracle it is an ordinary probabilistic polynomial-time
  algorithm, by `Reduction.IsPolyTime.samplable`.
* Does a broken scheme fail the test of security? `not_isSecure_inTheClear`.
* Is there a distinguisher with the advantage that the reduction asks for? `exists_distinguisher`.
* Does any lattice meet the hypotheses of the smoothing theorem? `cubic_is_smooth`.
* Is the ratio uniform only because its parts already are? No, by `parts_are_not_uniform`.
-/
