import DegreeFalls.Guessing
import DegreeFalls.MinRank.OneVector
import DegreeFalls.Thresholds

/-!
# The bounds for MinRank

With one kernel vector and no guess, the Kipnis–Shamir system is a random bilinear system, so the examples from a curve
apply. Against many kernel vectors, guessing and Crossbred, the second example takes their place.

* `pr_not_reg_le` (`SecondExample.lean`): random forms are regular in a stronger sense, with copies and marks.
* `concrete_bound` and `asymptotic_bound` (`Guessing.lean`): by a union bound this holds after every guess, and it
  excludes degree falls.
-/

namespace DegreeFalls.MinRank

/-- **Section 8.** Theorem 1.2 applies to the system for one kernel vector. -/
theorem one_kernel_vector : OneKernelVector := by
  intro ε pos lt
  obtain ⟨C, C_pos, threshold⟩ := bilinear_total_threshold pos lt
  refine ⟨C, C_pos, fun K r M hM many few => ?_⟩
  obtain ⟨fits, likely⟩ := threshold K r M hM many few
  refine le_trans ?_ likely
  rw [← pr_unif_comp (law_bilinearParts (K := K) (by omega : r ≤ M))]
  exact Law.pr_mono _ fun T ⟨T₀, fall⟩ regular => not_hasDegreeFall_one_vector _ T₀ regular fall

end DegreeFalls.MinRank
