import DegreeFalls.Falls
import DegreeFalls.Thresholds
import DegreeFalls.Thresholds.Finite

/-!
# No early degree falls

The proof consists of finding one regular system and showing that one is enough.

* `examples_from_a_curve` (`Curve.lean`) builds a regular bilinear system for each bidegree.
* `one_example_is_enough` (`Transfer.lean`) turns each example into a statement about almost all systems.
* `bilinear_threshold` and `quadratic_threshold` (`Thresholds.lean`) combine the two, and show that no system is regular
  for much longer.
* `regularity_excludes_falls` (`Falls.lean`) passes from the top forms to the equations.

The proofs use one general notion (`Regularity/Syzygies.lean`). If the variables have the degrees `w` and the forms `f`
have the degrees `δ`, then `Regular w δ T I f S` says that the members `S` of `f` are regular modulo `I` in the degrees
`T`.

The theorems on MinRank are in `MinRank/Main.lean`.
-/

namespace DegreeFalls

/-- **The main result.** Almost all quadratic parts are regular, and regular parts allow no degree fall. -/
theorem no_early_degree_falls : NoEarlyDegreeFalls := by
  intro ε pos lt
  obtain ⟨C, C_pos, threshold⟩ := quadratic_threshold ε pos lt
  refine ⟨C, C_pos, fun n M hn many few => (Law.pr_mono _ ?_).trans (threshold n M hn many few).1⟩
  exact fun f ⟨F, parts, fall⟩ regular => regular.not_hasDegreeFall parts fall

/-- The same for bilinear equations. -/
theorem no_early_bilinear_falls : NoEarlyBilinearFalls := by
  intro ε pos lt
  obtain ⟨C, C_pos, threshold⟩ := bilinear_total_threshold pos lt
  refine ⟨C, C_pos, fun m n M hM many few => (Law.pr_mono _ ?_).trans (threshold m n M hM many few).2⟩
  exact fun f ⟨F, parts, fall⟩ regular => Bilinears.not_hasDegreeFall regular parts fall

/-- With `M = O(n)` equations, take an example with many more and drop some of them. -/
theorem linearly_many_equations : LinearlyManyEquations := by
  intro A
  refine ⟨1 / (16 * (A + 92160)), by positivity, fun n M few => ?_⟩
  obtain rfl | hn := n.eq_zero_or_pos
  · exact (Law.pr_le_one _ _).trans (by simp)
  have low := Nat.floor_le (a := 1 / (16 * (A + 92160)) * (n : ℝ)) (by positivity)
  generalize ⌊1 / (16 * (A + 92160)) * (n : ℝ)⌋₊ = D at low
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at low
  have large : HasQuadraticExample (A * n + 92160 * n) n D :=
    hasQuadraticExample_of_below (ε := 1 / 2) (by norm_num) (by norm_num) hn
      (by push_cast; linarith [(by positivity : (0 : ℝ) ≤ A * n)])
      (by push_cast; linarith [mul_le_mul_of_nonneg_right low n.cast_nonneg])
  calc _ ≤ (unif (Quadratics M n)).pr fun f => ¬ f.RegularUpTo D :=
        Law.pr_mono _ fun f bad regular =>
          bad.elim (· regular) fun ⟨F, parts, fall⟩ => regular.not_hasDegreeFall parts fall
    _ ≤ monomialsUpTo n D / 2 ^ (n + n) := (large.of_le (by omega)).pr_le
    _ ≤ 2 ^ n / 2 ^ (n + n) :=
        div_le_div_of_nonneg_right (by exact_mod_cast monomialsUpTo_le_two_pow n D) (by positivity)
    _ = 1 / 2 ^ n := by rw [pow_add, ← div_div, div_self (by positivity)]

end DegreeFalls
