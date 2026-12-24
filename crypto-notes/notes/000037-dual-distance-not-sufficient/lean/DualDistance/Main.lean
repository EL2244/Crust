import DualDistance.Consequences.Advantage
import DualDistance.Consequences.ExpansionFactor
import DualDistance.Consequences.NearbyRates
import DualDistance.Expander
import DualDistance.Explicit

/-!
# The conjectures are false

Theorem 1.1 is proved in `Explicit` and Theorem 1.2 in `Expander`. An easy family is not hard at any smaller noise rate,
so each of them is a counterexample.
-/

namespace DualDistance
open Filter

theorem dual_distance_is_not_enough : DualDistanceIsNotEnough := fun η nonneg lt conjecture => by
  obtain ⟨η', below, above⟩ := exists_between lt
  obtain ⟨S, -, sparse, distance, easy, -⟩ := easy_with_large_dual_distance η' above
  exact easy.not_weaklyHard sparse.grows nonneg below (conjecture S sparse distance)

theorem polynomial_expansion_is_not_enough : PolynomialExpansionIsNotEnough := fun η α nonneg lt hα conjecture => by
  obtain ⟨η', below, above⟩ := exists_between lt
  obtain ⟨S, -, sparse, -, easy, -, -, more, expands⟩ := easy_with_large_dual_distance η' above
  exact easy.not_weaklyHard sparse.grows nonneg below (conjecture S sparse (expands α hα) more)

/-- A size that is exponential in `N ^ Ω(1)` exceeds every polynomial. -/
theorem not_exponential_in_dual_distance : NotExponentialInDualDistance := fun η nonneg lt assumption =>
  dual_distance_is_not_enough η nonneg lt fun S sparse ⟨a, ha, far⟩ size ⟨e, he⟩ => by
    obtain ⟨C, linear⟩ := sparse.linear_size
    obtain ⟨c, hc, hard⟩ := assumption S _ sparse
      ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp sparse.tendsto_N)) far
    have large : ∀ᶠ N : ℕ in atTop, ((C * N : ℝ) ^ e + e ≤ Real.exp (c * N ^ a)) ∧ 2 ≤ Real.exp (c * N ^ a) := by growth
    refine ⟨1 / 2, by norm_num, ((hard.and (sparse.tendsto_N.eventually large)).mono ?_).frequently⟩
    rintro n ⟨hard, big, two⟩
    refine fun test small => (hard test (small.mono (Nat.le_floor (le_trans ?_ big)))).trans
      (one_div_le_one_div_of_le two_pos two)
    exact_mod_cast (he _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (linear n).2 e) e)

theorem expansion_is_not_enough : ExpansionIsNotEnough := fun k C α hk hα => by
  obtain ⟨S, sparse, expands, ratio, η₀, pos, easy, -⟩ := easy_on_expanders k C α hk hα
  exact ⟨η₀, pos, fun η nonneg lt conjecture =>
    easy.not_weaklyHard sparse.grows nonneg lt (conjecture S sparse expands ratio)⟩

theorem expansion_does_not_hide_the_rate : ExpansionDoesNotHideTheRate := fun k C α hk hα => by
  obtain ⟨η₀, pos, refuted⟩ := expansion_is_not_enough k C α hk hα
  exact ⟨min η₀ (1 / 2), by positivity, fun η nonneg lt assumption => refuted η nonneg (lt_min_iff.1 lt).1
    fun S sparse expands ratio => (assumption S sparse expands ratio).weaklyHard sparse nonneg (lt_min_iff.1 lt).2⟩

/-- Any expansion factor between `3/2` and `2` gives linear dual distance. -/
theorem linear_dual_distance_is_not_enough : LinearDualDistanceIsNotEnough := by
  obtain ⟨η₀, pos, refuted⟩ := expansion_is_not_enough 3 1 (7 / 4) le_rfl (by norm_num)
  exact ⟨η₀, pos, fun η nonneg lt conjecture => refuted η nonneg lt fun S sparse ⟨δ, hδ, expands⟩ _ =>
    conjecture S sparse
      ⟨δ, hδ, fun n => expansion_gives_dual_distance _ 3 _ _ (sparse.arity n) (by norm_num) (expands n)⟩⟩

end DualDistance
