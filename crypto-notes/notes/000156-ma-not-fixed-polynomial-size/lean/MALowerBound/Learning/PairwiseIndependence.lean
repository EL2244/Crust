import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev

/-!
# Pairwise independent points

Two random vectors `u` and `v` give many points `a t • u + b t • v`, any two of which are independent. By Chebyshev's
inequality, these points meet a set about as often as they should. The learner uses this for the seeds on a line and for
the points of a curve.
-/

namespace MALowerBound

open Finset

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]

/-- Two independent combinations of two uniform vectors are uniform. -/
theorem law_combinations {a b c d : F} (h : a * d ≠ c * b) :
    (law fun w : V × V => (a • w.1 + b • w.2, c • w.1 + d • w.2)) = unif (V × V) := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun w w' eq => ?_)
  have solve (w : V × V) : (a * d - c * b) • w =
      (d • (a • w.1 + b • w.2) - b • (c • w.1 + d • w.2), a • (c • w.1 + d • w.2) - c • (a • w.1 + b • w.2)) := by
    ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd] <;> module
  obtain ⟨first, second⟩ := Prod.mk.inj eq
  rw [← smul_right_inj (sub_ne_zero.2 h), solve, solve, first, second]

theorem law_combination {a : F} (h : a ≠ 0) (b : F) : (law fun w : V × V => a • w.1 + b • w.2) = unif V :=
  (law_comp (law_combinations (b := b) (c := 0) (d := 1) (by simpa)) Prod.fst).trans (law_fst id)

/-- Pairwise independent points rarely meet a set of density `γ` much less often than expected. -/
theorem pr_few_hits_le {s : Finset ι} {a b : ι → F} (nonzero : ∀ t ∈ s, a t ≠ 0)
    (independent : ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → a t * b t' ≠ a t' * b t) (E : V → Prop) [DecidablePred E] {γ δ : ℝ}
    (dense : γ ≤ (unif V).pr E) (pos : 0 < #s * γ) (hδ : 0 < δ ∧ δ ≤ 1) :
    ((unif (V × V)).pr fun w => #{t ∈ s | E (a t • w.1 + b t • w.2)} ≤ (1 - δ) * (#s * γ)) ≤
      1 / (δ ^ 2 * (#s * γ)) := by
  let hit (v : V) : ℝ := if E v then 1 else 0
  let hits (w : V × V) := ∑ t ∈ s, hit (a t • w.1 + b t • w.2)
  have each (t) (ht : t ∈ s) := ex_unif_comp (law_combination (nonzero t ht) (b t)) hit
  have mean : #s * γ ≤ (unif _).ex hits := by
    rw [Law.ex_sum, sum_congr rfl each, sum_const, nsmul_eq_mul, ← Law.pr_eq]
    exact mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg _)
  have variance : (unif _).variance hits ≤ (unif _).ex hits := by
    rw [Law.variance_sum_of_uncorrelated, Law.ex_sum]
    · exact sum_le_sum fun t _ => Law.variance_le_ex _ _ fun w => by dsimp only [hit]; split_ifs <;> norm_num
    intro t ht t' ht' ne
    rw [each t ht, each t' ht',
      ex_unif_comp (law_combinations (independent t ht t' ht' ne)) fun w => hit w.1 * hit w.2, ex_unif_pair]
    simp only [Law.ex_const_mul, Law.ex_mul_const]
  have mean_pos := pos.trans_le mean
  obtain ⟨δ_pos, δ_le⟩ := hδ
  calc _ ≤ (unif _).pr fun w => hits w ≤ (unif _).ex hits - δ * (unif _).ex hits := Law.pr_mono _ fun w few => by
        have := mul_le_mul_of_nonneg_left mean (sub_nonneg.2 δ_le)
        have : hits w = #{t ∈ s | E (a t • w.1 + b t • w.2)} := sum_boole ..
        linarith
    _ ≤ (unif _).ex hits / (δ * (unif _).ex hits) ^ 2 :=
        (Law.chebyshev_lower _ _ (mul_pos δ_pos mean_pos)).trans (div_le_div_of_nonneg_right variance (sq_nonneg _))
    _ = 1 / (δ ^ 2 * (unif _).ex hits) := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (mul_pos (pow_pos δ_pos 2) pos) (mul_le_mul_of_nonneg_left mean (sq_nonneg δ))

end MALowerBound
