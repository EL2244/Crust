import PlantedClique.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# The assumptions, at a constant fraction of the threshold

Both assumptions speak of every sequence that is o(threshold). The proofs need instead that each exponent is defeated at
some constant fraction of the threshold. If all the fractions 1 / j were easy infinitely often, then a diagonal sequence
would contradict the assumption.
-/

noncomputable section

namespace PlantedClique

open Filter

/-- **The diagonal argument.** The instances of length `n` have a parameter `x`, whose `size` is compared with a
`threshold`. If every sequence of valid parameters of size o(threshold) is hard, then so are all valid parameters up to
some constant fraction of the threshold. One parameter `x₀` of negligible size is needed, to fill the gaps in the
diagonal sequence. -/
theorem exists_hard_fraction {X : Type} {valid : X → Prop} {size : X → ℝ} {threshold : ℕ → ℝ} {easy : ℕ → X → Prop}
    (x₀ : X) (ok : valid x₀) (negligible : (fun _ => size x₀) =o[atTop] threshold)
    (hard : ∀ x : ℕ → X, (∀ n, valid (x n)) → (fun n => size (x n)) =o[atTop] threshold →
      ∀ᶠ n in atTop, ¬easy n (x n)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n in atTop, ∀ x, valid x → |size x| ≤ ε * |threshold n| → ¬easy n x := by
  by_contra! none
  -- Otherwise each fraction `1 / (j + 1)` has an easy parameter `x j`, at lengths `N j` that increase.
  obtain ⟨N, increasing, each⟩ := extraction_forall_of_frequently fun j => none (1 / (j + 1)) (by positivity) (by bound)
  choose x proper small solved using each
  let diagonal := N.extend x fun _ => x₀
  have at_length (j : ℕ) : diagonal (N j) = x j := increasing.injective.extend_apply ..
  have cases (n : ℕ) : (∃ j, N j = n) ∨ diagonal n = x₀ := or_iff_not_imp_left.2 (Function.extend_apply' _ _ n)
  -- These form a sequence of size o(threshold), because large lengths have large `j`.
  have little : (fun n => size (diagonal n)) =o[atTop] threshold := .of_bound fun c pos => by
    obtain ⟨j₀, below⟩ := exists_nat_one_div_lt pos
    filter_upwards [eventually_ge_atTop (N j₀), negligible.def pos] with n late negligible
    obtain ⟨j, rfl⟩ | gap := cases n
    · grw [at_length, Real.norm_eq_abs, small j, ← below, Real.norm_eq_abs, increasing.le_iff_le.1 late]
    · rwa [gap]
  -- So that sequence is hard from some length on, although it is easy at every length `N j`.
  obtain ⟨j, never⟩ := (increasing.tendsto_atTop.eventually (hard diagonal (by grind) little)).exists
  exact never (at_length j ▸ solved j)

/-- **Lemma 10.7 and its converse.** -/
theorem assumption_iff_near_threshold : AssumptionIffNearThreshold := by
  constructor
  · intro assumption C
    simpa only [Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)] using
      exists_hard_fraction (valid := (1 ≤ ·)) (size := Nat.cast) (threshold := fun N => √N)
        (easy := fun N κ => Findable (withClique N) κ (N ^ C) 0.9) 1 le_rfl (by growth) (assumption · · · C)
  · intro near κ positive small C
    obtain ⟨ε, pos, -, hard⟩ := near C
    filter_upwards [hard, small.def pos] with N hard small
    exact hard _ (positive N) (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using small)

/-- **Section 14.1.** At order P + 1, the ratio n^(P/4) is below the threshold by a factor n^(1/4). At order three we
use the diagonal argument. -/
theorem two_consequences : TwoConsequences := fun assumption => by
  refine ⟨fun P order _ => assumption (P + 1) (by omega) _ (fun n => by positivity) ?_, fun C => ?_⟩
  · push_cast
    growth
  obtain ⟨ε, pos, small, hard⟩ := exists_hard_fraction (valid := (0 ≤ ·)) (size := id)
    (easy := fun n σ => PcaSolvable 3 n σ (n ^ C)) 0 le_rfl (Asymptotics.isLittleO_zero _ _)
    (assumption 3 le_rfl · · · C)
  exact ⟨ε, pos, small, hard.mono fun n hard => hard _ (by positivity) (by simp [abs_mul, abs_of_pos pos])⟩

end PlantedClique
