import Shared.LinearAlgebra.GrowthTactic
import VariableDensity.Monotonicity
import VariableDensity.Statements

/-!
# Either form of the conjecture of Boyle et al. gives the assumption (Section 3.1)

The version of their first conjecture for matrices is treated in `Conjectures/MatrixForm`.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter Topology

/-- A conjunction of the bits of `x + k` tests whether `x` is the complement of `k`, and that complement is uniform too. -/
theorem same_as_their_candidate : SameAsTheirCandidate := fun w D q => by
  conv_rhs => rw [← law_add_right (1 : Strings w D), law_bind]
  simp only [Pi.add_apply, Pi.one_apply, ← add_assoc, F2.prod_add_add_one]
  rfl

/-- For `ε ≤ c₂` there are enough samples, and for `ε ≤ 1/3` the advantage `O(2 ^ (ε n) / 2 ^ n)` is below `2 ^ (-ε n)`. -/
theorem FirstConjecture.variableDensityLPN (first : FirstConjecture) : VariableDensityLPN := by
  obtain ⟨c₁, c₁_pos, c₂, c₂_pos, C, conjecture⟩ := first
  obtain ⟨ε, pos, le_c₂, le_third⟩ : ∃ ε > 0, ε ≤ c₂ ∧ ε ≤ 1 / 3 :=
    ⟨_, lt_min c₂_pos (by norm_num), min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε, pos, c₁, c₁_pos, c₂, c₂_pos, ?_⟩
  have absorbed : ∀ᶠ n : ℕ in atTop, C ≤ (2 : ℝ) ^ (ε * n) := by growth
  filter_upwards [conjecture, absorbed] with n conjecture absorbed
  have times_n {a b : ℝ} (le : a ≤ b) : a * n ≤ b * n := mul_le_mul_of_nonneg_right le n.cast_nonneg
  have enough : size (ε * n) ≤ 2 ^ ⌈c₂ * n⌉₊ := size_le_two_pow ((times_n le_c₂).trans (Nat.le_ceil _))
  have advantage : C * size (ε * n) / 2 ^ n ≤ (2 : ℝ) ^ (-(ε * n)) :=
    calc _ ≤ (2 : ℝ) ^ (ε * n) * 2 ^ (ε * n) / 2 ^ n := by gcongr; exact size_le _
      _ = (2 : ℝ) ^ (ε * n + ε * n - n) := by rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [times_n le_third])
  exact (fewer_samples (conjecture _ (one_le_size (by positivity))) enough).mono le_rfl advantage

/-- If the assumption failed for `ε = 1, 1/2, 1/3, …`, at increasing `n`, then it would fail for some exponent `o(n)`. -/
theorem variableDensityLPN_of_subexponential
    (h : ∀ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) → ∀ᶠ n : ℕ in atTop, IsPseudorandom n n (ε n * n)) :
    VariableDensityLPN := by
  by_contra fails
  have often (j : ℕ) : ∃ᶠ n : ℕ in atTop, ¬IsPseudorandom n n (1 / (j + 1 : ℕ) * n) :=
    not_eventually.1 fun holds => fails ⟨1 / (j + 1 : ℕ), by positivity, 1, one_pos, 1, one_pos, by
      simpa only [one_mul, Nat.ceil_natCast] using holds⟩
  choose bad large broken using fun j => frequently_atTop.1 (often j) j
  obtain ⟨k, -, grows, slowly⟩ := exists_tendsto_atTop_forall_lt fun j => eventually_gt_atTop (bad j)
  obtain ⟨j, holds⟩ := eventually_atTop.1 <| h (fun n => 1 / (k n + 1 : ℕ)) (fun n => by positivity)
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_atTop_mono (fun n => Nat.le_succ _) grows))
  have early : k (bad j) ≤ j := not_lt.1 fun lt => lt_irrefl _ (slowly _ j lt)
  exact broken j ((holds _ (large j)).mono (by gcongr))

/-- The conjecture is applied to circuits that break the function at every `n` at which any circuit does. -/
theorem SecondConjecture.variableDensityLPN (conjecture : SecondConjecture) : VariableDensityLPN :=
  variableDensityLPN_of_subexponential fun ε nonneg vanishes => by
    let S (n : ℕ) := size (ε n * n)
    have best (n : ℕ) : ∃ A : (Fin (S n) → Strings n n × F2) → F2, HasCirc A (S n) ∧
        (|(samples n n (S n)).pr (A · = 1) - (unif _).pr (A · = 1)| ≤ 2 ^ (-(ε n * n)) → IsPseudorandom n n (ε n * n)) := by
      by_contra! none
      exact (none _ (IsProj.const 0).hasCirc).2 fun A small => (none A small).1
    choose A small decides using best
    have subexponential : Tendsto (fun n : ℕ => lg (S n) / n) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => div_nonneg (Real.logb_two_natCast_nonneg _) n.cast_nonneg) (fun n => ?_) vanishes
      have pos : (0 : ℝ) < S n := Nat.cast_pos.2 (one_le_size (mul_nonneg (nonneg n) n.cast_nonneg))
      exact div_le_of_le_mul₀ n.cast_nonneg (nonneg n) ((Real.logb_le_iff_le_rpow one_lt_two pos).2 (size_le _))
    obtain ⟨δ, pos, advantage⟩ := conjecture S A subexponential small
    filter_upwards [advantage, vanishes.eventually (gt_mem_nhds pos)] with n advantage below
    exact decides n (advantage.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [neg_mul]; gcongr)))

end VariableDensity
