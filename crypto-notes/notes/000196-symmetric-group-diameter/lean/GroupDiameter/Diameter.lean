import GroupDiameter.Background.Words
import GroupDiameter.FewPoints
import GroupDiameter.WholeGroup

/-! # The diameter (Section 8)

A walk of `n^O(t)` steps mixes `t` points. If `t` is past the threshold, then by Theorem 1.4 a walk `n^O(log log n)`
times as long reaches a whole coset of the alternating group, and one more generator reaches everything.

The argument is the same for any threshold, so we run it once for the paper's and for the one in Problem 3.1. -/

open Equiv Filter MulAction Real

namespace GroupDiameter

/-- A group that contains the alternating group is `(n - 2)`-transitive. -/
theorem transitive_of_alternatingGroup_le {n t : ℕ} {G : Subgroup (Perm (Fin n))} (le : alternatingGroup (Fin n) ≤ G)
    (ht : t + 2 ≤ n) : IsMultiplyPretransitive G (Fin n) t :=
  have := alternatingGroup.isMultiplyPretransitive (Fin n)
  have : IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) t :=
    isMultiplyPretransitive_of_le (n := Nat.card (Fin n) - 2) (by rw [Nat.card_fin]; omega) (Nat.sub_le _ _)
  .of_smul_eq (Subgroup.inclusion le) rfl

/-- Theorem 1.4, with the condition `Past n t` as its threshold. -/
def WholeGroupFrom (Past : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ (n t : ℕ) (μs : List (Law (Perm (Fin n)))), Past n t → (∀ μ ∈ μs, Mixes μ t) →
    C * (log n / log t) ^ (30 * log n) ≤ μs.length → UniformUpToSign (C / n) μs.prod

namespace WholeGroupFrom

variable {Past : ℕ → ℕ → Prop} (whole : WholeGroupFrom Past)
include whole

/-- The number of factors in Theorem 1.4 is `n^O(log log n)`. -/
theorem uniform_pow : ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 1 + r ≤ (n : ℝ) ^ (31 * log (log n)) ∧
    ∀ (t : ℕ) (μ : Law (Perm (Fin n))), Past n t → 1 ≤ log t → Mixes μ t → UniformUpToSign (1 / 2) (μ ^ r) := by
  obtain ⟨C, whole⟩ := whole
  obtain ⟨D, D_pos, C_le⟩ : ∃ D, 0 < D ∧ C ≤ D := ⟨max 1 C, lt_max_of_lt_left one_pos, le_max_right 1 C⟩
  have large : ∀ᶠ n : ℕ in atTop,
      1 + ⌈D * log n ^ (30 * log n)⌉₊ ≤ (n : ℝ) ^ (31 * log (log n)) ∧ C / n ≤ 1 / 2 := by growth
  filter_upwards [large] with n ⟨few, error⟩
  refine ⟨_, few, fun t μ past log_t mixes => ?_⟩
  rw [← List.prod_replicate]
  refine (whole n t _ past (fun _ h => List.eq_of_mem_replicate h ▸ mixes) ?_).mono error
  have ratio : log n / log t ≤ log n := div_le_self (log_natCast_nonneg n) log_t
  rw [List.length_replicate]
  exact le_trans (by gcongr) (Nat.le_ceil _)

/-- The diameter is at most `n^O(log log n)` times the number of steps that it takes to pass the threshold. -/
theorem words_of_mixes : ∀ᶠ n : ℕ in atTop, ∀ (S : Set (Perm (Fin n))) (μ : Law (Perm (Fin n))) (t m : ℕ),
    ↑μ.support ⊆ insert 1 S → Past n t → 1 ≤ log t → 1 ≤ m → Mixes (μ ^ m) t →
      ∀ g ∈ Subgroup.closure S, IsProductOfAtMost ((n : ℝ) ^ (31 * log (log n)) * m) S g := by
  filter_upwards [whole.uniform_pow] with n ⟨r, few, uniform⟩ S μ t m steps past log_t hm mixes g hg
  replace uniform : UniformUpToSign (1 / 2) (μ ^ (m * r)) := pow_mul μ m r ▸ uniform t _ past log_t mixes
  obtain ⟨s, hs, reached⟩ :=
    uniform.near_support (by norm_num) (fun _ h => (IsProductOfAtMost.of_walk steps h).mem_closure) (.inr hg)
  rw [← mul_inv_cancel_left s g]
  refine ((IsProductOfAtMost.of_step hs).mul (.of_walk steps reached)).mono ?_
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right few m.cast_nonneg, (Nat.one_le_cast.2 hm : (1 : ℝ) ≤ m)]

/-- For large `n`, the diameter is at most `n^(5t)`, for any `t ≥ log n` that is past the threshold. -/
theorem words_of_large : ∀ᶠ n : ℕ in atTop, ∀ t, Past n t → log n ≤ t → t + 2 ≤ n →
    ∀ S : Set (Perm (Fin n)), alternatingGroup (Fin n) ≤ Subgroup.closure S →
      ∀ g ∈ Subgroup.closure S, IsProductOfAtMost (exp (5 * t * log n)) S g := by
  have large : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 3 ≤ log n ∧ 31 * log (log n) + 4 ≤ log n := by growth
  filter_upwards [whole.words_of_mixes, large] with n words ⟨n_pos, log_large, rest⟩ t past t_large t_small S le g hg
  obtain ⟨μ, steps, mixes⟩ := some_walk_mixes_few_points n t S (Nat.one_le_cast (α := ℝ).1 (by linarith)) (by omega)
    (transitive_of_alternatingGroup_le le t_small)
  have log_t : 1 ≤ log t := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
  refine (words S μ t _ steps past log_t (Nat.pow_pos n_pos) mixes g hg).mono ?_
  rw [Nat.cast_pow, ← rpow_natCast, ← rpow_add (Nat.cast_pos.2 n_pos), rpow_def_of_pos (Nat.cast_pos.2 n_pos),
    exp_le_exp, mul_comm (log n)]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by linarith)

/-- A threshold `t` with `t log n = O(F)` gives the diameter `exp(O(F))`. For bounded `n`, the bound `n!` is enough. -/
theorem words {F : ℕ → ℝ} (one_le : ∀ n ≥ 3, 1 ≤ F n) {C : ℝ}
    (threshold : ∀ᶠ n : ℕ in atTop, ∃ t, Past n t ∧ log n ≤ t ∧ t + 2 ≤ n ∧ 5 * t * log n ≤ C * F n) :
    ∃ C : ℝ, ∀ n ≥ 3, ∀ G : Subgroup (Perm (Fin n)), G = ⊤ ∨ G = alternatingGroup (Fin n) →
      ∀ S : Set (Perm (Fin n)), Subgroup.closure S = G → ∀ g ∈ G, IsProductOfAtMost (exp (C * F n)) S g := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (whole.words_of_large.and threshold)
  refine ⟨max C N.factorial, ?_⟩
  rintro n hn _ hG S rfl g hg
  obtain large | small := le_total N n
  · obtain ⟨words, t, past, t_large, t_small, exponent⟩ := hN n large
    refine (words t past t_large t_small S (hG.elim (le_top.trans ·.ge) (·.ge)) g hg).mono (exp_le_exp.2 ?_)
    exact exponent.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (one_le n hn)))
  · have order : (Nat.card (Perm (Fin n)) : ℝ) ≤ max C N.factorial :=
      le_max_of_le_right (by simpa [Fintype.card_perm] using Nat.factorial_le small)
    refine (IsProductOfAtMost.card hg).mono ?_
    linarith [add_one_le_exp (max C N.factorial * F n),
      le_mul_of_one_le_right ((Nat.cast_nonneg _).trans order) (one_le n hn)]

end WholeGroupFrom

private theorem one_lt_log {n : ℕ} (hn : 3 ≤ n) : 1 < log n :=
  (lt_log_iff_exp_lt (by positivity)).2 (exp_one_lt_three.trans_le (by exact_mod_cast hn))

/-- **Theorem 1.1.** Take `t = ⌈10⁶ log² n / log log n⌉`. -/
theorem diameter_bound : DiameterBound := by
  simp only [DiameterBound, mul_div_assoc]
  refine WholeGroupFrom.words whole_group (F := fun n => log n ^ 3 / log (log n)) (C := 10 ^ 7) (fun n hn => ?_) ?_
  · have := one_lt_log hn
    exact (one_le_div (log_pos this)).2 ((log_le_self (by linarith)).trans (le_self_pow₀ this.le three_ne_zero))
  · let t (n : ℕ) := ⌈10 ^ 6 * (log n ^ 2 / log (log n))⌉₊
    have large : ∀ᶠ n : ℕ in atTop,
        log n ≤ t n ∧ t n + 2 ≤ n ∧ 5 * t n * log n ≤ 10 ^ 7 * (log n ^ 3 / log (log n)) := by
      simp only [t]; growth
    filter_upwards [large, threshold_order] with n large order
    exact ⟨t n, (order (t n) (by omega)).2 (Nat.le_ceil _), large⟩

theorem cayley_diameter_bound : CayleyDiameterBound := by
  obtain ⟨C, bound⟩ := diameter_bound
  refine ⟨C, fun n hn => ⟨fun S generates => ?_, fun S generates => ?_⟩⟩
  · exact IsProductOfAtMost.ediam_le fun g => bound n hn ⊤ (.inl rfl) S generates g trivial
  · exact IsProductOfAtMost.ediam_le fun g => .of_image (Subgroup.subtype_injective _) <|
      bound n hn _ (.inr rfl) _ (by rw [← MonoidHom.map_closure, generates]; ext; simp) g g.2

theorem diameter_from_mixing : DiameterFromMixing :=
  ⟨31, (WholeGroupFrom.words_of_mixes whole_group).mono fun _ words S μ t m steps past =>
    words S μ t m steps past past.one_le_log_t⟩

/-- With a positive answer to Problem 3.1, we could take `t = O(log n)`. -/
theorem diameter_if_logarithmic_threshold : DiameterIfLogarithmicThreshold := by
  rintro ⟨C', whole⟩
  obtain ⟨D, one_le, C'_le⟩ : ∃ D, 1 ≤ D ∧ C' ≤ D := ⟨max 1 C', le_max_left _ _, le_max_right _ _⟩
  refine WholeGroupFrom.words (Past := fun n t => 2 ≤ t ∧ C' * log n ≤ t) whole
    (F := fun n => log n ^ 2) (C := 5 * (D + 1)) (fun n hn => one_le_pow₀ (one_lt_log hn).le) ?_
  have large : ∀ᶠ n : ℕ in atTop, 2 ≤ log n ∧ ⌈D * log n⌉₊ + 2 ≤ n := by growth
  filter_upwards [large] with n ⟨log_large, t_small⟩
  have log_nonneg : 0 ≤ log n := by linarith
  have t_large : log n ≤ ⌈D * log n⌉₊ := (le_mul_of_one_le_left log_nonneg one_le).trans (Nat.le_ceil _)
  have past : C' * log n ≤ ⌈D * log n⌉₊ := (mul_le_mul_of_nonneg_right C'_le log_nonneg).trans (Nat.le_ceil _)
  have t_le : ⌈D * log n⌉₊ ≤ (D + 1) * log n := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans one_le) log_nonneg)]
  exact ⟨_, ⟨by exact_mod_cast log_large.trans t_large, past⟩, t_large, t_small,
    by linarith [mul_le_mul_of_nonneg_right t_le log_nonneg]⟩

end GroupDiameter
