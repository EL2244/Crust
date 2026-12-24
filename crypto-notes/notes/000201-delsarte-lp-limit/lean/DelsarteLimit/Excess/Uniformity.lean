import Mathlib

/-! # Uniformity on compact sets, and polynomial factors -/

open Set Filter Topology Real

namespace DelsarteLimit

/-- What holds eventually near each point of a compact set holds eventually on the whole set. -/
theorem eventually_forall_of_local {ι X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {l : Filter ι}
    {p : ι → X → Prop} (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) : ∀ᶠ i in l, ∀ x ∈ K, p i x :=
  (Eventually.curry (p := fun z => p z.1 z.2) (hK.mem_prod_nhdsSet_of_forall h)).mono fun _ h => h.self_of_nhdsSet

/-- A polynomial factor is `e^o(N)`. -/
theorem eventually_poly_le_exp (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * (N + 1) ^ k ≤ exp (ε * N) := by
  have lim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k ε hε).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul (C * exp ε)
  filter_upwards [lim.eventually (gt_mem_nhds (show C * exp ε * 0 < 1 by simp))] with N hN
  rw [← div_le_one (exp_pos _)]
  refine le_of_eq_of_le ?_ hN.le
  simp only [Function.comp_apply, rpow_natCast, neg_mul, mul_add, mul_one, exp_neg, exp_add]
  field_simp

/-- A strict inequality that holds at `0` holds for all small positive arguments. -/
theorem eventually_lt_of_lt_at_zero {f : ℝ → ℝ} {y : ℝ} (hf : Continuous f) (h : f 0 < y) : ∀ᶠ x in 𝓝[>] 0, f x < y :=
  nhdsWithin_le_nhds ((hf.tendsto 0).eventually (gt_mem_nhds h))

/-- A sum over weights exceeds its largest term by at most a factor `N + 1`. -/
theorem norm_sum_weights_le {E : Type} [NormedAddCommGroup E] {N : ℕ} {t : Finset ℕ} {f : ℕ → E} {B : ℝ}
    (ht : t ⊆ Finset.range (N + 1)) (hB : 0 ≤ B) (h : ∀ j ∈ t, ‖f j‖ ≤ B) : ‖∑ j ∈ t, f j‖ ≤ (N + 1) * B := by
  simpa using (norm_sum_le _ _).trans
    ((Finset.sum_le_sum h).trans (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => hB))

/-- Terms that are almost nonnegative cannot cancel: each is at most the whole sum, up to a small error. -/
theorem le_sum_weights_add {N j : ℕ} {f : ℕ → ℝ} {δ : ℝ} (h : ∀ i ≤ N, 0 ≤ f i + δ) (hj : j ≤ N) :
    f j + δ ≤ ∑ i ∈ Finset.range (N + 1), f i + (N + 1) * δ := by
  have := Finset.single_le_sum (f := fun i => f i + δ) (s := Finset.range (N + 1))
    (fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using this

end DelsarteLimit
