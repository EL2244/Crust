import EarlyWarning.Search.Rates
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.Hoeffding

/-!
# Step 3: the success probability

If all the rates are accurate, then the decoder probably selects at least 513 intervals, none of which has an error.
The columns of the other 511 are almost surely independent, so the elimination finds `e`.
-/

noncomputable section
namespace EarlyWarning.Search
open Matrix Finset Real

variable {D : TopRows → Law Bool} {e : ErrorVector} {θ : ℝ}

/-! ## The selection -/

/-- At least 513 intervals are selected, and `e` vanishes on them. -/
def IsGoodSelection (e : ErrorVector) (selected : Interval → Bool) : Prop :=
  513 ≤ #{I | selected I = true} ∧ ∀ I, selected I = true → Clean e I

/-- At most 384 intervals have errors. -/
theorem exists_dirty (weight : hammingNorm e ≤ t) : ∃ dirty : Finset Interval, #dirty ≤ 384 ∧ ∀ I, I ∈ dirty ↔ ¬Clean e I := by
  refine ⟨({p | e p ≠ 0} : Finset Position).image interval, card_image_le.trans (weight.trans_eq t_eq), fun I => ?_⟩
  simp only [mem_image, mem_filter, mem_univ, true_and, Clean, not_forall, exists_prop, and_comm]

/-- If each interval with errors is rarely selected and each other one usually is, then the selection is probably good. -/
theorem pr_isGoodSelection (weight : hammingNorm e ≤ t) {test : Interval → Law Bool}
    (rarely : ∀ I, ¬Clean e I → (test I).pr (· = true) ≤ exp (-(32 * 0.52 ^ 2)))
    (usually : ∀ I, Clean e I → 0.9 ≤ (test I).pr (· = true)) : 0.93 ≤ (Law.pi test).pr (IsGoodSelection e) := by
  obtain ⟨dirty, few, mem⟩ := exists_dirty weight
  obtain ⟨clean, outside, card⟩ := exists_subset_card_eq (s := dirtyᶜ) (n := 640) (by rw [card_compl, Fintype.card_fin]; omega)
  have wrong : ((Law.pi test).pr fun selected => ∃ I ∈ dirty, selected I = true) ≤ 384 * exp (-(32 * 0.52 ^ 2)) :=
    (Law.pr_exists_mem_le_card_mul _ dirty fun I hI =>
      (Law.pr_pi_apply test I (· = true)).trans_le (rarely I ((mem I).1 hI))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast few) (exp_pos _).le)
  have scarce := Law.hoeffding_count_lower (μ := test) (S := clean) (E := fun _ b => b = true) (ε := 0.1)
    (fun I hI => usually I (not_not.1 ((mem I).not.1 (mem_compl.1 (outside hI))))) (by norm_num)
  rw [card, Nat.cast_ofNat] at scarce
  have fails : (Law.pi test).pr (¬IsGoodSelection e ·) ≤ 384 * exp (-(32 * 0.52 ^ 2)) + exp (-(2 * 640 * 0.1 ^ 2)) := by
    refine (Law.pr_le_add _ fun selected bad => or_iff_not_imp_left.2 fun none => ?_).trans (add_le_add wrong scarce)
    have total : ¬513 ≤ #{I | selected I = true} := fun h => bad ⟨h, fun I hI => not_not.1 fun h => none ⟨I, (mem I).2 h, hI⟩⟩
    have : #{I ∈ clean | selected I = true} ≤ 512 :=
      (card_le_card (filter_subset_filter _ (subset_univ clean))).trans (Nat.le_of_lt_succ (not_le.1 total))
    exact (Nat.cast_le.2 this).trans (by norm_num)
  have : 384 * exp (-(32 * 0.52 ^ 2)) + exp (-(2 * 640 * 0.1 ^ 2)) ≤ 0.07 := by numerical
  rw [Law.pr_not] at fails
  linarith

/-- With accurate rates, Okamoto's inequalities give these two conditions. -/
theorem pr_select (weight : hammingNorm e ≤ t) (hθ : 0 < θ) (gap : √(acceptsUniform D) + θ ≤ √(acceptsSyndrome D e))
    {trials : Interval → Law Bool} (accurate : ∀ I, Accurate D e (θ / 20) I (trials I)) :
    0.93 ≤ (select √(acceptsUniform D) θ trials).pr (IsGoodSelection e) := by
  have runs : 16 ≤ ⌈16 / θ ^ 2⌉₊ * θ ^ 2 := (div_le_iff₀ (pow_pos hθ 2)).1 (Nat.le_ceil _)
  have := sqrt_nonneg (acceptsUniform D)
  refine pr_isGoodSelection weight (fun I dirty => ?_) fun I clean => ?_
  · have close := accurate I
    rw [Accurate, ite_eq_right dirty, abs_le] at close
    exact (pr_reaches_le (a := √(acceptsUniform D) + θ / 20) (by linarith) (by linarith [close.2]) (by linarith)).trans
      (exp_le_exp.2 (by linarith))
  · have close := accurate I
    rw [Accurate, ite_eq_left clean, abs_le] at close
    have misses : (reaches ⌈16 / θ ^ 2⌉₊ (√(acceptsUniform D) + 0.57 * θ) (trials I)).pr (¬· = true) ≤ exp (-(16 * 0.38 ^ 2)) :=
      (pr_not_reaches_le (b := √(acceptsUniform D) + 0.95 * θ) (by linarith) (by linarith) (by linarith [close.1])).trans
        (exp_le_exp.2 (by linarith))
    have : exp (-(16 * 0.38 ^ 2)) ≤ 0.1 := by numerical
    rw [Law.pr_not] at misses
    linarith

/-! ## The elimination -/

/-- The columns of `H` in some 511 intervals are linearly dependent. -/
def HasDependentIntervals (H : ParityCheck) : Prop :=
  ∃ U : Finset Interval, #U ≤ 511 ∧ ¬LinearIndepOn 𝔽 H.col ({p | interval p ∈ U} : Finset Position)

theorem pr_hasDependentIntervals_le : randomCode.pr HasDependentIntervals ≤ 1 / 2 ^ 300 := by
  have one : (1 : ℝ) < q := by norm_num [q_eq]
  have pos := sub_pos.2 one
  obtain ⟨n, r, hn, hr, small⟩ : ∃ n r : ℕ, n = 511 * 64 ∧ r = 32792 ∧
      (2 : ℝ) ^ Fintype.card Interval * (q ^ n / q ^ r / (q - 1)) ≤ 1 / 2 ^ 300 :=
    ⟨32704, 32792, rfl, rfl, by rw [Fintype.card_fin, q_eq, Nat.cast_ofNat]; numerical⟩
  refine (Law.pr_exists_le_card_mul_const _ (p := q ^ n / q ^ r / (q - 1)) fun U => ?_).trans
    (by rwa [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat])
  by_cases few : #U ≤ 511
  · have columns : #{p | interval p ∈ U} ≤ n :=
      (card_le_card_of_injOn (t := U ×ˢ univ) intervals (fun p hp => mem_product.2 ⟨(mem_filter.1 hp).2, mem_univ _⟩)
        intervals.injective.injOn).trans (by rw [card_product, card_univ, Fintype.card_fin]; omega)
    refine ((Law.pr_mono _ fun _ => And.right).trans (pr_dependent_le _)).trans ?_
    grw [card_row, ← hr, pow_le_pow_right₀ one.le columns]
  · rw [Law.pr_eq_zero _ fun _ h => few h.1]
    positivity

theorem solveOutside_eq {H : ParityCheck} (independent : ¬HasDependentIntervals H) {selected : Interval → Bool}
    (good : IsGoodSelection e selected) : solveOutside (H, H *ᵥ e) selected = e := by
  have kept : keep (fun p => !selected (interval p)) e = e := funext fun p =>
    Set.indicator_apply_eq_self.2 fun h => good.2 _ (by simpa using h) p rfl
  obtain ⟨S, many, mem⟩ : ∃ S : Finset Interval, 513 ≤ #S ∧ ∀ I ∈ S, selected I = true :=
    ⟨_, good.1, fun _ h => (mem_filter.1 h).2⟩
  refine eq_of_independent (by_contra fun h => independent ⟨Sᶜ, by rw [card_compl, Fintype.card_fin]; omega, h⟩) (fun p hp => ?_) ?_
  · have inside : selected (interval p) = true := mem _ (not_not.1 fun h => hp (mem_filter.2 ⟨mem_univ _, mem_compl.2 h⟩))
    rw [good.2 _ inside p rfl, solveOutside, keep, Set.indicator_of_notMem (by simp [inside])]
  · rw [solveOutside, ← keepColumns_mulVec]
    exact mulVec_solveLinear ⟨e, by rw [keepColumns_mulVec, kept]⟩

/-! ## The decoder -/

/-- **Step 3.** The decoder finds each error vector with `γ(e) ≥ θ` with probability at least 0.9. -/
theorem decoder_succeeds (weight : hammingNorm e ≤ t) (hθ : 0 < θ) (large : 1 / 2 ^ 109 ≤ θ ^ 2)
    (gap : √(acceptsUniform D) + θ ≤ √(acceptsSyndrome D e)) :
    0.9 ≤ randomCode.ex fun H => (decoder D θ (H, H *ᵥ e)).pr (· = e) := by
  let μ := randomCode.prod ((unif Disturbance).iid Interval)
  have dependent : (μ.pr fun w => HasDependentIntervals w.1) ≤ 0.01 := by
    rw [← Law.pr_map μ Prod.fst HasDependentIntervals, Law.prod_map_fst]
    exact pr_hasDependentIntervals_le.trans (by numerical)
  have inaccurate : (μ.pr fun w => ∃ I, ¬Accurate D e (θ / 20) I (trial D (w.1, w.1 *ᵥ e) I (w.2 I))) ≤ 1 / 2 ^ 16 := by
    refine (μ.pr_exists_le_card_mul_const (p := (400 * 2 ^ 109 + 1) / q ^ 9) fun I => ?_).trans
      (by rw [Fintype.card_fin, q_eq]; norm_num)
    rw [Law.pr_prod']
    refine (Law.ex_pi_apply (fun _ => unif Disturbance) I _).trans_le ((pr_not_accurate_le D e (by positivity) I).trans
      (div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (pow_nonneg (Nat.cast_nonneg _) _)))
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Apart from these two events, only the selection can fail.
  have fails := μ.ex_le_add_pr (c := 0.07)
    (φ := fun w => 1 - (select √(acceptsUniform D) θ fun I => trial D (w.1, w.1 *ᵥ e) I (w.2 I)).pr
      (solveOutside (w.1, w.1 *ᵥ e) · = e))
    (bad := fun w => HasDependentIntervals w.1 ∨ ∃ I, ¬Accurate D e (θ / 20) I (trial D (w.1, w.1 *ᵥ e) I (w.2 I)))
    (by norm_num) (fun _ => sub_le_self _ (Law.pr_nonneg _ _)) fun w good => by
      rw [not_or, Classical.not_exists_not] at good
      have := (pr_select weight hθ gap good.2).trans (Law.pr_mono _ fun _ => solveOutside_eq good.1)
      linarith
  have bad := (μ.pr_or_le _ _).trans (add_le_add dependent inaccurate)
  rw [Law.ex_sub, Law.ex_const, Law.ex_prod] at fails
  simp only [decoder, Law.pr_bind, Law.pr_map] at fails ⊢
  linarith

end EarlyWarning.Search
