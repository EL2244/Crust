import ShamirLeakage.Expansion
import ShamirLeakage.Leakage.Fading
import ShamirLeakage.Relations.Large

/-!
# Relations are what they should be, and the expansion is not vacuous

Elsewhere: equivalence is an equivalence relation (`Relation.Equivalent.trans`) that preserves terms
(`Relation.Equivalent.term_eq`), relations are long (`Relation.far_of_not_equivalent`), and the trivial relation gives
the main term (`Relation.term_trivial`).
-/

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ}

/-- The sum of a relation depends only on the top `k / 100` coefficients of `f` and its remainder by the modulus. -/
theorem Relation.sum_eq (R : Relation I d k) {f g : (ZMod p)[X]} (hf : f.degree < k) (remainder : R.modulus ∣ g - f)
    (top : ∀ j, k - k / 100 ≤ j → g.coeff j = f.coeff j) :
    ∑ z ∈ I, (R.poly z).eval (g.eval z) = ∑ z ∈ I, (R.poly z).eval (f.eval z) := by
  simpa using sum_eval_add_eq R.orthogonal (mem_degreeLT.2 hf) remainder
    (mem_degreeLT_iff_coeff.2 fun j hj => by simp [top j hj])

/-- Weights that annihilate all polynomials of degree less than `j k` give a relation among the `j`-th powers of the
shares, and its term is the product of the correlations. For `j = 1` these are the words of the dual code, with the
terms of the Fourier expansion. -/
theorem exists_exact_relation {j : ℕ} (pos : 1 ≤ j) (le : j ≤ d) {w : ZMod p → ZMod p}
    (dual : ∀ u : (ZMod p)[X], u.natDegree < j * k → ∑ z ∈ I, w z * u.eval z = 0) :
    ∃ R : Relation I d k, (∀ z, R.poly z = monomial j (w z)) ∧
      ∀ ψ, R.term ψ = ∏ z ∈ I, corr (ψ z) (monomial j (w z)) := by
  have exact (i) : Orthogonal I (fun z => (monomial j (w z)).coeff i) 1 (i * k - 0) := by
    obtain rfl | ne := eq_or_ne j i
    · exact fun u _ deg => by simpa using dual u deg
    · simpa only [coeff_monomial, ite_eq_right ne] using Orthogonal.zero
  refine ⟨⟨_, 1, fun z => .monomial pos le (w z), one_ne_zero, by simp, fun i => (exact i).mono dvd_rfl (by omega)⟩,
    fun _ => rfl, fun ψ => (productMean_eq_mean ..).trans <| (mean_congr fun f hf => ?_).trans (cex_const _ _)⟩
  have := sum_eval_add_eq exact (Submodule.zero_mem _) (one_dvd f) (mem_support_randomPoly.1 hf)
  rw [zero_add] at this
  simp only [eval_one, one_ne_zero, ite_false, prod_mul_distrib, ← map_sum_eq_prod, this]
  simp [Nat.one_le_iff_ne_zero.1 pos]

/-- Lagrange's weights give the value at `z₀` from the values on `I`. -/
theorem sum_lagrange_mul_eval (z₀ : ZMod p) {u : (ZMod p)[X]} (deg : u.natDegree < #I) :
    ∑ z ∈ I, (∏ y ∈ I.erase z, (z₀ - y) / (z - y)) * u.eval z = u.eval z₀ := by
  simpa [mul_comm] using (Lagrange.eval_eq_sum (s := I) (v := id) (Set.injOn_id _)
    (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt deg)) z₀).symm

theorem lagrange_ne_zero {z₀ z : ZMod p} (unused : z₀ ∉ I) : ∏ y ∈ I.erase z, (z₀ - y) / (z - y) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hy => div_ne_zero (sub_ne_zero.2 fun same => unused (same ▸ mem_of_mem_erase hy))
    (sub_ne_zero.2 (ne_of_mem_erase hy).symm)

/-- Relations of lower degree are not enough. With more than `(j + 1) k` parties there are bounded functions whose
product has average one, all of it in the term of a relation of degree `j + 1`, while every relation of degree `j` has a
tiny term. For `j = 0` that term is the main term, and it is zero. For `j = 1` these are the linear relations. -/
theorem lower_degree_is_not_enough {j : ℕ} (small : j + 1 < p) (many : (j + 1) * k < #I) :
    ∃ ψ : ZMod p → ZMod p → ℂ, (∀ z x, ‖ψ z x‖ ≤ 1) ∧ productMean I k ψ = 1 ∧
      (∃ R : Relation I (j + 1) k, R.term ψ = 1) ∧
      ∀ R : Relation I j k, ‖R.term ψ‖ ^ 2 ^ j ≤ (j / p : ℝ) ^ (#I - k / 100) := by
  obtain ⟨z₀, hz₀⟩ := card_pos.1 ((Nat.zero_le _).trans_lt many)
  let w z := if z = z₀ then -1 else ∏ y ∈ (I.erase z₀).erase z, (z₀ - y) / (z - y)
  have dual (u : (ZMod p)[X]) (deg : u.natDegree < (j + 1) * k) : ∑ z ∈ I, w z * u.eval z = 0 := by
    rw [← add_sum_erase I _ hz₀, sum_congr rfl fun z hz => by rw [show w z = _ from ite_eq_right (ne_of_mem_erase hz)],
      sum_lagrange_mul_eval z₀ (by rw [card_erase_of_mem hz₀]; omega)]
    simp [w]
  have nonzero (z) : w z ≠ 0 := by
    unfold w
    split_ifs
    exacts [by simp, lagrange_ne_zero (notMem_erase z₀ I)]
  obtain ⟨R, poly, term⟩ := exists_exact_relation j.succ_pos le_rfl dual
  let ψ z x := e ((monomial (j + 1) (w z)).eval x)
  have one : R.term ψ = 1 := by simp only [term, ψ, corr_self, prod_const_one]
  refine ⟨ψ, fun _ _ => norm_e_le _, (R.productMean_eq_term (T := ∅) (by simp; omega) fun z _ _ => ?_).trans one,
    ⟨R, one⟩, fun R => ?_⟩
  · ext x
    simp only [Relation.project, poly, ψ, corr_self, one_mul, ite_self]
  · have weak (z) : ‖corr (ψ z) (R.poly z)‖ ^ 2 ^ j ≤ j / p := by
      have low := (R.isPhase z).1
      simpa [ψ, corr_eq_mean, sub_eq_add_neg, map_add_eq_mul] using weyl j small (monomial (j + 1) (w z) - R.poly z)
        ((natDegree_sub_le ..).trans (max_le (natDegree_monomial_le _) (Nat.le_succ_of_le low)))
        (by simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le low), nonzero])
    have le : (j / p : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) p.cast_nonneg
    have roots := R.card_roots_le
    have := card_filter_add_card_filter_not (s := I) fun z => R.modulus.eval z = 0
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (R.norm_term_le ψ) _
      _ ≤ ∏ z ∈ I, if R.modulus.eval z = 0 then 1 else (j / p : ℝ) := by
        rw [← prod_pow]
        refine prod_le_prod₀ (fun z _ => ?_) fun z _ => ?_ <;> split_ifs
        exacts [by simp [ψ], by positivity, by simp [ψ], weak z]
      _ ≤ _ := by
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        exact pow_le_pow_of_le_one (by positivity) le (by omega)

/-- The example of a modulus. A weighted sum of the squares of the shares is the square of the value at an unused point,
and it is a relation with modulus `X - z₀`. -/
theorem exists_relation_with_modulus (two : 2 ≤ d) (large : 100 ≤ k) (many : 2 * k ≤ #I) {z₀ : ZMod p}
    (unused : z₀ ∉ I) : ∃ R : Relation I d k, R.modulus = X - C z₀ ∧ ¬R.Equivalent (.trivial I d k) ∧
      ∀ f : (ZMod p)[X], f.natDegree < k → ∑ z ∈ I, (R.poly z).eval (f.eval z) = f.eval z₀ ^ 2 := by
  let w z := ∏ y ∈ I.erase z, (z₀ - y) / (z - y)
  refine ⟨⟨fun z => monomial 2 (w z), X - C z₀, fun z => .monomial one_le_two two (w z), X_sub_C_ne_zero _,
    by rw [natDegree_X_sub_C]; omega, fun j => ?_⟩, rfl, fun near => ?_, fun f hf => ?_⟩
  · obtain rfl | ne := eq_or_ne 2 j
    · intro u dvd deg
      simpa only [coeff_monomial, ite_true, w, sum_lagrange_mul_eval z₀ (by omega : u.natDegree < #I)]
        using (dvd_iff_isRoot.1 dvd).eq_zero
    · simpa only [coeff_monomial, ite_eq_right ne] using Orthogonal.zero
  · have all (z) (hz : z ∈ I) : monomial 2 (w z) ≠ 0 := (monomial_eq_zero_iff _ _).not.2 (lagrange_ne_zero unused)
    have := (congrArg card (filter_true_of_mem all)).ge.trans near
    omega
  · simpa [w] using sum_lagrange_mul_eval (I := I) z₀ (u := f ^ 2) (natDegree_pow_le.trans_lt (by omega))

open Filter Real Resilience in
/-- **Equation (3.2).** The hypotheses of the expansion can be met. At constant rate, with enough parties, the average
of any product of bounded functions is the sum of the terms of a few inequivalent relations, up to `2 ^ (-C n)`. The
relations have degree `O(n / k)`, and almost all the functions correlate with their phases. -/
theorem expansion_at_constant_rate {α C : ℝ} (hα : 0 < α) (hC : 1 ≤ C) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, α * n ≤ k → k ≤ n → ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), #I = n → n < p →
    ∀ ψ : ZMod p → ZMod p → ℂ, (∀ z x, ‖ψ z x‖ ≤ 1) →
      ∃ 𝓡 : Finset (Relation I ⌈9 / α⌉₊ k), #𝓡 ≤ exp ((k : ℝ) ^ (1 / 3 : ℝ)) ∧
        (∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R.Equivalent R' → R = R') ∧
        (∀ R ∈ 𝓡, #{z ∈ I | ‖corr (ψ z) (R.poly z)‖ < η} ≤ k / 50) ∧
        ‖productMean I k ψ - ∑ R ∈ 𝓡, R.term ψ‖ ≤ 2 ^ (-(C * n)) := by
  classical
  obtain ⟨a₁, expand⟩ := expansion
  obtain ⟨a₂, list⟩ := few_large_relations
  obtain ⟨a, large⟩ := ((forLargeK_log a₁).and ((forLargeK_log a₂).and (.le fun _ _ => 72))).exists_const
  set d := ⌈9 / α⌉₊
  have hd : 1 ≤ d := Nat.ceil_pos.2 (by positivity)
  have hdα : 9 ≤ d * α := (div_le_iff₀ hα).1 (Nat.le_ceil _)
  have hC' : 1 ≤ C * d := one_le_mul_of_one_le_of_one_le hC (Nat.one_le_cast.2 hd)
  refine ⟨2⁻¹ ^ ((⌈C * d⌉₊ + 1) * 100), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 ^ (C * d * 2 ^ (a * d)) / α)]
    with n many k rate le p _ I card hp ψ hψ
  have many : 2 ^ (C * d * 2 ^ (a * d)) ≤ (k : ℝ) := ((div_le_iff₀' hα).1 many).trans rate
  have steps : (9 * n : ℝ) ≤ d * k := by
    nlinarith only [mul_le_mul_of_nonneg_left rate d.cast_nonneg, mul_le_mul_of_nonneg_right hdα n.cast_nonneg]
  obtain ⟨large₁, large₂, hk⟩ := large d k (C * d) hd hC'
    ((le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) many)).2 many)
  have config : IsConfiguration I d k := .of_steps card hk le (by exact_mod_cast steps) hp
  obtain ⟨𝓡, count, lists⟩ := list d k (C * d) hd hC' (large₂ _ (Nat.le_ceil _)) p I config (fun z => {ψ z})
    (fun _ => by simpa using one_le_rpow one_le_two (zero_le_one.trans hC')) (by simpa using hψ)
  obtain ⟨distinct, complete⟩ := lists ψ fun _ => mem_singleton_self _
  -- Keep only the large relations.
  have lists : ListsLarge {R ∈ 𝓡 | R.IsLarge (C * d) ψ} (C * d) ψ :=
    ⟨fun R hR R' hR' => distinct R (mem_filter.1 hR).1 R' (mem_filter.1 hR').1, fun R big =>
      let ⟨R', hR', same⟩ := complete R big
      ⟨R', mem_filter.2 ⟨hR', big.trans_eq (by rw [same.term_eq])⟩, same⟩⟩
  have count := (Nat.cast_le.2 (card_filter_le 𝓡 fun R => R.IsLarge (C * d) ψ)).trans count
  have error := expand d k (C * d) hC' (large₁ _ (Nat.le_ceil _)) p I config ψ hψ _
    (count.trans (few_le_sqrt (by omega))) lists
  refine ⟨_, count, lists.distinct, fun R hR => ?_, error.trans (rpow_le_rpow_of_exponent_le one_le_two
    (by nlinarith only [steps, hC, n.cast_nonneg (α := ℝ)]))⟩
  have cost := R.card_uncorrelated_le hψ ((half_pow_le_rpow (Nat.le_ceil _) k).trans (mem_filter.1 hR).2)
    ((⌈C * d⌉₊ + 1) * 100)
  rw [mul_assoc, mul_comm 100] at cost
  exact card_le_of_imp_or R.card_roots_le
    ((Nat.le_div_iff_mul_le (by norm_num)).2 (Nat.le_of_mul_le_mul_left cost (Nat.succ_pos _)))
    fun z _ weak => (eq_or_ne _ 0).imp_right (⟨·, weak⟩)

end ShamirLeakage
