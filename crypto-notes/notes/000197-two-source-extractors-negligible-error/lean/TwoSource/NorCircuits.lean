import TwoSource.NorCircuits.Products

/-!
# Layered NOR circuits with biased inputs (Section 8)

This is the voting rule by itself. Its good inputs are rarely 1 and almost `t`-wise independent, and its bad inputs are
arbitrary. Theorem 8.2 says that the vote is *fair*, in that no result is more than twice as likely as it should be,
and *simple*, in that every result is close to a signed sum of short products of literals. The steps are:

* `sandwich`: every node lies between two bounds that ignore the bad inputs;
* `mean_output`: for independent inputs, both bounds on an output would be almost fair;
* `bounds_almostIndependent`: by truncated inclusion–exclusion, bounded independence is as good;
* `products_approximated`: the same truncation expands a product of nodes, with the bad inputs kept as factors.

Here it only remains to write a result as a signed sum of products of outputs.
-/

noncomputable section

namespace TwoSource.NorCircuit

open Finset Classical

variable {V Ω J : Type} [Fintype J] {C : NorCircuit V Ω} {μ : Law Ω} {P : Parameters}

/-! ## A result is a signed sum of products -/

theorem expand_result (σ : J → Prop) (b : J → ℝ) : (∏ j, if σ j then b j else 1 - b j) =
    ∑ S ∈ (univ.filter (¬σ ·)).powerset, (-1) ^ #S * ∏ j ∈ univ.filter σ ∪ S, b j := by
  rw [prod_ite, prod_sub, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_union (disjoint_left.2 fun j yes no => (mem_filter.1 (mem_powerset.1 hS no)).2 (mem_filter.1 yes).2),
    prod_const_one]
  ring

theorem indicator_result (σ : J → Prop) (E : J → Ω → Prop) : (indicator fun ω => ∀ j, (E j ω ↔ σ j)) = fun ω =>
    ∑ S ∈ (univ.filter (¬σ ·)).powerset, (-1) ^ #S * indicator (fun ω => ∀ j ∈ univ.filter σ ∪ S, E j ω) ω := by
  have := indicator_forall univ fun j ω => E j ω ↔ σ j
  simp only [mem_univ, true_implies] at this
  simp only [this, indicator_forall, ← expand_result]
  refine funext fun ω => prod_congr rfl fun j _ => ?_
  by_cases h : σ j <;> by_cases h' : E j ω <;> simp [indicator, h, h']

theorem card_powerset_le {M : ℕ} (s : Finset J) (few : Fintype.card J ≤ M) : #s.powerset ≤ 2 ^ M :=
  (card_powerset s).trans_le (Nat.pow_le_pow_right two_pos ((card_le_univ s).trans few))

/-- The probabilities of almost independent events almost multiply, whichever of the events are to occur. -/
theorem AlmostIndependent.pr_result_le {G : Set V} {E : V → Ω → Prop} {m : V → ℝ} {T : ℕ} {δ : ℝ}
    (h : AlmostIndependent μ G E m T δ) {r : J → V} (σ : J → Prop) (few : Fintype.card J ≤ T) (mem : ∀ j, r j ∈ G)
    (distinct : Function.Injective r) :
    (μ.pr fun ω => ∀ j, (E (r j) ω ↔ σ j)) ≤ (∏ j, if σ j then m (r j) else 1 - m (r j)) + 2 ^ T * δ := by
  have near (U : Finset J) : |(μ.pr fun ω => ∀ j ∈ U, E (r j) ω) - ∏ j ∈ U, m (r j)| ≤ δ := by
    simpa only [forall_mem_image, prod_image distinct.injOn] using
      h (U.image r) (forall_mem_image.2 fun j _ => mem j) (card_image_le.trans ((card_le_univ U).trans few))
  rw [← ex_indicator, indicator_result σ fun j => E (r j), expand_result, μ.ex_sum, ← sub_le_iff_le_add',
    ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ δ fun S _ => (le_abs_self _).trans ?_).trans ?_
  · rw [μ.ex_const_mul, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact near _
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_powerset_le _ few) ((abs_nonneg _).trans (near ∅))

/-- Biases of `1 / (4 M)` in at most `M` elections do not even double a probability: inequality (2.1). -/
theorem Parameters.less_than_twice (P : Parameters) {m : ℕ} (few : m ≤ P.M) :
    (1 / 2 + P.η P.H / 4) ^ m + 2 ^ P.M * P.δ P.H ≤ 2 * 2⁻¹ ^ m := by
  have pos := P.η_pos P.H
  have small : m * P.η P.H ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast few) pos.le).trans (P.M_mul_η_le le_rfl)
  have bias : (1 + P.η P.H / 2) ^ m ≤ 7 / 4 :=
    calc _ ≤ Real.exp (1 / 2) := (Real.one_add_pow_le_exp_mul (by linarith) m).trans (Real.exp_le_exp.2 (by linarith))
      _ ≤ _ := (Real.exp_le_one_add_add_sq (by norm_num)).trans (by norm_num)
  have error : 2 ^ P.M * P.δ P.H ≤ 2⁻¹ ^ (m + 2) := by
    rw [Parameters.δ, P.T_top]
    exact_mod_cast mul_half_pow_le (le_refl (2 ^ P.M)) (by nlinarith [P.le_g, P.M_pos])
  rw [show 1 / 2 + P.η P.H / 4 = 2⁻¹ * (1 + P.η P.H / 2) by ring, mul_pow]
  rw [pow_add] at error
  linarith [mul_le_mul_of_nonneg_left bias (show (0 : ℝ) ≤ 2⁻¹ ^ m by positivity)]

/-! ## Theorem 8.2 -/

/-- **Theorem 8.2(a).** If no exceptional node lies within two layers of the outputs `r j`, then none of their results
is more than twice as likely as the average. -/
theorem Admissible.fair (h : C.Admissible μ P) (r : J → V) (σ : J → Prop) (few : Fintype.card J ≤ P.M)
    (outputs : ∀ j, r j ∈ C.good P.H) (distinct : Function.Injective r)
    (clean : ∀ j, ∀ c ∈ C.children (P.H - 1) (r j), C.Clean (P.H - 1) c) :
    (μ.pr fun ω => ∀ j, (C.value P.H (r j) ω ↔ σ j)) ≤ 2 * 2⁻¹ ^ Fintype.card J := by
  -- Let all the bad inputs push for `σ`: take the upper bound on an output that is to be 1, and otherwise the lower.
  obtain ⟨χ, hχ⟩ : ∃ χ : V → Bool, ∀ j, χ (r j) = decide (σ j) :=
    ⟨fun v => decide (∃ j, r j = v ∧ σ j), fun j => by simp [distinct.eq_iff]⟩
  calc _ ≤ μ.pr fun ω => ∀ j, (C.bound P.H (χ (r j)) (r j) ω ↔ σ j) := μ.pr_mono fun ω result j => by
        have between := sandwich (outputs j) ω
        by_cases one : σ j
        · simpa [hχ, one] using between.2 ((result j).2 one)
        · simpa [hχ, one] using mt between.1 (mt (result j).1 one)
    _ ≤ (∏ j, if σ j then C.mean P.p P.H (χ (r j)) (r j) else 1 - C.mean P.p P.H (χ (r j)) (r j)) +
          2 ^ P.M * P.δ P.H :=
        (P.T_top ▸ h.bounds_almostIndependent le_rfl χ).pr_result_le σ few outputs distinct
    _ ≤ (1 / 2 + P.η P.H / 4) ^ Fintype.card J + 2 ^ P.M * P.δ P.H := by
        rw [add_le_add_iff_right, ← card_univ, ← prod_const]
        refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
        · obtain ⟨_, _⟩ := C.mean_mem P P.H (χ (r j)) (r j)
          split_ifs <;> linarith
        · obtain ⟨_, _⟩ := abs_le.1 (h.mean_output (outputs j) (clean j) (χ (r j)))
          split_ifs <;> linarith
    _ ≤ _ := P.less_than_twice few

/-- **Theorem 8.2(b).** Every result of up to `M` outputs is extremely close to a signed sum of products of at most
`W t` literals. -/
theorem Admissible.simple (h : C.Admissible μ P) (r : J → V) (σ : J → Prop) (few : Fintype.card J ≤ P.M)
    (outputs : ∀ j, r j ∈ C.good P.H) :
    Approximated μ (conjunctions (C.literals P.H) (P.W * P.t)) (indicator fun ω => ∀ j, (C.value P.H (r j) ω ↔ σ j))
      (2 ^ P.M * P.W ^ (2 * P.t)) (2⁻¹ ^ (2 * P.M)) := by
  have product (U : Finset J) := h.products_approximated le_rfl (U.image r) (forall_mem_image.2 fun j _ => outputs j)
    (card_image_le.trans ((card_le_univ U).trans (P.T_top ▸ few)))
  simp only [forall_mem_image] at product
  obtain ⟨short, terms⟩ := P.width_logTerms_le le_rfl
  rw [indicator_result σ fun j => C.value P.H (r j)]
  refine (Approximated.sum _ fun S _ => (product (univ.filter σ ∪ S)).sign #S).mono
    (conjunctions_mono subset_rfl (by omega)) ?_ ?_
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul (card_powerset_le _ few)
      (Nat.pow_le_pow_right (by have := P.balanced.three_le; omega) (by omega))
  · rw [sum_const, nsmul_eq_mul, Parameters.δ, P.T_top]
    exact mul_half_pow_le (card_powerset_le _ few) (by nlinarith [P.le_g, P.M_pos])

end TwoSource.NorCircuit
