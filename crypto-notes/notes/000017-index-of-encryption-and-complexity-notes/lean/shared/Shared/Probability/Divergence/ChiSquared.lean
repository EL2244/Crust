import Shared.Probability.Divergence.KullbackLeibler

/-!
# The χ² divergence

`1 + chiSq μ ν` is the second moment of the likelihood ratio, which cryptographers call the Rényi divergence of order two.
-/

noncomputable section

open Real Law

variable {α β ι : Type*} {μ ν : Law α} {c d : ℝ}

theorem chiSq_nonneg (μ ν : Law α) : 0 ≤ chiSq μ ν := ν.ex_nonneg _ fun _ => sq_nonneg _
positivity_lemma chiSq_nonneg

@[simp] theorem chiSq_self (μ : Law α) : chiSq μ μ = 0 :=
  (μ.ex_congr_support fun a ha => by simp [div_self (mass_pos ha).ne']).trans (μ.ex_const 0)

theorem chiSq_eq_sum [Fintype α] (μ ν : Law α) : chiSq μ ν = ∑ a, (μ.mass a - ν.mass a) ^ 2 / ν.mass a := by
  rw [chiSq, ex_eq_sum_mass]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ν.mass a = 0
  · simp [h]
  · field_simp

theorem one_add_chiSq_eq_ex_sq (h : μ.support ⊆ ν.support) :
    1 + chiSq μ ν = ν.ex fun a => (μ.mass a / ν.mass a) ^ 2 := by
  simp only [chiSq, sub_sq, ex_add, ex_sub, ex_const, mul_one, ex_const_mul, ex_ratio h]
  ring

theorem one_add_chiSq_eq_ex_ratio (h : μ.support ⊆ ν.support) : 1 + chiSq μ ν = μ.ex fun a => μ.mass a / ν.mass a := by
  simp only [one_add_chiSq_eq_ex_sq h, sq, ex_ratio_mul h]

theorem one_add_chiSq_eq_sum [Fintype α] (h : μ.support ⊆ ν.support) :
    1 + chiSq μ ν = ∑ a, μ.mass a ^ 2 / ν.mass a := by
  simp only [one_add_chiSq_eq_ex_ratio h, ex_eq_sum_mass, sq, mul_div_assoc]

theorem one_add_chiSq_unif [Fintype α] [Nonempty α] (μ : Law α) :
    1 + chiSq μ (unif α) = Fintype.card α * μ.collision := by
  rw [one_add_chiSq_eq_ex_ratio μ.support_subset_support_unif, collision, ← ex_const_mul]
  exact μ.ex_congr fun a => by rw [mass_unif, one_div, div_inv_eq_mul, mul_comm]

/-! ## What the divergence controls -/

theorem sq_ex_sub_ex_le_chiSq_mul_variance (h : μ.support ⊆ ν.support) (φ : α → ℝ) :
    (μ.ex φ - ν.ex φ) ^ 2 ≤ chiSq μ ν * ν.variance φ := by
  have cov : (ν.ex fun a => (μ.mass a / ν.mass a - 1) * (φ a - ν.ex φ)) = μ.ex φ - ν.ex φ := by
    simp only [sub_mul, one_mul, ex_sub, ex_ratio_mul h, ex_const, sub_self, sub_zero]
  exact cov ▸ ν.ex_mul_sq_le _ _

theorem sq_ex_le_one_add_chiSq_mul (h : μ.support ⊆ ν.support) (φ : α → ℝ) :
    μ.ex φ ^ 2 ≤ (1 + chiSq μ ν) * ν.ex fun a => φ a ^ 2 := by
  rw [one_add_chiSq_eq_ex_sq h, ← ex_ratio_mul h φ]
  exact ν.ex_mul_sq_le _ _

/-- Preservation of probability: an event that is likely under `μ` is not too unlikely under `ν`. -/
theorem sq_pr_le_one_add_chiSq_mul (h : μ.support ⊆ ν.support) (E : α → Prop) :
    μ.pr E ^ 2 ≤ (1 + chiSq μ ν) * ν.pr E :=
  (sq_ex_le_one_add_chiSq_mul h _).trans_eq (congrArg _ (ν.ex_congr fun a => by split_ifs <;> norm_num))

theorem sq_pr_sub_pr_le_chiSq_mul (h : μ.support ⊆ ν.support) (E : α → Prop) :
    (μ.pr E - ν.pr E) ^ 2 ≤ chiSq μ ν * (ν.pr E * (1 - ν.pr E)) := by
  classical
  have bound := sq_ex_sub_ex_le_chiSq_mul_variance h fun a => if E a then 1 else 0
  have square (a : α) : (if E a then (1 : ℝ) else 0) ^ 2 = if E a then 1 else 0 := by split_ifs <;> norm_num
  simp only [variance_eq, square, ← pr_eq] at bound
  linarith

theorem four_mul_statDist_sq_le_chiSq (h : μ.support ⊆ ν.support) : 4 * statDist μ ν ^ 2 ≤ chiSq μ ν := by
  rw [statDist_eq_pr_sub_pr]
  generalize (fun a => ν.mass a < μ.mass a) = E
  linarith [sq_pr_sub_pr_le_chiSq_mul h E, mul_nonneg (chiSq_nonneg μ ν) (sq_nonneg (2 * ν.pr E - 1))]

theorem statDist_le_sqrt_chiSq (h : μ.support ⊆ ν.support) : statDist μ ν ≤ √(chiSq μ ν) / 2 :=
  (le_div_iff₀ two_pos).2 (le_sqrt_of_sq_le (by linarith [four_mul_statDist_sq_le_chiSq h]))

theorem klDiv_le_log_one_add_chiSq (h : μ.support ⊆ ν.support) : klDiv μ ν ≤ log (1 + chiSq μ ν) := by
  have jensen := ex_log_le_klDiv_add_log (Finset.Subset.refl μ.support)
    (fun a => div_nonneg (μ.mass_nonneg a) (ν.mass_nonneg a)) fun a ha => ratio_pos h ha
  rwa [klDiv_self, zero_add, ← one_add_chiSq_eq_ex_ratio h] at jensen

theorem klDiv_le_chiSq (h : μ.support ⊆ ν.support) : klDiv μ ν ≤ chiSq μ ν := by
  linarith [klDiv_le_log_one_add_chiSq h, log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (chiSq_nonneg μ ν))]

theorem one_add_chiSq_le_of_mass_le {C : ℝ} (h : ∀ a, μ.mass a ≤ C * ν.mass a) : 1 + chiSq μ ν ≤ C :=
  have sub := support_subset_of_mass_le_mul h
  (one_add_chiSq_eq_ex_ratio sub).trans_le (μ.ex_le_const_support fun a ha => (div_le_iff₀ (mass_pos (sub ha))).2 (h a))

/-! ## Data processing, products and mixtures -/

theorem chiSq_bind_le (h : μ.support ⊆ ν.support) (f : α → Law β) : chiSq (μ.bind f) (ν.bind f) ≤ chiSq μ ν := by
  have sub := support_bind_mono h (f := f) fun _ _ => Finset.Subset.refl _
  have key : (1 + chiSq (μ.bind f) (ν.bind f)) ^ 2 ≤ (1 + chiSq μ ν) * (1 + chiSq (μ.bind f) (ν.bind f)) := by
    conv_lhs => rw [one_add_chiSq_eq_ex_ratio sub, ex_bind]
    rw [one_add_chiSq_eq_ex_sq sub, ex_bind]
    exact (sq_ex_le_one_add_chiSq_mul h _).trans
      (mul_le_mul_of_nonneg_left (ν.ex_mono fun a => (f a).ex_sq_le _) (by linarith [chiSq_nonneg μ ν]))
  rw [sq] at key
  linarith [le_of_mul_le_mul_right key (by linarith [chiSq_nonneg (μ.bind f) (ν.bind f)])]

theorem chiSq_map_le (h : μ.support ⊆ ν.support) (f : α → β) : chiSq (μ.map f) (ν.map f) ≤ chiSq μ ν :=
  chiSq_bind_le h _

theorem chiSq_map_of_injective (μ ν : Law α) {f : α → β} (h : Function.Injective f) :
    chiSq (μ.map f) (ν.map f) = chiSq μ ν := by simp only [chiSq, ex_map, mass_map_of_injective _ h]

theorem one_add_chiSq_prod (h : μ.support ⊆ ν.support) {μ' ν' : Law β} (h' : μ'.support ⊆ ν'.support) :
    1 + chiSq (μ.prod μ') (ν.prod ν') = (1 + chiSq μ ν) * (1 + chiSq μ' ν') := by
  rw [one_add_chiSq_eq_ex_ratio (support_prod_mono h h'), one_add_chiSq_eq_ex_ratio h, one_add_chiSq_eq_ex_ratio h',
    ← ex_prod_mul]
  simp only [mass_prod, mul_div_mul_comm]

theorem one_add_chiSq_pi [Fintype ι] {A : ι → Type*} {μ ν : ∀ i, Law (A i)} (h : ∀ i, (μ i).support ⊆ (ν i).support) :
    1 + chiSq (Law.pi μ) (Law.pi ν) = ∏ i, (1 + chiSq (μ i) (ν i)) := by
  simp only [one_add_chiSq_eq_ex_ratio (support_pi_mono h), one_add_chiSq_eq_ex_ratio (h _), ← ex_pi_prod, mass_pi,
    Finset.prod_div_distrib]

theorem one_add_chiSq_iid [Fintype ι] (h : μ.support ⊆ ν.support) :
    1 + chiSq (μ.iid ι) (ν.iid ι) = (1 + chiSq μ ν) ^ Fintype.card ι := by
  simpa using one_add_chiSq_pi fun _ : ι => h

/-- Two experiments with the same first step. -/
theorem chiSq_twoStep (μ : Law α) (f g : α → Law β) :
    chiSq (μ.bind fun a => (f a).map fun b => (a, b)) (μ.bind fun a => (g a).map fun b => (a, b)) =
      μ.ex fun a => chiSq (f a) (g a) := by
  simp only [chiSq, ex_bind, ex_map, mass_twoStep]
  exact μ.ex_congr_support fun a ha => by simp only [mul_div_mul_left _ _ (mass_pos ha).ne']

/-- The divergence is jointly convex. -/
theorem chiSq_bind_le_ex (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    chiSq (μ.bind f) (μ.bind g) ≤ μ.ex fun a => chiSq (f a) (g a) :=
  (chiSq_map_le (support_bind_mono (Finset.Subset.refl _) fun a ha => support_map_mono (h a ha) fun b => (a, b))
    Prod.snd).trans_eq (chiSq_twoStep μ f g)

/-- The second moment of a mixture, in terms of two independent components. -/
theorem one_add_chiSq_mixture (μ : Law α) {f : α → Law β} {ρ : Law β} (h : ∀ a ∈ μ.support, (f a).support ⊆ ρ.support) :
    1 + chiSq (μ.bind f) ρ =
      μ.ex fun a => μ.ex fun a' => ρ.ex fun b => (f a).mass b / ρ.mass b * ((f a').mass b / ρ.mass b) := by
  rw [one_add_chiSq_eq_ex_sq fun b hb => (mem_support_bind.1 hb).elim fun a ha => h a ha.1 ha.2]
  simp only [μ.ex_comm ρ]
  simp only [ex_const_mul, ex_mul_const, ex_div_const, mass_bind, sq]

namespace ChiSqAtMost

theorem nonneg (h : ChiSqAtMost μ ν c) : 0 ≤ c := (chiSq_nonneg μ ν).trans h.2
theorem mono (h : ChiSqAtMost μ ν c) (le : c ≤ d) : ChiSqAtMost μ ν d := ⟨h.1, h.2.trans le⟩
theorem bind_left (h : ChiSqAtMost μ ν c) (f : α → Law β) : ChiSqAtMost (μ.bind f) (ν.bind f) c :=
  ⟨support_bind_mono h.1 fun _ _ => Finset.Subset.refl _, (chiSq_bind_le h.1 f).trans h.2⟩
theorem map (h : ChiSqAtMost μ ν c) (f : α → β) : ChiSqAtMost (μ.map f) (ν.map f) c := h.bind_left _
theorem iid (h : ChiSqAtMost μ ν c) (ι : Type*) [Fintype ι] :
    ChiSqAtMost (μ.iid ι) (ν.iid ι) ((1 + c) ^ Fintype.card ι - 1) :=
  ⟨support_pi_mono fun _ => h.1, le_sub_iff_add_le'.2 ((one_add_chiSq_iid h.1).trans_le
    (pow_le_pow_left₀ (by linarith [chiSq_nonneg μ ν]) (by linarith [h.2]) _))⟩
theorem klAtMost (h : ChiSqAtMost μ ν c) : KLAtMost μ ν c := ⟨h.1, (klDiv_le_chiSq h.1).trans h.2⟩
theorem close (h : ChiSqAtMost μ ν c) : Close (√c / 2) μ ν :=
  statDist_le_iff.1 (by linarith [statDist_le_sqrt_chiSq h.1, sqrt_le_sqrt h.2])
theorem sq_pr_le (h : ChiSqAtMost μ ν c) (E : α → Prop) : μ.pr E ^ 2 ≤ (1 + c) * ν.pr E :=
  (sq_pr_le_one_add_chiSq_mul h.1 E).trans (mul_le_mul_of_nonneg_right (by linarith [h.2]) (ν.pr_nonneg E))

end ChiSqAtMost
