import Shared.Probability.Divergence.KullbackLeibler
import Shared.LinearAlgebra.Estimates

/-! # The Bhattacharyya coefficient and the Hellinger distance -/

noncomputable section

open Real Law

variable {α β ι : Type*} {μ ν : Law α} {s : Finset α}

private theorem exists_cover (μ ν : Law α) : ∃ s : Finset α, μ.support ⊆ s ∧ ν.support ⊆ s :=
  open Classical in ⟨μ.support ∪ ν.support, Finset.subset_union_left, Finset.subset_union_right⟩

theorem bhattacharyya_eq_sum_of_subset (h : μ.support ⊆ s) (ν : Law α) :
    bhattacharyya μ ν = ∑ a ∈ s, √(μ.mass a) * √(ν.mass a) := by
  simp only [bhattacharyya, sqrt_mul (μ.mass_nonneg _)]
  exact Finset.sum_subset h fun a _ ha => by rw [mass_eq_zero ha, sqrt_zero, zero_mul]

theorem bhattacharyya_eq_sum [Fintype α] (μ ν : Law α) : bhattacharyya μ ν = ∑ a, √(μ.mass a) * √(ν.mass a) :=
  bhattacharyya_eq_sum_of_subset (Finset.subset_univ _) ν

theorem bhattacharyya_eq_ex (μ ν : Law α) : bhattacharyya μ ν = μ.ex fun a => √(ν.mass a / μ.mass a) := by
  rw [bhattacharyya_eq_sum_of_subset (Finset.Subset.refl _), ex_eq_sum_support]
  exact Finset.sum_congr rfl fun a _ => by rw [sqrt_div (ν.mass_nonneg a), mul_div_left_comm, div_sqrt, mul_comm]

theorem bhattacharyya_comm (μ ν : Law α) : bhattacharyya μ ν = bhattacharyya ν μ := by
  obtain ⟨s, hμ, hν⟩ := exists_cover μ ν
  simp only [bhattacharyya_eq_sum_of_subset hμ, bhattacharyya_eq_sum_of_subset hν, mul_comm]

theorem bhattacharyya_nonneg (μ ν : Law α) : 0 ≤ bhattacharyya μ ν := Finset.sum_nonneg fun _ _ => sqrt_nonneg _

@[simp] theorem bhattacharyya_self (μ : Law α) : bhattacharyya μ μ = 1 := by
  simp only [bhattacharyya, sqrt_mul_self (μ.mass_nonneg _), sum_support_mass]

theorem hellingerSq_eq_half_sum_of_subset (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) :
    hellingerSq μ ν = (∑ a ∈ s, (√(μ.mass a) - √(ν.mass a)) ^ 2) / 2 := by
  simp only [hellingerSq, bhattacharyya_eq_sum_of_subset hμ, sub_sq, sq_sqrt (mass_nonneg _ _), mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_mass_of_subset hμ, ν.sum_mass_of_subset hν]
  ring

theorem hellingerSq_eq_half_sum [Fintype α] (μ ν : Law α) :
    hellingerSq μ ν = (∑ a, (√(μ.mass a) - √(ν.mass a)) ^ 2) / 2 :=
  hellingerSq_eq_half_sum_of_subset (Finset.subset_univ _) (Finset.subset_univ _)

theorem hellingerSq_nonneg (μ ν : Law α) : 0 ≤ hellingerSq μ ν := by
  obtain ⟨s, hμ, hν⟩ := exists_cover μ ν
  rw [hellingerSq_eq_half_sum_of_subset hμ hν]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two

positivity_lemma bhattacharyya_nonneg hellingerSq_nonneg

theorem bhattacharyya_le_one (μ ν : Law α) : bhattacharyya μ ν ≤ 1 := sub_nonneg.1 (hellingerSq_nonneg μ ν)
theorem hellingerSq_le_one (μ ν : Law α) : hellingerSq μ ν ≤ 1 := sub_le_self _ (bhattacharyya_nonneg μ ν)
theorem hellingerSq_comm (μ ν : Law α) : hellingerSq μ ν = hellingerSq ν μ := congrArg (1 - ·) (bhattacharyya_comm μ ν)
@[simp] theorem hellingerSq_self (μ : Law α) : hellingerSq μ μ = 0 := by simp [hellingerSq]

/-! ## Products -/

theorem bhattacharyya_prod (μ ν : Law α) (μ' ν' : Law β) :
    bhattacharyya (μ.prod μ') (ν.prod ν') = bhattacharyya μ ν * bhattacharyya μ' ν' := by
  simp only [bhattacharyya_eq_ex, ← ex_prod_mul, mass_prod, mul_div_mul_comm,
    sqrt_mul (div_nonneg (ν.mass_nonneg _) (μ.mass_nonneg _))]

theorem bhattacharyya_pi [Fintype ι] {A : ι → Type*} (μ ν : ∀ i, Law (A i)) :
    bhattacharyya (Law.pi μ) (Law.pi ν) = ∏ i, bhattacharyya (μ i) (ν i) := by
  simp only [bhattacharyya_eq_ex, ← ex_pi_prod, mass_pi, ← Finset.prod_div_distrib]
  exact ex_congr _ fun x => sqrt_prod _ fun i _ => div_nonneg (mass_nonneg _ _) (mass_nonneg _ _)

theorem bhattacharyya_iid [Fintype ι] (μ ν : Law α) :
    bhattacharyya (μ.iid ι) (ν.iid ι) = bhattacharyya μ ν ^ Fintype.card ι := by
  simpa using bhattacharyya_pi (fun _ : ι => μ) fun _ => ν

theorem hellingerSq_prod_le (μ ν : Law α) (μ' ν' : Law β) :
    hellingerSq (μ.prod μ') (ν.prod ν') ≤ hellingerSq μ ν + hellingerSq μ' ν' := by
  have := mul_nonneg (hellingerSq_nonneg μ ν) (hellingerSq_nonneg μ' ν')
  simp only [hellingerSq, bhattacharyya_prod] at this ⊢
  linarith

theorem hellingerSq_pi_le [Fintype ι] {A : ι → Type*} (μ ν : ∀ i, Law (A i)) :
    hellingerSq (Law.pi μ) (Law.pi ν) ≤ ∑ i, hellingerSq (μ i) (ν i) := by
  have := one_sub_sum_le_prod_one_sub Finset.univ (fun i _ => hellingerSq_nonneg (μ i) (ν i))
    fun i _ => hellingerSq_le_one _ _
  simp only [hellingerSq, bhattacharyya_pi, sub_sub_cancel] at this ⊢
  linarith

theorem hellingerSq_iid_le [Fintype ι] (μ ν : Law α) :
    hellingerSq (μ.iid ι) (ν.iid ι) ≤ Fintype.card ι * hellingerSq μ ν := by
  simpa using hellingerSq_pi_le (fun _ : ι => μ) fun _ => ν

/-! ## Data processing and convexity -/

theorem sum_mul_bhattacharyya_le_bind (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) (f g : α → Law β) :
    ∑ a ∈ s, √(μ.mass a) * √(ν.mass a) * bhattacharyya (f a) (g a) ≤ bhattacharyya (μ.bind f) (ν.bind g) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset β, ∀ a ∈ s, (f a).support ⊆ t :=
    ⟨s.biUnion fun a => (f a).support, fun a ha b hb => Finset.mem_biUnion.2 ⟨a, ha, hb⟩⟩
  rw [bhattacharyya_eq_sum_of_subset (s := t) fun b hb => (mem_support_bind.1 hb).elim fun a ha => ht a (hμ ha.1) ha.2,
    Finset.sum_congr rfl fun a ha => by rw [bhattacharyya_eq_sum_of_subset (ht a ha), Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mass_bind, mass_bind, μ.ex_eq_sum_of_subset hμ, ν.ex_eq_sum_of_subset hν]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) (sum_sqrt_mul_sqrt_le s
    (fun _ => mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) fun _ => mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
  rw [sqrt_mul (mass_nonneg _ _), sqrt_mul (mass_nonneg _ _), mul_mul_mul_comm]

theorem bhattacharyya_le_bind (μ ν : Law α) (f : α → Law β) : bhattacharyya μ ν ≤ bhattacharyya (μ.bind f) (ν.bind f) := by
  obtain ⟨s, hμ, hν⟩ := exists_cover μ ν
  simpa only [bhattacharyya_eq_sum_of_subset hμ, bhattacharyya_self, mul_one] using
    sum_mul_bhattacharyya_le_bind hμ hν f f

theorem bhattacharyya_le_map (μ ν : Law α) (f : α → β) : bhattacharyya μ ν ≤ bhattacharyya (μ.map f) (ν.map f) :=
  bhattacharyya_le_bind μ ν _

theorem ex_bhattacharyya_le (μ : Law α) (f g : α → Law β) :
    (μ.ex fun a => bhattacharyya (f a) (g a)) ≤ bhattacharyya (μ.bind f) (μ.bind g) := by
  simpa only [ex_eq_sum_support, mul_self_sqrt (μ.mass_nonneg _)] using
    sum_mul_bhattacharyya_le_bind (Finset.Subset.refl μ.support) (Finset.Subset.refl μ.support) f g

theorem hellingerSq_bind_le (μ ν : Law α) (f : α → Law β) : hellingerSq (μ.bind f) (ν.bind f) ≤ hellingerSq μ ν :=
  sub_le_sub_left (bhattacharyya_le_bind μ ν f) 1

theorem hellingerSq_map_le (μ ν : Law α) (f : α → β) : hellingerSq (μ.map f) (ν.map f) ≤ hellingerSq μ ν :=
  hellingerSq_bind_le μ ν _

theorem hellingerSq_bind_le_ex (μ : Law α) (f g : α → Law β) :
    hellingerSq (μ.bind f) (μ.bind g) ≤ μ.ex fun a => hellingerSq (f a) (g a) := by
  simp only [hellingerSq, ex_sub, ex_const]
  exact sub_le_sub_left (ex_bhattacharyya_le μ f g) 1

/-! ## The Hellinger distance is a metric -/

theorem sqrt_hellingerSq_triangle (μ ν ρ : Law α) : √(hellingerSq μ ρ) ≤ √(hellingerSq μ ν) + √(hellingerSq ν ρ) := by
  classical
  obtain ⟨s, hμ, hν, hρ⟩ : ∃ s : Finset α, μ.support ⊆ s ∧ ν.support ⊆ s ∧ ρ.support ⊆ s :=
    ⟨μ.support ∪ ν.support ∪ ρ.support, fun a h => by simp [h], fun a h => by simp [h], fun a h => by simp [h]⟩
  rw [hellingerSq_eq_half_sum_of_subset hμ hρ, hellingerSq_eq_half_sum_of_subset hμ hν,
    hellingerSq_eq_half_sum_of_subset hν hρ]
  simp only [sqrt_div' _ (zero_le_two (α := ℝ)), ← add_div]
  refine div_le_div_of_nonneg_right (sqrt_le_iff.2 ⟨by positivity, ?_⟩) (sqrt_nonneg _)
  have cross := sum_mul_le_sqrt_mul_sqrt s (fun a => √(μ.mass a) - √(ν.mass a)) fun a => √(ν.mass a) - √(ρ.mass a)
  rw [add_sq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_congr rfl fun a _ => by rw [← sub_add_sub_cancel _ √(ν.mass a), add_sq, mul_assoc],
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- The square roots of the means of a test differ by at most `‖√μ - √ν‖₂`. This suits events of small probability. -/
theorem sq_sqrt_ex_sub_le_hellingerSq (μ ν : Law α) {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    (√(μ.ex φ) - √(ν.ex φ)) ^ 2 ≤ 2 * hellingerSq μ ν := by
  obtain ⟨s, hμ, hν⟩ := exists_cover μ ν
  have cross := sum_sqrt_mul_sqrt_le s (fun a => mul_nonneg (μ.mass_nonneg a) (h0 a))
    fun a => mul_nonneg (ν.mass_nonneg a) (h0 a)
  have each : ∑ a ∈ s, (√(μ.mass a * φ a) - √(ν.mass a * φ a)) ^ 2 ≤ 2 * hellingerSq μ ν := by
    rw [hellingerSq_eq_half_sum_of_subset hμ hν, mul_div_cancel₀ _ two_ne_zero]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [sqrt_mul' _ (h0 a), sqrt_mul' _ (h0 a), ← sub_mul, mul_pow, sq_sqrt (h0 a)]
    exact mul_le_of_le_one_right (sq_nonneg _) (h1 a)
  simp only [sub_sq, sq_sqrt (mul_nonneg (mass_nonneg _ _) (h0 _)), mul_assoc (2 : ℝ), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at each
  rw [← μ.ex_eq_sum_of_subset hμ, ← ν.ex_eq_sum_of_subset hν] at each cross
  linarith [sq_sqrt (μ.ex_nonneg φ h0), sq_sqrt (ν.ex_nonneg φ h0)]

/-! ## Comparisons -/

theorem hellingerSq_le_statDist (μ ν : Law α) : hellingerSq μ ν ≤ statDist μ ν := by
  obtain ⟨s, hμ, hν⟩ := exists_cover μ ν
  rw [hellingerSq_eq_half_sum_of_subset hμ hν, statDist_eq_half_sum_of_subset hμ hν]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) zero_le_two
  have key {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (x - y) ^ 2 ≤ |x ^ 2 - y ^ 2| := by
    rcases le_total x y with h | h
    · linarith [neg_abs_le (x ^ 2 - y ^ 2), mul_nonneg hx (sub_nonneg.2 h)]
    · linarith [le_abs_self (x ^ 2 - y ^ 2), mul_nonneg hy (sub_nonneg.2 h)]
  simpa only [sq_sqrt (mass_nonneg _ _)] using key (sqrt_nonneg (μ.mass a)) (sqrt_nonneg (ν.mass a))

theorem statDist_sq_le_one_sub_bhattacharyya_sq (μ ν : Law α) : statDist μ ν ^ 2 ≤ 1 - bhattacharyya μ ν ^ 2 := by
  obtain ⟨s, hμ, hν⟩ := exists_cover μ ν
  have factor (a : α) : |√(μ.mass a) + √(ν.mass a)| * |√(μ.mass a) - √(ν.mass a)| = |μ.mass a - ν.mass a| := by
    rw [← abs_mul, ← sq_sub_sq, sq_sqrt (mass_nonneg _ _), sq_sqrt (mass_nonneg _ _)]
  have bound := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => |√(μ.mass a) + √(ν.mass a)|)
    fun a => |√(μ.mass a) - √(ν.mass a)|
  simp only [factor, sq_abs, add_sq, sub_sq, sq_sqrt (mass_nonneg _ _), mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_mass_of_subset hμ, ν.sum_mass_of_subset hν,
    ← bhattacharyya_eq_sum_of_subset hμ] at bound
  rw [statDist_eq_half_sum_of_subset hμ hν]
  linarith

theorem statDist_sq_le_two_mul_hellingerSq (μ ν : Law α) : statDist μ ν ^ 2 ≤ 2 * hellingerSq μ ν := by
  rw [hellingerSq]
  linarith [statDist_sq_le_one_sub_bhattacharyya_sq μ ν, sq_nonneg (1 - bhattacharyya μ ν)]

theorem exp_neg_klDiv_div_two_le_bhattacharyya (h : μ.support ⊆ ν.support) :
    exp (-klDiv μ ν / 2) ≤ bhattacharyya μ ν := by
  have pos (a : α) (ha : a ∈ μ.support) : 0 < √(ν.mass a / μ.mass a) :=
    sqrt_pos.2 (div_pos (mass_pos (h ha)) (mass_pos ha))
  have half (a : α) : log √(ν.mass a / μ.mass a) = -log (μ.mass a / ν.mass a) / 2 := by
    rw [log_sqrt (div_nonneg (mass_nonneg _ _) (mass_nonneg _ _)), ← log_inv, inv_div]
  have jensen := ex_log_le_klDiv_add_log (Finset.Subset.refl μ.support) (fun _ => sqrt_nonneg _) pos
  simp only [half, ex_div_const, ex_neg, klDiv_self, zero_add] at jensen
  obtain ⟨a, ha, le⟩ := μ.exists_mem_le_ex fun a => √(ν.mass a / μ.mass a)
  rwa [bhattacharyya_eq_ex, ← le_log_iff_exp_le ((pos a ha).trans_le le)]

theorem two_mul_hellingerSq_le_klDiv (h : μ.support ⊆ ν.support) : 2 * hellingerSq μ ν ≤ klDiv μ ν := by
  rw [hellingerSq]
  linarith [exp_neg_klDiv_div_two_le_bhattacharyya h, add_one_le_exp (-klDiv μ ν / 2)]

/-- The Bretagnolle–Huber inequality. Unlike Pinsker's, it says something when the divergence is large. -/
theorem bretagnolle_huber (h : μ.support ⊆ ν.support) : statDist μ ν ^ 2 ≤ 1 - exp (-klDiv μ ν) := by
  have square := pow_le_pow_left₀ (exp_pos _).le (exp_neg_klDiv_div_two_le_bhattacharyya h) 2
  rw [sq (exp _), ← exp_add, add_halves] at square
  linarith [statDist_sq_le_one_sub_bhattacharyya_sq μ ν]

theorem statDist_le_one_sub_exp_neg_klDiv (h : μ.support ⊆ ν.support) : statDist μ ν ≤ 1 - exp (-klDiv μ ν) / 2 := by
  linarith [bretagnolle_huber h, sq_nonneg (1 - statDist μ ν)]
