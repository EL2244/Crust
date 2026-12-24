import Shared.Probability.Basic

/-! # One law inside another

The samplers of the scheme are uniform up to a factor very close to 1. A factor, unlike a statistical distance, says
something even about events that are rarer than the sampler's error. -/

noncomputable section
namespace EKEM

variable {α β : Type} {θ θ' : ℝ} {μ ν : Law α}

/-- The law `ν` is `μ` with probability `θ`, and otherwise something else. -/
def Inside (θ : ℝ) (μ ν : Law α) : Prop := ∀ a, θ * μ.mass a ≤ ν.mass a

namespace Inside

theorem ex (h : Inside θ μ ν) {φ : α → ℝ} (nonneg : ∀ a, 0 ≤ φ a) : θ * μ.ex φ ≤ ν.ex φ := by
  classical
  rw [μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := ν.support)),
    ν.ex_eq_sum_of_subset (Finset.subset_union_right (s₁ := μ.support)), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_assoc θ _ _ ▸ mul_le_mul_of_nonneg_right (h a) (nonneg a)

theorem pr (h : Inside θ μ ν) (E : α → Prop) : θ * μ.pr E ≤ ν.pr E := h.ex fun a => by split_ifs <;> norm_num

theorem ex_le (h : Inside θ μ ν) {φ : α → ℝ} (le_one : ∀ a, φ a ≤ 1) : ν.ex φ ≤ 1 - θ + θ * μ.ex φ := by
  have := h.ex (φ := fun a => 1 - φ a) fun a => sub_nonneg.2 (le_one a)
  simp only [Law.ex_sub, Law.ex_const] at this
  linarith

theorem bind (h : Inside θ μ ν) (f : α → Law β) : Inside θ (μ.bind f) (ν.bind f) :=
  fun b => h.ex fun a => (f a).mass_nonneg b

theorem mono (h : Inside θ μ ν) (le : θ' ≤ θ) : Inside θ' μ ν :=
  fun a => (mul_le_mul_of_nonneg_right le (μ.mass_nonneg a)).trans (h a)

theorem after (ρ : Law β) {μ ν : β → Law α} (h : ∀ b, Inside θ (μ b) (ν b)) : Inside θ (ρ.bind μ) (ρ.bind ν) :=
  fun a => (ρ.ex_const_mul θ fun b => (μ b).mass a).ge.trans (ρ.ex_mono fun b => h b a)

theorem prod {μ' ν' : Law β} (h : Inside θ μ ν) (h' : Inside θ' μ' ν') (nonneg : 0 ≤ θ') :
    Inside (θ * θ') (μ.prod μ') (ν.prod ν') := fun p => by
  rw [Law.mass_prod, Law.mass_prod, mul_mul_mul_comm]
  exact mul_le_mul (h _) (h' _) (mul_nonneg nonneg (μ'.mass_nonneg _)) (ν.mass_nonneg _)

theorem pi {ι : Type} [Fintype ι] {μ ν : ι → Law α} (h : ∀ i, Inside θ (μ i) (ν i)) (nonneg : 0 ≤ θ) :
    Inside (θ ^ Fintype.card ι) (Law.pi μ) (Law.pi ν) := fun x => by
  rw [Law.mass_pi, Law.mass_pi, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg nonneg (Law.mass_nonneg ..)) fun i _ => h i _

end Inside

/-- Two functions with values in `[0, 1]` that are close outside a bad event have close means. -/
theorem abs_ex_sub_le_ex_add_pr (μ : Law α) {φ ψ ε : α → ℝ} {bad : α → Prop} (hφ : ∀ a, φ a ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ a, ψ a ∈ Set.Icc (0 : ℝ) 1) (close : ∀ a, ¬ bad a → |φ a - ψ a| ≤ ε a) (nonneg : ∀ a, 0 ≤ ε a) :
    |μ.ex φ - μ.ex ψ| ≤ μ.ex ε + μ.pr bad := by
  rw [Law.pr, ← Law.ex_add]
  refine μ.abs_ex_sub_le fun a => ?_
  split_ifs with h
  · rw [abs_le]
    constructor <;> linarith [(hφ a).1, (hφ a).2, (hψ a).1, (hψ a).2, nonneg a]
  · simpa using close a h

theorem abs_ex_sub_le_add_pr (μ : Law α) {φ ψ : α → ℝ} (hφ : ∀ a, φ a ∈ Set.Icc (0 : ℝ) 1)
    (hψ : ∀ a, ψ a ∈ Set.Icc (0 : ℝ) 1) {good : α → Prop} {ε : ℝ} (nonneg : 0 ≤ ε)
    (close : ∀ a, good a → |φ a - ψ a| ≤ ε) : |μ.ex φ - μ.ex ψ| ≤ ε + μ.pr (¬ good ·) := by
  simpa only [Law.ex_const] using
    abs_ex_sub_le_ex_add_pr μ (bad := (¬ good ·)) hφ hψ (fun a h => close a (not_not.1 h)) fun _ => nonneg

theorem ex_mem_unit (μ : Law α) {φ : α → ℝ} (h : ∀ a, φ a ∈ Set.Icc (0 : ℝ) 1) : μ.ex φ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨μ.ex_nonneg _ fun a => (h a).1, μ.ex_le_const fun a => (h a).2⟩

theorem elim_mem_unit (o : Option α) {φ : α → ℝ} (h : ∀ a, φ a ∈ Set.Icc (0 : ℝ) 1) :
    o.elim 0 φ ∈ Set.Icc (0 : ℝ) 1 := by
  cases o
  exacts [⟨le_rfl, zero_le_one⟩, h _]

end EKEM
