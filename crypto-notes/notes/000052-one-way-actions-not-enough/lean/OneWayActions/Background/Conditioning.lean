import Shared.Probability.Basic

/-! # Exceptional events and conditional expectation -/

namespace OneWayActions

variable {α : Type}

/-- A comparison of bounded functions may fail on an unlikely event. -/
theorem ex_le_ex_add_pr (μ : Law α) {φ ψ : α → ℝ} {bad : α → Prop} (bounded : ∀ a, φ a ≤ 1) (nonneg : ∀ a, 0 ≤ ψ a)
    (le : ∀ a ∈ μ.support, ¬bad a → φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ + μ.pr bad := by
  classical
  rw [μ.pr_eq, ← Law.ex_add]
  refine μ.ex_mono_support fun a mem => ?_
  split_ifs with h
  · linarith [bounded a, nonneg a]
  · simpa using le a mem h

/-- The same for a comparison with a constant. -/
theorem ex_le_add_pr_of_support (μ : Law α) {φ : α → ℝ} {c : ℝ} {bad : α → Prop} (nonneg : 0 ≤ c) (bounded : ∀ a, φ a ≤ 1)
    (le : ∀ a ∈ μ.support, ¬bad a → φ a ≤ c) : μ.ex φ ≤ c + μ.pr bad := by
  simpa using ex_le_ex_add_pr μ bounded (fun _ => nonneg) le

/-- Conditioning on a likely event raises the mean of a bounded function only a little. -/
theorem ex_cond_le (μ : Law α) (E : α → Prop) {φ ψ : α → ℝ} (bounded : ∀ a, φ a ≤ 1) (nonneg : ∀ a, 0 ≤ ψ a)
    (le : ∀ a, E a → φ a ≤ ψ a) : (μ.cond E).ex φ ≤ μ.ex ψ + μ.pr fun a => ¬E a := by
  classical
  have inside : μ.pr E * (μ.cond E).ex φ ≤ μ.ex ψ :=
    (μ.pr_mul_ex_cond E φ).trans_le (μ.ex_mono fun a => by split_ifs with h; exacts [le a h, nonneg a])
  have outside := mul_le_of_le_one_right (sub_nonneg.2 (μ.pr_le_one E)) ((μ.cond E).ex_le_const bounded)
  rw [Law.pr_not]
  linarith

/-- The law of total expectation, for the classes of an equivalence relation. -/
theorem ex_ex_cond_class (μ : Law α) {R : α → α → Prop} (equivalence : Equivalence R) (φ : α → ℝ) :
    (μ.ex fun a => (μ.cond (R a)).ex φ) = μ.ex φ := by
  refine Eq.trans (μ.ex_congr fun a => ?_) (μ.ex_ex_cond R fun _ => φ)
  refine congrArg (fun E => (μ.cond E).ex φ) (funext fun b => propext ⟨fun h => ?_, fun h => h ▸ equivalence.refl b⟩)
  exact funext fun c => propext ⟨equivalence.trans h, equivalence.trans (equivalence.symm h)⟩

end OneWayActions
