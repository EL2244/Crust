import Shared.Probability.Basic

/-! # Comparing two laws outcome by outcome -/

namespace OneWayActions

variable {α β : Type}

/-- Two laws that are uniform on the same set are equal. -/
theorem law_eq_of_flat {μ ν : Law α} {c d : ℝ} (flatμ : ∀ a ∈ μ.support, μ.mass a = c)
    (flatν : ∀ a ∈ ν.support, ν.mass a = d) (same : μ.support = ν.support) : μ = ν := by
  have total := μ.sum_support_mass.trans ν.sum_support_mass.symm
  rw [Finset.sum_congr rfl flatμ, Finset.sum_congr rfl flatν, same, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at total
  obtain rfl : c = d := mul_left_cancel₀ (Nat.cast_ne_zero.2 ν.support_nonempty.card_pos.ne') total
  refine Law.ext_mass fun a => ?_
  by_cases mem : a ∈ μ.support
  · rw [flatμ a mem, flatν a (same ▸ mem)]
  · rw [Law.mass_eq_zero mem, Law.mass_eq_zero (same ▸ mem)]

/-- If, on a `good` event, no value of `f` is likelier than it is under `ν`, then the same is true of every event. -/
theorem pr_and_comp_le {μ : Law α} {ν : Law β} {good : α → Prop} {f : α → β}
    (each : ∀ a ∈ μ.support, good a → (μ.pr fun a' => good a' ∧ f a' = f a) ≤ ν.mass (f a)) (E : β → Prop) :
    (μ.pr fun a => good a ∧ E (f a)) ≤ ν.pr E := by
  classical
  let values := (μ.support.filter fun a => good a ∧ E (f a)).image f
  have mem_values {b : β} : b ∈ values ↔ ∃ a, (a ∈ μ.support ∧ good a ∧ E (f a)) ∧ f a = b := by simp [values]
  calc (μ.pr fun a => good a ∧ E (f a))
      ≤ μ.pr fun a => ∃ b ∈ values, good a ∧ f a = b :=
        μ.pr_mono_support fun a mem h => ⟨f a, mem_values.2 ⟨a, ⟨mem, h⟩, rfl⟩, h.1, rfl⟩
    _ ≤ ∑ b ∈ values, μ.pr fun a => good a ∧ f a = b := μ.pr_exists_mem_le _ _
    _ ≤ ∑ b ∈ values, ν.mass b := Finset.sum_le_sum fun b value => by
        obtain ⟨a, ⟨mem, isGood, -⟩, rfl⟩ := mem_values.1 value
        exact each a mem isGood
    _ = ν.pr (· ∈ values) := (ν.pr_mem _).symm
    _ ≤ ν.pr E := ν.pr_mono fun b mem => by
        obtain ⟨a, ⟨-, -, holds⟩, rfl⟩ := mem_values.1 mem
        exact holds

/-- The case of a map that keeps probabilities and is its own inverse, as far as the `good` outcomes are concerned. -/
theorem pr_and_comp_le_of_involutive {μ : Law α} {good : α → Prop} {f : α → α}
    (each : ∀ a ∈ μ.support, good a → f (f a) = a ∧ μ.mass (f a) = μ.mass a) (E : α → Prop) :
    (μ.pr fun a => good a ∧ E (f a)) ≤ μ.pr E := by
  refine pr_and_comp_le (fun a mem isGood => ?_) E
  rw [(each a mem isGood).2]
  refine μ.pr_mono_support fun a' mem' h => ?_
  rw [← (each a' mem' h.1).1, h.2, (each a mem isGood).1]

end OneWayActions
