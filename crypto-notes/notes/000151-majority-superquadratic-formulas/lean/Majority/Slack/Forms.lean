import Majority.Slack.Blocks

/-!
# The eight forms

The formulas of Definition 10.7, and the facts that can be read off from them. Each fact is a finite check, which the
kernel carries out.
-/

namespace Majority.Slack
open Complexity

section
local infixr:70 " ⋀ " => DeMorganFormula.and
local infixr:65 " ⋁ " => DeMorganFormula.or
local notation "𝐚" => DeMorganFormula.lit 0 true
local notation "𝐛" => DeMorganFormula.lit 1 true
local notation "𝐜" => DeMorganFormula.lit 2 true
local notation "𝐝" => DeMorganFormula.lit 3 true

/-- The forms with k variables. The last one with three is their majority. -/
def forms : (k : ℕ) → List (DeMorganFormula (Fin k))
  | 1 => [𝐚]
  | 2 => [𝐚 ⋁ 𝐛, 𝐚 ⋀ 𝐛]
  | 3 => [𝐚 ⋀ (𝐛 ⋁ 𝐜), 𝐚 ⋁ (𝐛 ⋀ 𝐜), (𝐚 ⋁ (𝐛 ⋀ 𝐜)) ⋀ (𝐛 ⋁ 𝐜)]
  | 4 => [(𝐚 ⋁ 𝐛) ⋀ (𝐜 ⋁ 𝐝), (𝐚 ⋀ 𝐛) ⋁ (𝐜 ⋀ 𝐝)]
  | _ => []
end

/-! ## Finite checks -/

variable {k m : ℕ} {φ : DeMorganFormula (Fin k)}

scoped instance (π : (Fin k → Bool) → Fin m → Bool) : Decidable (IsBlockMap π) := by unfold IsBlockMap; infer_instance

theorem arity_lt (h : φ ∈ forms k) : k < 5 := by
  by_contra big
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 big)
  exact List.not_mem_nil h

/-- The values of two variables at `v` ensure `P`. -/
def TwoEnsure (P : (Fin k → Bool) → Prop) (v : Fin k → Bool) : Prop := ∃ j l, ∀ w, w j = v j → w l = v l → P w

scoped instance (P : (Fin k → Bool) → Prop) [DecidablePred P] (v) : Decidable (TwoEnsure P v) := by
  unfold TwoEnsure; infer_instance

/-! ## What can be read off -/

theorem form_size (h : φ ∈ forms k) : φ.size ≤ 5 :=
  (by decide +kernel : ∀ k < 5, ∀ φ ∈ forms k, φ.size ≤ 5) k (arity_lt h) φ h

theorem form_dual (h : φ ∈ forms k) : ∃ ψ ∈ forms k, ∀ v, (!φ.eval v) = ψ.eval fun j => !v j := by
  have hk := arity_lt h
  revert φ; revert k; decide +kernel

theorem form_sensitivity (h : φ ∈ forms k) : ∀ v, sensitivity φ.eval v ≤ 2 := by
  have hk := arity_lt h
  revert φ; revert k; decide +kernel

theorem form_zero (h : φ ∈ forms k) : ∀ v, φ.eval v = false → TwoEnsure (φ.eval · = false) v := by
  have hk := arity_lt h
  revert φ; revert k; decide +kernel

theorem form_pivotal (h : φ ∈ forms k) :
    ∀ j v, φ.eval (flipAt j v) ≠ φ.eval v → TwoEnsure (fun w => φ.eval (flipAt j w) ≠ φ.eval w) v := by
  have hk := arity_lt h
  revert φ; revert k; decide +kernel

/-- On the set `P`, the function `f` is a form in some `m` of its variables. -/
def AgreesWithForm (f : BoolFn (Fin k)) (P : (Fin k → Bool) → Prop) (m : ℕ) : Prop :=
  ∃ ψ ∈ forms m, ∃ e : Fin m → Fin k, (∀ v, P v → f v = ψ.eval (v ∘ e)) ∧ IsBlockMap fun v : Fin k → Bool => v ∘ e

scoped instance (f : BoolFn (Fin k)) (P : (Fin k → Bool) → Prop) [DecidablePred P] : Decidable (AgreesWithForm f P m) := by
  unfold AgreesWithForm; infer_instance

/-- Fixing a variable turns a form into a smaller one. If it becomes constant, then it equals the fixed variable. -/
theorem form_fix (h : φ ∈ forms k) : ∀ j b, k = 1 ∨ ∃ m < k, AgreesWithForm φ.eval (· j = b) m := by
  have hk := arity_lt h
  revert φ; revert k; decide +kernel

end Majority.Slack
