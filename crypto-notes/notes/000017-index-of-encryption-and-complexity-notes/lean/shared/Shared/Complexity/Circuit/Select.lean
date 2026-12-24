import Shared.Complexity.Circuit.Boolean

/-! Selecting the least index at which a test succeeds. -/

noncomputable section

namespace Complexity

/-- A circuit that outputs the value at the least index at which a test succeeds. -/
theorem exists_hasCirc_first {α β : Type} [Bits α] [Bits β] [Zero β] {n s t : ℕ} {p : Fin n → α → F2}
    {φ : Fin n → α → β} (hp : ∀ j, HasCirc (p j) s) (hφ : ∀ j, HasCirc (φ j) t) :
    ∃ ψ, HasCirc ψ (n * (s + t + 3 * len β)) ∧ ∀ x j, p j x = 1 → (∀ l < j, p l x ≠ 1) → ψ x = φ j x := by
  induction n with
  | zero => exact ⟨fun _ => 0, (IsProj.const 0).hasCirc, fun _ j => j.elim0⟩
  | succ n ih =>
    obtain ⟨ψ, hψ, e⟩ := ih (fun j => hp j.succ) fun j => hφ j.succ
    refine ⟨_, ((hp 0).ite (hφ 0) hψ).mono (by rw [Nat.succ_mul n]; omega), fun x j h1 h2 => ?_⟩
    induction j using Fin.cases with
    | zero => exact ite_eq_left h1
    | succ j => exact (ite_eq_right (h2 0 j.succ_pos)).trans (e x j h1 fun l hl => h2 _ (Fin.succ_lt_succ_iff.2 hl))

end Complexity
