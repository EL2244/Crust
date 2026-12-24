import KRW.Definitions
import Shared.Complexity.Definitions.BranchingProgram

/-! # Putting oblivious branching programs together -/

namespace KRW

open Complexity Finset

variable {ι S : Type} {n n' : ℕ} {φ ψ : (ι → Bool) → S → S}

/-- An oblivious branching program with at most `n` layers changes its state from `s` to `φ x s` on the input `x`. -/
def Runs (n : ℕ) (φ : (ι → Bool) → S → S) : Prop := ∃ B : ObliviousProgram ι S, B.length ≤ n ∧ ∀ x s, B.run x s = φ x s

namespace Runs

theorem mono (h : Runs n φ) (le : n ≤ n') : Runs n' φ := Exists.imp (fun _ h => ⟨h.1.trans le, h.2⟩) h

theorem congr (h : Runs n φ) (e : ∀ x s, φ x s = ψ x s) : Runs n ψ :=
  Exists.imp (fun _ h => ⟨h.1, fun x s => (h.2 x s).trans (e x s)⟩) h

theorem read (i : ι) (step : Bool → S → S) : Runs 1 fun x => step (x i) := ⟨[(i, step)], le_rfl, fun _ _ => rfl⟩

theorem fixed [Nonempty ι] (step : S → S) : Runs 1 fun _ : ι → Bool => step := read (Classical.arbitrary ι) fun _ => step

theorem andThen (hφ : Runs n φ) (hψ : Runs n' ψ) : Runs (n + n') fun x s => ψ x (φ x s) := by
  obtain ⟨B, short, hB⟩ := hφ
  obtain ⟨C, short', hC⟩ := hψ
  exact ⟨B ++ C, by rw [List.length_append]; omega, fun x s => by simp only [← hB, ← hC, ObliviousProgram.run, List.foldl_append]⟩

/-- Renaming the states is free. -/
theorem conj (h : Runs n φ) {σ : S → S} (hσ : σ.Involutive) : Runs n fun x s => σ (φ x (σ s)) := by
  obtain ⟨B, short, hB⟩ := h
  refine ⟨B.map fun layer => (layer.1, fun b s => σ (layer.2 b (σ s))), by simpa, fun x s => ?_⟩
  simp only [← hB, ObliviousProgram.run]
  clear short hB
  induction B generalizing s with
  | nil => exact (hσ s).symm
  | cons layer B ih => simp only [List.map_cons, List.foldl_cons, ih, hσ _]

/-- Programs that each add something to the state add the sum, when they are run one after another. -/
theorem sum {κ G : Type} [AddCommMonoid G] (add : G → S → S) (zero : ∀ s, add 0 s = s)
    (assoc : ∀ a b s, add b (add a s) = add (a + b) s) {t : Finset κ} {δ : κ → (ι → Bool) → G}
    (h : ∀ j ∈ t, Runs n fun x => add (δ j x)) : Runs (#t * n) fun x => add (∑ j ∈ t, δ j x) := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨[], Nat.zero_le _, fun _ s => (zero s).symm⟩
  | cons j t hj ih =>
    exact (((h j (by simp)).andThen (ih fun i hi => h i (by simp [hi]))).mono (by rw [card_cons, add_mul]; omega)).congr
      fun x s => by rw [assoc, sum_cons]

end Runs

end KRW
