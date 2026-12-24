import Shared.Complexity.WordRAM.Fast.Subroutine

/-! # Examples of the tactic `fast` -/

noncomputable section

namespace Complexity.WordRAM

/-- The product of two matrices in cubic time. The tactic leaves only inequalities between times. -/
example : Fast (fun a : Σ n, (Fin n → Fin n → ZMod 2) × (Fin n → Fin n → ZMod 2) => a.1 + a.1 * a.1 + a.1 * (a.1 * a.1))
    fun a i k => ∑ j, a.2.1 i j * a.2.2 j k := by fast

/-- Is there a triangle? -/
example : FastDec (fun a : Σ n, Matrix (Fin n) (Fin n) Bool => a.1 + a.1 * a.1 + a.1 * (a.1 * a.1))
    fun a => ∃ i j k, a.2 i j = true ∧ a.2 j k = true ∧ a.2 k i = true := by fast

/-- A value that is used inside a loop is computed first, by `Fast.bind`. -/
example : Fast (fun a : Σ n, Fin n → ℕ => a.1) fun a i => (∑ j, a.2 j) - a.2 i :=
  Fast.bind (f := fun a : Σ n, Fin n → ℕ => ∑ j, a.2 j) (by fast) (fun a total i => total - a.2 i) (by fast)

/-- A random linear combination. -/
example : Samples (fun a : Σ n, Fin n → ZMod 2 => a.1) fun a => (unif (Fin a.1 → ZMod 2)).map fun r => ∑ i, r i * a.2 i := by fast

/-- From `Fast` to a statement about a machine. -/
example : ∃ (M : Machine) (c : ℕ), ∀ x : List ℕ,
    M.Outputs x (x.map fun n => n * n) ((x.length + 1) * ((scale x + 2).log2 + 1) ^ c) :=
  have h : Fast (fun x : List ℕ => x.length) fun x => x.map fun n => n * n := by fast
  Fast.exists_machine (input := fun x => x) h (fun _ => le_rfl) (by simp) ⟨1, fun x => by have := length_le_scale x; simp; omega⟩

end Complexity.WordRAM
