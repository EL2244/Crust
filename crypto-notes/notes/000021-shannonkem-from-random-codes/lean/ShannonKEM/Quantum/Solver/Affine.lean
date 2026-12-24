import ShannonKEM.Quantum.Solver.Columns
/-!
# Vectors that are affine in the columns of a matrix

In every hybrid, each vector that the test reads is a constant plus a fixed sum of the solver's columns.
Forming such sums commutes with recombining the rows.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Sum Function
variable {J ρ : Type} [Fintype J]

/-- The vector is a constant plus a fixed sum of columns. -/
def Affine (V : (J → Bits ρ) → Bits ρ) : Prop := ∃ c z, ∀ M, V M = c + combine z M

theorem Affine.const (c : Bits ρ) : Affine fun _ : J → Bits ρ => c :=
  ⟨c, 0, fun M => by rw [combine_zero, add_zero]⟩

theorem Affine.column (j : J) : Affine fun M : J → Bits ρ => M j := by
  classical exact ⟨0, Pi.single j 1, fun M => by rw [combine_single, zero_add]⟩

theorem Affine.add {V V' : (J → Bits ρ) → Bits ρ} (h : Affine V) (h' : Affine V') :
    Affine fun M => V M + V' M := by
  obtain ⟨c, z, h⟩ := h
  obtain ⟨c', z', h'⟩ := h'
  exact ⟨c + c', z + z', fun M => by rw [combine_add, add_add_add_comm, ← h, ← h']⟩

theorem Affine.ite (p : Prop) [Decidable p] {V V' : (J → Bits ρ) → Bits ρ} (h : Affine V)
    (h' : Affine V') : Affine fun M => if p then V M else V' M := by
  split_ifs <;> assumption

theorem Affine.syn {α β : Type} [Fintype α] (column : α → J) (e : Bits (α ⊕ α)) :
    Affine fun M : J → Bits (α ⊕ β) => syn (fun a => M (column a)) e := by
  classical
  refine (Affine.const _).add ?_
  unfold combine
  induction (univ : Finset α) using Finset.induction_on with
  | empty => exact .const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (Affine.ite _ (.column _) (.const 0)).add ih

end ShannonKEM.KEM.Solver
