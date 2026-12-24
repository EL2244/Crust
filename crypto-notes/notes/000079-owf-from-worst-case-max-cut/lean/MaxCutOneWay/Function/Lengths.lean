import MaxCutOneWay.Background.Bits
import MaxCutOneWay.Function.Parameters

/-! # The lengths of the input and the output -/

noncomputable section
namespace MaxCutOneWay.Parameters
open MerklePuzzles

set_option synthInstance.maxSize 2048

section
variable (P : Parameters)

/-- The number of bits of an output. -/
def outputLength : ℕ := Written.length (Fin P.copies → P.Puzzle)

instance : AllBits P.Seed := inferInstance

/-- As in the paper, the input has `λ m ℓ` bits. -/
theorem inputLength_eq : P.inputLength = P.copies * (P.m * P.ℓ) := by
  let number := P.ℓ * Written.length (ZMod 2)
  let table := P.k.choose 2 * (P.b * (P.b * ((P.D - 1 + (P.κ + 1)) * number)))
  show P.copies * (table + (P.D - 1) * table + P.k * number) = _
  simp only [table, number, length_bit, P.vector_length, m]
  obtain ⟨masks, eq⟩ := Nat.exists_eq_add_of_le' P.one_le_D
  rw [eq, Nat.add_sub_cancel]
  ring

end

variable [Scale] [Model] (P : ℕ → Parameters) [Tame P] {δ e : ℝ} (vertices : Grows (fun N => (P N).b) δ)
  (tables : 2 * δ ≤ e)
include vertices tables

theorem passable_tables {X : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] (h : Passable X 0) :
    Passable (fun N => (P N).Tables (X N)) e :=
  have ⟨_, _⟩ := h
  have := vertices.nonneg
  ⟨.infer, .infer⟩

theorem passable_input : Passable (fun N => Fin (P N).copies → (P N).Seed) e :=
  have ⟨sized, _⟩ := passable_tables P vertices tables (X := fun N => Cryptography.Str (P N).ℓ) ⟨.infer, .infer⟩
  have := sized.nonneg
  ⟨.infer, .infer⟩

theorem passable_output : Passable (fun N => Fin (P N).copies → (P N).Puzzle) e :=
  have ⟨sized, _⟩ := passable_tables P vertices tables (X := fun N => ZMod (P N).q) ⟨.infer, .infer⟩
  have := sized.nonneg
  ⟨.infer, .infer⟩

end MaxCutOneWay.Parameters
