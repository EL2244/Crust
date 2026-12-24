import Superlinear.Routing.Tools

/-! # Cells (Section 18.2)

One layer of a butterfly divides the positions into cells and permutes each cell. The label of an item is its
destination within its cell. Every layer divides the same positions in a different way, so the division is a parameter
of the lemmas that follow. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι A A' B : Type}

/-- A division of the positions `ι` into cells, each of them a copy of `A`. The cells have no names. The cell of `i`
consists of the positions `move i a`. -/
structure Cells (ι A : Type) where
  /-- The index of a position within its cell. -/
  index : ι → A
  /-- The position with a given index in the same cell. -/
  move : ι → A → ι
  index_move : ∀ i a, index (move i a) = a
  move_index : ∀ i, move i (index i) = i
  move_move : ∀ i a a', move (move i a) a' = move i a'

namespace Cells
attribute [simp] index_move move_index move_move

/-- The paper's map π_α: the position to which the labels `α` send `i`. We call the labels valid if it is a
bijection. -/
def goal (C : Cells ι A) (α : ι → A) (i : ι) : ι := C.move i (α i)

/-- A batch `U` of arrays with addresses `A`, where each whole array is one cell. -/
def arrays (U A : Type) : Cells (U × A) A where
  index := Prod.snd
  move i a := (i.1, a)
  index_move _ _ := rfl
  move_index _ := rfl
  move_move _ _ _ := rfl

/-- If an index splits into two parts, these are the smaller cells in which only the first part varies. -/
def part (C : Cells ι A) (split : A ≃ A' × B) : Cells ι A' where
  index i := (split (C.index i)).1
  move i a := C.move i (split.symm (a, (split (C.index i)).2))
  index_move := by simp
  move_index := by simp
  move_move := by simp

/-- The cells can be named by any type `U` of the right size. A position is then a pair of a cell and an index. -/
theorem exists_names [Fintype ι] [Fintype A] [Nonempty A] (C : Cells ι A) (U : Type) [Fintype U]
    (size : Fintype.card ι = Fintype.card U * Fintype.card A) :
    ∃ name : U × A ≃ ι, ∀ p a, C.move (name p) a = name (p.1, a) := by
  classical
  -- Each cell is represented by its position with the index `a₀`.
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let pairs : {i // C.index i = a₀} × A ≃ ι :=
    { toFun p := C.move p.1 p.2
      invFun i := (⟨C.move i a₀, by simp⟩, C.index i)
      left_inv := fun ⟨⟨i, first⟩, a⟩ => by subst first; simp
      right_inv i := by simp }
  have count : Fintype.card U = Fintype.card {i // C.index i = a₀} := by
    refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A)) ?_
    rw [← size, ← Fintype.card_prod, Fintype.card_congr pairs]
  exact ⟨((Fintype.equivOfCardEq count).prodCongr (Equiv.refl A)).trans pairs, fun p a => C.move_move _ _ _⟩

end Cells

/-- If arrays with `b` address bits can be permuted at the cost `κ` for each bit, then so can all cells of that size.
Here `U` counts the cells, and the words `ω` are charged as words of `v` bits. -/
theorem Permutes.within [Fintype ι] [Strings A] [Fintype A] {O : Oracle} {N N' b κ w v : ℕ} (P : Permutes O N b κ w)
    (C : Cells ι A) (ω U : Type) [Strings ω] [Fintype U] [Nonempty U] (length : len A = b)
    (size : Fintype.card ι = Fintype.card U * 2 ^ b) (batch : N ∣ N' * Fintype.card U) (wide : w ≤ v)
    (fits : len ω ≤ v) :
    Runs O N' (fun (x : (ι → A) × (ι → ω)) Y => moves (C.goal x.1) x.2 Y) (κ * Fintype.card ι * v) := by
  obtain ⟨name, named⟩ := C.exists_names U (by rw [size, card_strings A, length])
  have eachCell := (P A ω v length wide fits).each U batch
  have input :
    HasCirc (fun (x : (ι → A) × (ι → ω)) u => (fun a => x.1 (name (u, a)), fun a => x.2 (name (u, a)))) 0 := by gates
  have output : HasCirc (fun (Y : ι → ω) u a => Y (name (u, a))) 0 := by gates
  have injective : Function.Injective fun (Y : ι → ω) u a => Y (name (u, a)) :=
    (Equiv.curry U A ω).injective.comp name.surjective.injective_comp_right
  refine (eachCell.substitute input output injective).finish (fun x Y => ?_) (by rw [size]; linarith)
  rw [tensor, tensor_moves]
  exact moves_conj name (fun p => named p _) _ _

end Superlinear.Recursion
