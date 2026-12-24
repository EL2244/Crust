import CircuitMinimization.Identity.Differences

/-! # The empty layout

Every cell of the grid is joined to every cell by n₀ parallel arcs. An arc has two ends, and each end holds a bit of its own. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset

/-- An arc is given by the cell of its tail, the cell of its head, and a number. -/
abbrev Arc (Q J n₀ : ℕ) : Type := Cell Q J × Cell Q J × Fin n₀

/-- The ends that belong to one cell. An end is given by the other cell, the number of the arc, and whether it is the tail. -/
abbrev Port (Q J n₀ : ℕ) : Type := (Cell Q J × Fin n₀) × Bool

abbrev End (Q J n₀ : ℕ) : Type := Cell Q J × Port Q J n₀

variable {Q J n₀ : ℕ}

def tail (a : Arc Q J n₀) : End Q J n₀ := (a.1, a.2, true)

def head (a : Arc Q J n₀) : End Q J n₀ := (a.2.1, (a.1, a.2.2), false)

/-- On every arc, the bit that is received is the bit that was sent. -/
def Consistent (α : End Q J n₀ → F2) : Prop := ∀ a, α (head a) = α (tail a)

/-- The number of arcs. -/
def arcs (Q J n₀ : ℕ) : ℕ := 4 ^ (J * Q) * n₀

theorem card_cell_pairs : Fintype.card (Cell Q J × Cell Q J) = 4 ^ (J * Q) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, ← mul_pow]
  rfl

theorem card_arc : Fintype.card (Arc Q J n₀) = arcs Q J n₀ := by
  rw [arcs, ← card_cell_pairs, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-- A slice holds a fraction 2^-J of whatever every cell has. -/
theorem card_slice {X : Type} [Fintype X] (q : Fin Q) (g : V J) :
    Fintype.card {e : Cell Q J × X // e.1 q = g} * 2 ^ J ≤ Fintype.card (Cell Q J × X) := by
  have moved := Fintype.card_le_of_injective
    (fun p : {e : Cell Q J × X // e.1 q = g} × V J => (Function.update p.1.1.1 q p.2, p.1.1.2)) fun p p' same => by
      have cells := congrArg Prod.fst same
      refine Prod.ext (Subtype.ext (Prod.ext (funext fun q' => ?_) (Prod.mk.inj same).2)) (by simpa using congrFun cells q)
      by_cases here : q' = q
      · rw [here, p.1.2, p'.1.2]
      · simpa [here] using congrFun cells q'
  rwa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at moved

end CircuitMinimization.Identity
