import TwoSource.FoldedCodes.Symbols
import TwoSource.FoldedCodes.Field
import Shared.Complexity.PolyTime.Calculus.Algebra
import Shared.Complexity.PolyTime.Calculus.Finset

/-!
# The field is found, and the symbols are computed, in polynomial time

The field has polynomial size, so its elements are written in unary and can be searched through.
-/

noncomputable section

namespace TwoSource

open Complexity

variable {α : Type*} {e : α → Tree} {n q ℓ b : α → ℕ}

@[ptime] theorem ptime_fieldSize (hn : PTime e n) : PTime e fun a => fieldSize (n a) := by
  have bound : PTime e fun a => 2 * n a + 2 := by ptime
  replace bound := bound.pbound.of_le fun a => fieldSize_le (n a)
  unfold fieldSize at bound ⊢
  exact PTime.find (fun a => exists_prime_above (n a)) (by ptime) bound

@[ptime] theorem ptime_generator (hn : PTime e n) : PTime e fun a => generator (n a) := by
  classical
  have order : PDec (ext e fun _ => ℕ) fun x => (x.2 : ZMod (fieldSize (n x.1))) ^ (fieldSize (n x.1) - 1) = 1 ∧
      ∀ l < fieldSize (n x.1) - 1, l = 0 ∨ (x.2 : ZMod (fieldSize (n x.1))) ^ l ≠ 1 := by ptime
  have least : PTime e fun a => Nat.find (exists_primitiveRoot (n a)) := by
    refine PTime.find (fun a => exists_primitiveRoot (n a)) (order.congr fun x => ?_)
      ((ptime_fieldSize hn).pbound.of_le fun a => ?_)
    · rw [IsPrimitiveRoot.iff (Nat.sub_pos_of_lt (fieldSize_spec _).1.one_lt)]
      exact and_congr_right' (forall_congr' fun l => by rw [Nat.pos_iff_ne_zero]; tauto)
    · obtain ⟨γ, primitive⟩ := exists_primitiveRoot (n a)
      exact (Nat.find_min' _ (by rwa [ZMod.natCast_zmod_val])).trans (γ : ZMod (fieldSize (n a))).val_lt.le
  unfold generator
  exact PTime.natCast (by ptime) (by ptime) least

variable [∀ a, NeZero (q a)] {f : ∀ a, List (ZMod (q a))} {x : ∀ a, ZMod (q a)}

@[ptime] theorem ptime_foldedSymbol (hq : PTime e q) (hx : PTime e x) (hℓ : PTime e ℓ) (hf : PTime e f)
    (hb : PTime e b) : PTime e fun a => foldedSymbol (x a) (ℓ a) (f a) (b a) := by
  simp only [foldedSymbol, eval_toPoly]
  ptime

end TwoSource
