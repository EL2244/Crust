import ApproximateObfuscation.Background.Attackers

/-! # Cutting, padding and joining strings -/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- The first `j` bits of a string that is extended by zeros. -/
def beginning (j : ℕ) {n : ℕ} (w : Str n) : Str j := fun i => orZero w i

theorem law_beginning {j n : ℕ} (long : j ≤ n) : law (beginning j (n := n)) = unif (Str j) :=
  (law_congr fun _ => funext fun i => dite_eq_left (i.2.trans_le long)).trans (law_coordinates (Fin.castLE_injective long))

theorem beginning_injective {j n : ℕ} (short : n ≤ j) : Function.Injective (beginning j (n := n)) :=
  fun w w' eq => funext fun i => by simpa [beginning, orZero] using congrFun eq (i.castLE short)

/-- A string, read as `T` blocks of length `N`. -/
def toBlocks {T N : ℕ} : Str (T * N) ≃ (Fin T → Str N) := (finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry _ _ _)

variable {α : Type} {e : α → Tree} {T N : α → ℕ}

@[ptime] theorem ptime_beginning {w : ∀ a, Str (N a)} (hT : PTime e T) (hw : PTime e w) :
    PTime e fun a => beginning (T a) (w a) := by
  unfold beginning
  ptime

@[ptime] theorem ptime_toBlocks {x : ∀ a, Str (T a * N a)} (hT : PTime e T) (hN : PTime e N) (hx : PTime e x) :
    PTime e fun a => toBlocks (x a) :=
  .congr (f := fun a i j => x a (finProdFinEquiv (i, j))) (by ptime) fun _ => rfl

@[ptime] theorem ptime_toBlocks_symm {xs : ∀ a, Fin (T a) → Str (N a)} (hT : PTime e T) (hN : PTime e N) (hxs : PTime e xs) :
    PTime e fun a => toBlocks.symm (xs a) :=
  .congr (f := fun a k => xs a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (by ptime) fun _ => rfl

end ApproximateObfuscation
