import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# A recursion with polynomially many leaves takes polynomial time

The results of all calls on one level are kept in a table, indexed by the paths from the root. The argument of a call is
found by following its path.
-/

namespace AffineExtractors

open Complexity

/-- The argument of the call that `path` reaches after a given number of steps down from level `H`. -/
def descend {β : Type} {H K : ℕ} (child : Fin H → Fin K → β → β) (x : β) (path : Fin H → Fin K) : ℕ → β
  | 0 => x
  | i + 1 => if h : H - (i + 1) < H then child ⟨_, h⟩ (path ⟨_, h⟩) (descend child x path i) else x

theorem descend_update {β : Type} {H K i : ℕ} (child : Fin H → Fin K → β → β) (x : β) (path : Fin H → Fin K) {j : Fin H}
    (b : Fin K) (above : i + j < H) : descend child x (Function.update path j b) i = descend child x path i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : H - (i + 1) < H := by omega
    rw [descend, descend, dite_eq_left h, dite_eq_left h, ih (by omega),
      Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]

variable {α : Type*} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] {H K : α → ℕ}

theorem ptime_tree (f : ∀ a, ℕ → β a → γ a) (child : ∀ a, Fin (H a) → Fin (K a) → β a → β a)
    (join : ∀ a, Fin (H a) → (Fin (K a) → γ a) → β a → γ a) {x : ∀ a, β a}
    (step : ∀ a (j : Fin (H a)) y, f a (j + 1) y = join a j (fun b => f a j (child a j b y)) y)
    (pos : ∀ a, 0 < K a) (leaves : PBound e fun a => K a ^ H a) (hH : PTime e H) (hK : PTime e K)
    (hβ : Bounded e β) (hγ : Bounded e γ) (hx : PTime e x) (hleaf : PTime (ext e β) fun p => f p.1 0 p.2)
    (hchild : PTime (ext (ext e fun a => Fin (H a)) fun p => Fin (K p.1) × β p.1) fun p =>
      child p.1.1 p.1.2 p.2.1 p.2.2)
    (hjoin : PTime (ext (ext e fun a => Fin (H a)) fun p => (Fin (K p.1) → γ p.1) × β p.1) fun p =>
      join p.1.1 p.1.2 p.2.1 p.2.2) :
    PTime e fun a => f a (H a) (x a) := by
  have paths : Listed e fun a => Fin (H a) → Fin (K a) := .pi (.fin hH) (.fin hK.weaken) (leaves.of_le fun _ => by simp)
  have hdescend : PTime (ext e fun a => (Fin (H a) → Fin (K a)) × ℕ) fun p => descend (child p.1) (x p.1) p.2.1 p.2.2 :=
    PTime.recurrence (σ := fun p : Σ a, (Fin (H a) → Fin (K a)) × ℕ => descend (child p.1) (x p.1) p.2.1)
      (f := fun p i y => if h : H p.1 - (i + 1) < H p.1 then child p.1 ⟨_, h⟩ (p.2.1 ⟨_, h⟩) y else x p.1)
      (by polytime) (fun _ _ _ => rfl) (by polytime) hx.weaken (by polytime)
  have table : PTime e fun a path => f a (H a) (descend (child a) (x a) path (H a - H a)) := by
    refine PTime.recurrence (σ := fun a j path => f a j (descend (child a) (x a) path (H a - j)))
      (f := fun a j table path => if h : j < H a then
        join a ⟨j, h⟩ (fun b => table (Function.update path ⟨j, h⟩ b)) (descend (child a) (x a) path (H a - (j + 1)))
        else table path)
      (by polytime) (fun a j hj => funext fun path => ?_) hH (by polytime) (by polytime)
    rw [dite_eq_left hj, step a ⟨j, hj⟩]
    refine congrArg (join a _ · _) (funext fun b => ?_)
    have back : H a - (H a - (j + 1) + 1) = j := by omega
    beta_reduce
    rw [show H a - j = H a - (j + 1) + 1 by omega, descend, descend_update _ _ _ _ (by simp; omega)]
    simp only [back, dite_eq_left hj, Function.update_self]
  have first : PTime e fun a (_ : Fin (H a)) => (⟨0, pos a⟩ : Fin (K a)) := by polytime
  exact PTime.congr (PTime.app (fun a (path : Fin (H a) → Fin (K a)) => _) _ table first) fun a => by
    rw [Nat.sub_self, descend]

end AffineExtractors
