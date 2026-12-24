import KRW.Steps
import KRW.Formulas.Functions

/-! # The measure and the length of a tower -/

noncomputable section

namespace KRW

variable {k h m n : ℕ} {M : Measure}

@[simp] theorem of_stack (f : BoolFn (Fin m)) (g : BoolFn (Fin n)) : M.of (stack f g) = M.of (f ⋄ g) :=
  M.of_rename _ finProdFinEquiv.injective

theorem IsTower.arity {f : BoolFn (Fin n)} (tower : IsTower k h f) : n = k ^ h := by
  induction tower with
  | id => rfl
  | layer => simp
  | stack _ _ hf hg => rw [pow_add, ← hf, ← hg]

end KRW
