import Bisection.Certificate.Kernel

/-! # What the loops of the kernel compute -/

namespace Bisection.Certificate

variable {α β : Type}

@[simp] theorem fold_eq (f : α → β → β) (b : β) (l : List α) : fold f b l = l.foldr f b := by
  rw [fold_eq_foldCompiled, foldCompiled]

@[simp] theorem sumOver_eq (l : List α) (f : α → Nat) : sumOver l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a + ·) ih

@[simp] theorem nth_eq (l : List α) (n : Nat) (default : α) : nth l n default = l[n]?.getD default := by
  rw [nth_eq_nthCompiled, nthCompiled, List.getD_eq_getElem?_getD]

@[simp] theorem force_eq (n : Nat) (f : Nat → α) : force n f = f n := rfl

@[simp] theorem Rows.row_of (f : Nat → Nat) (i : Nat) : (Rows.of f).row i = f i := rfl

end Bisection.Certificate
