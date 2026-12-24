import Mathlib

/-! An induction principle for left folds. -/

noncomputable section

namespace Pke

/-- Induction for a left fold over all positions, using a position-dependent invariant. -/
theorem finRange_foldl_induction {α : Type} {m : ℕ} {f : α → Fin m → α} {a : α} (P : Fin (m + 1) → α → Prop)
    (zero : P 0 a) (step : ∀ i b, P i.castSucc b → P i.succ (f b i)) :
    P (Fin.last m) ((List.finRange m).foldl f a) := by
  induction m generalizing a with
  | zero => exact zero
  | succ m ih =>
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    exact ih (fun i => P i.succ) (step 0 a zero) fun i => step i.succ

end Pke
