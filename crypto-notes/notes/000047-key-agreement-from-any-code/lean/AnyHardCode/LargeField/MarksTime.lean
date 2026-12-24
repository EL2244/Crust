import AnyHardCode.Basic.Groups
import AnyHardCode.Codes.Time
import AnyHardCode.LargeField.Marks

/-! # Marked codes in polynomial time -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Marked

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Finite (F a)] [∀ a, Coded (F a)] {n : α → ℕ}

@[ptime] theorem Marked.bounded (hF : PRing e F) (hn : PTime e n) : Bounded e fun a => Marked (F a) (n a) :=
  have := hF.listed
  Bounded.of_codes (β := fun a => Code (F a) (n a) × (Fin (n a) → Option (Fin (n a))) × (Fin (n a) → F a)) (by ptime)
    (fun _ y => (y.code, y.number, y.point)) fun _ _ => rfl

@[ptime] theorem Marked.paction (hF : PRing e F) (hn : PTime e n) :
    PAction e (fun a => Mask (F a) (n a)) fun a => Marked (F a) (n a) :=
  ⟨show PTime _ fun p : Σ a, Mask (F a) (n a) × Marked (F a) (n a) =>
    (p.2.1 • p.2.2.code, fun j => p.2.2.number (p.2.1.perm.symm j), p.2.1.onWords p.2.2.point) by polytime⟩

@[ptime] theorem Marked.ptime_stage {x : ∀ a, Code (F a) (n a)} {j k : α → ℕ} (hF : PRing e F) (hn : PTime e n)
    (hx : PTime e x) (hj : PTime e j) (hk : PTime e k) : PTime e fun a => stage (x a) (j a) (k a) := by
  obtain ⟨_, _, _⟩ := hF
  unfold stage
  polytime

end AnyHardCode.LargeField
