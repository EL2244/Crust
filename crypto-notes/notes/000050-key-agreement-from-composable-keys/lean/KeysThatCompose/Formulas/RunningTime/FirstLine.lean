import KeysThatCompose.Derivations.Sampling
import KeysThatCompose.Formulas.FirstLine
import KeysThatCompose.Formulas.RunningTime.Rounds

/-! # A challenge is planted in Alice's opening in polynomial time -/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Cryptography Derivations

-- Points are deeply nested tables, so the terms for their codes are long.
set_option synthInstance.maxSize 1024

variable {α : Type} {e : α → Tree} {G X : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Group (G a)]
  [∀ a, Finite (G a)] [∀ a, MulAction (G a) (X a)] {H : ∀ a, ℕ → Subgroup (G a)} {places : α → Finset Position}
  {known : ∀ a, Finset (Literal (G a))} {A : ∀ a, Formula (G a)} {U : ∀ a, Finset (Share (places a))}
  {v : ∀ a, Share (places a)} {s : α → F2} {y : ∀ a, X a × X a}

@[ptime] theorem papprox_plant (hG : PGroup e G) (draw : PApprox (ext e fun _ => ℕ) fun p => uniformIn (H p.1 p.2))
    (hX : PAction e G X) (hplaces : PTime e places) (hknown : PTime e known) (hA : PTime e A) (hU : PTime e U)
    (hv : PTime e v) (hs : PTime e s) (hy : PTime e y) :
    PApprox e fun a => plant (known a) (H a) (A a) (U a) (v a) (s a) (y a) := by
  have := Listed.coeFinset hplaces
  have := Listed.coeFinset hknown
  have := Wreath.paction (S := fun a => Option (known a)) (by ptime) (PAction.pi (.const (Fin 3)) hX)
  have := (pline_line hG draw hplaces hknown hA).papprox_shuffles (by ptime) hs
  refine (this.map ?_).map (by ptime)
  unfold sidesWithout
  ptime

end KeysThatCompose.Logic
