import KRW.Definitions
import Shared.ProofSystems.Communication.KarchmerWigderson
import Shared.ProofSystems.Communication.Rectangles

/-! # A monotone formula solves the strong composition (Remark B.7) -/

namespace KRW.Elementary

open Complexity Communication

/-- Alice replaces by zeros her rows on which `g` is `0`, and Bob replaces by ones his rows on which `g` is `1`. The formula then
finds an entry where Alice has `1` and Bob has `0`, which lies in a row that neither has replaced. -/
theorem exists_strong_protocol {ι κ : Type} [Nonempty ι] [Nonempty κ] {f : BoolFn ι} {g : BoolFn κ} (hg : Monotone g)
    {F : DeMorganFormula (ι × κ)} (monotone : F.IsMonotone) (hF : F.eval = f ⋄ g) :
    ∃ π : Protocol _ _ _, π.Solves (StrongComposition f g) ∧ π.cost ≤ F.depth := by
  by_cases both : (∃ x, (f ⋄ g) x = true) ∧ ∃ y, (f ⋄ g) y = false
  case neg => exact ⟨.output (Classical.arbitrary _), fun x y hx hy => (both ⟨⟨x, hx⟩, y, hy⟩).elim, Nat.zero_le _⟩
  obtain ⟨π, solves, cost, -⟩ := (karchmer_wigderson_monotone both.1 both.2 _ _).1 ⟨F, monotone, hF, le_rfl, le_rfl⟩
  let replace (b : Bool) (x : ι × κ → Bool) (v : ι × κ) : Bool := if g (fun j => x (v.1, j)) = b then b else x v
  have same (b : Bool) (x : ι × κ → Bool) : (f ⋄ g) (replace b x) = (f ⋄ g) x := congrArg f <| funext fun i => by
    by_cases h : g (fun j => x (i, j)) = b <;> simp only [replace, h, ite_true, ite_false]
    cases b
    · exact le_antisymm ((hg fun _ => Bool.false_le _).trans h.le) (Bool.false_le _)
    · exact le_antisymm (Bool.le_true _) (h.ge.trans (hg fun _ => Bool.le_true _))
  refine ⟨π.comap (replace false) (replace true), fun x y hx hy => ?_, by simpa using cost⟩
  have found := solves _ _ ((same false x).trans hx) ((same true y).trans hy)
  rw [Protocol.run_comap]
  generalize π.run _ _ = v at found
  grind

end KRW.Elementary
