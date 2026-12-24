import Mod2Mod3.Cubes.Arithmetic
import Mod2Mod3.Labels.Sample
import Shared.Complexity.Math.Sizes

/-! # The cost of one entry of a pattern -/

namespace Mod2Mod3
open Complexity Cryptography Finset

variable {α : Type} [Bits α] {a R s B : ℕ}

/-- If the values y have circuits of size s, then an entry of the pattern costs polynomially more. -/
theorem hasCirc_pattern {μ : α → Mask R a} {y : α → Fin R → F3} (hμ : IsProj μ) (hy : ∀ i, HasCirc (fun w => y w i) s)
    (two : 2 ≤ B) (cubes : R ≤ B) (corners : Fintype.card (Str a) ≤ B) (b : F2) (u : Str a) :
    HasCirc (fun w => pattern b (masked (μ w) (y w)) u) (B ^ 11 * (s + 1)) := by
  have coefficient (i) : HasCirc (fun w => (μ w).1 i) 0 := ((IsProj.apply i).comp hμ.fst).hasCirc
  have entry (u) : HasCirc (fun w => (μ w).2 u) 0 := ((IsProj.apply u).comp hμ.snd).hasCirc
  have combination := ringCirc_F3.sum univ fun i => hasCirc_op₃ (· * ·) (coefficient i) (hy i)
  have total := ringCirc_F3.sum univ fun u : Str a =>
    hasCirc_op₃ (· * ·) ((IsProj.const (character (fun _ => 1) u)).hasCirc (s := 0)) (entry u)
  have value := hasCirc_op₃ (· + ·) combination (hasCirc_op₃ (fun e t => e - if u = 0 then t else 0) (entry u) total)
  have test : HasCirc (fun v : F3 => pattern b (fun _ => v) u) 12 := (HasCirc.table _).mono (by simp)
  refine (test.comp value).mono ?_
  rw [card_univ, card_univ, Fintype.card_fin]
  generalize Fintype.card (Str a) = J at *
  monomial_bound two

end Mod2Mod3
