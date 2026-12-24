import Shared.Algebra.Codes.Basic
import Shared.Cryptography.Ideal.Simulation
import Shared.LinearAlgebra.Logb
import Shared.Probability.Events
import ThreeQueryLCC.Definitions

/-!
# First properties of the definitions

The upper bounds are stated for the positions `0, …, n - 1`. The names of the positions do not matter, so the bounds
apply to any code of length `n`, such as a Reed–Muller code, whose positions are the points of a vector space.
-/

namespace ThreeQueryLCC

open Cryptography (QueryAlg)
open Fintype (card)

variable {ι κ A : Type} {q : ℕ} {ρ ε ε' : ℝ} {C : Set (ι → A)}

/-- A linear code stores `log |F|` bits for each dimension. -/
theorem bits_linear {F : Type} [Field F] [Fintype F] [Finite ι] (C : LinearCode F ι) :
    bits (C : Set (ι → F)) = C.dim * log₂ (card F) := by
  rw [← Real.logb_pow, ← Nat.cast_pow, ← C.natCard_eq]
  rfl

theorem IsLCC.mono [Fintype ι] [DecidableEq A] (h : IsLCC q ρ ε C) (hε : ε ≤ ε') : IsLCC q ρ ε' C := fun i =>
  (h i).imp fun _ ⟨queries, correct⟩ => ⟨queries, fun x hx y close => le_trans (by linarith) (correct x hx y close)⟩

/-- A locally correctable code stays one when its positions are renamed. -/
theorem IsLCC.rename [Fintype ι] [Fintype κ] [DecidableEq A] (h : IsLCC q ρ ε C) (e : κ ≃ ι) :
    IsLCC q ρ ε ((· ∘ e) '' C) := fun i => by
  obtain ⟨corrector, queries, correct⟩ := h (e i)
  refine ⟨corrector.map (QueryAlg.subst fun p => .query (e.symm p)), fun _ mem => ?_, ?_⟩
  · obtain ⟨T, hT, rfl⟩ := Law.mem_support_map.1 mem
    simpa using (queries T hT).subst (c := 1) fun p => QueryAlg.atMost_query (e.symm p)
  rintro _ ⟨x, hx, rfl⟩ y close
  have distance : hammingDist (x ∘ e) y = hammingDist x (y ∘ e.symm) := Finset.card_equiv e fun p => by simp
  rw [distance, Fintype.card_congr e] at close
  simpa [Law.pr_map, Function.comp_def] using correct x hx _ close

theorem bits_rename (e : κ ≃ ι) : bits ((· ∘ e) '' C) = bits C := by
  rw [bits, bits, Nat.card_image_of_injective e.surjective.injective_comp_right]

end ThreeQueryLCC
