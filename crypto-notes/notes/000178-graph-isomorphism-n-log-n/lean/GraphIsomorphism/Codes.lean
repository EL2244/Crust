import GraphIsomorphism.Definitions
import Shared.Algebra.Codes.Dual
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# Codes with trivial hull

This is the reduction of Bardet, Otmani and Saeed-Taha. If a code meets its dual only in zero, the space is the direct
sum of the two, and there is a projector onto the code along its dual. The projector depends only on the code and
determines it. So a permutation takes one code to another exactly if it takes one projector to the other.
-/

noncomputable section

namespace GraphIsomorphism.Codes

open Complexity Equiv Matrix
open LinearCode (ofGenerator mem_ofGenerator)

section
variable {F : Type} [Field F] {n k : ℕ} {G H : Matrix (Fin k) (Fin n) F} {x y : Fin n → F}

/-- The orthogonal projector onto the code. The inverse is a generalized one, since the rows may be dependent. -/
def projector (G : Matrix (Fin k) (Fin n) F) : Matrix (Fin n) (Fin n) F := Gᵀ * genInverse (G * Gᵀ) * G

theorem mem_dual_iff : x ∈ (ofGenerator G).dual ↔ x ᵥ* Gᵀ = 0 := by
  rw [LinearCode.dual_ofGenerator, vecMul_transpose]
  rfl

theorem projector_mem : x ᵥ* projector G ∈ ofGenerator G := mem_ofGenerator.2 ⟨_, vecMul_vecMul ..⟩

theorem sub_projector_mem (hG : HasTrivialHull (ofGenerator G)) : x - x ᵥ* projector G ∈ (ofGenerator G).dual := by
  have all := congrArg LinearCode.dual hG
  rw [LinearCode.dual_inf, LinearCode.dual_dual, LinearCode.dual_bot] at all
  obtain ⟨d, hd, _, hc, rfl⟩ := Submodule.mem_sup.1 (all.ge (Submodule.mem_top (x := x)))
  obtain ⟨a, rfl⟩ := mem_ofGenerator.1 hc
  have solvable : ∃ b, b ᵥ* (G * Gᵀ) = (d + a ᵥ* G) ᵥ* Gᵀ :=
    ⟨a, by rw [add_vecMul, mem_dual_iff.1 hd, zero_add, vecMul_vecMul]⟩
  rw [mem_dual_iff, sub_vecMul, sub_eq_zero]
  simpa only [projector, vecMul_vecMul, Matrix.mul_assoc] using (vecMul_genInverse _ solvable).symm

/-- The projection of `x` is the only codeword that differs from `x` by a word of the dual. -/
theorem projector_eq (hG : HasTrivialHull (ofGenerator G)) (mem : y ∈ ofGenerator G)
    (orthogonal : x - y ∈ (ofGenerator G).dual) : x ᵥ* projector G = y := by
  refine sub_eq_zero.1 ((Submodule.mem_bot F).1 (Eq.le hG ⟨sub_mem projector_mem mem, ?_⟩))
  simpa using sub_mem orthogonal (sub_projector_mem (x := x) hG)

theorem mem_iff_fixed (hG : HasTrivialHull (ofGenerator G)) : x ∈ ofGenerator G ↔ x ᵥ* projector G = x :=
  ⟨fun mem => projector_eq hG mem (by simp), fun eq => eq ▸ projector_mem⟩

/-- Two codes with trivial hull are equivalent exactly if their projectors are isomorphic matrices. -/
theorem permEquivalent_iff (hG : HasTrivialHull (ofGenerator G)) (hH : HasTrivialHull (ofGenerator H)) :
    (ofGenerator G).PermEquivalent (ofGenerator H) ↔
      ∃ σ : Perm (Fin n), ∀ i j, projector G (σ i) (σ j) = projector H i j := by
  refine exists_congr fun σ => ?_
  have dot (x y : Fin n → F) : (x ∘ σ) ⬝ᵥ (y ∘ σ) = x ⬝ᵥ y := Equiv.sum_comp σ fun i => x i * y i
  have permute (x : Fin n → F) : (x ∘ σ) ᵥ* (projector G).submatrix σ σ = (x ᵥ* projector G) ∘ σ :=
    funext fun j => dot x fun i => projector G i (σ j)
  have onto (y : Fin n → F) : ∃ x, y = x ∘ σ := ⟨y ∘ σ.symm, by ext; simp⟩
  constructor
  · intro same i j
    have commute (y) : y ᵥ* projector H = y ᵥ* (projector G).submatrix σ σ := by
      obtain ⟨x, rfl⟩ := onto y
      rw [permute]
      refine projector_eq hH ((same _).1 projector_mem) fun c hc => ?_
      obtain ⟨c, rfl⟩ := onto c
      exact (dot c (x - x ᵥ* projector G)).trans (sub_projector_mem hG c ((same c).2 hc))
    simpa using (congrFun (commute (Pi.single i 1)) j).symm
  · intro same x
    rw [mem_iff_fixed hG, mem_iff_fixed hH, ← show (projector G).submatrix σ σ = projector H from Matrix.ext same,
      permute]
    exact σ.surjective.injective_comp_right.eq_iff.symm

end

theorem ptime_projector {α F : Type} [Field F] [Finite F] [Coded F] {e : α → Tree} {n k : α → ℕ}
    {G : ∀ a, Matrix (Fin (k a)) (Fin (n a)) F} (hn : PTime e n) (hG : PTime e G) :
    PTime e fun a (i j : Fin (n a)) => projector (G a) i j := by
  have field : PField e fun _ => F := .const F
  have ⟨_, _, _, _⟩ := field
  have rows := hG.rows.listed
  exact PTime.rows (by polytime)

end GraphIsomorphism.Codes
