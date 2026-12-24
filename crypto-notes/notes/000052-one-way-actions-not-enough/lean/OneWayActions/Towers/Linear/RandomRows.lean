import Shared.Probability.Basic
import Shared.Probability.RandomLinear
import Shared.LinearAlgebra.Subspaces

/-!
# A few random rows are in general position

A fixed vector is rarely a combination of a few random rows, even modulo a fixed vector `a`. For the vector 0 this says that
the rows are independent modulo `a`. Everything that the Fourier analysis needs to know about ranks follows from that.
-/

noncomputable section
namespace OneWayActions
open Matrix Classical
open Fintype (card)

variable {F : Type} [Field F] {ρ m : ℕ} {R : Matrix (Fin ρ) (Fin m) F} {a v : Fin m → F}

/-- Some nontrivial combination of the rows of `R` is `v`, up to a multiple of `a`. -/
def Reaches (R : Matrix (Fin ρ) (Fin m) F) (a v : Fin m → F) : Prop := ∃ ξ ≠ 0, ∃ t : F, ξ ᵥ* R + t • a = v

theorem pr_reaches_le [Fintype F] (a v : Fin m → F) :
    ((unif (Matrix (Fin ρ) (Fin m) F)).pr fun R => Reaches R a v) ≤ card F ^ (ρ + 1) / card F ^ m := by
  calc _ ≤ (unif (Matrix (Fin ρ) (Fin m) F)).pr fun R => ∃ c : (Fin ρ → F) × F, c.1 ≠ 0 ∧ c.1 ᵥ* R = v - c.2 • a :=
        Law.pr_mono _ fun R ⟨ξ, ne, t, eq⟩ => ⟨(ξ, t), ne, eq_sub_of_add_eq eq⟩
    _ ≤ card ((Fin ρ → F) × F) * (1 / card (Fin m → F)) := by
        refine Law.pr_exists_le_card_mul_const _ fun c => ?_
        by_cases zero : c.1 = 0
        · exact (Law.pr_eq_zero _ fun _ both => both.1 zero).trans_le (one_div_nonneg.2 (Nat.cast_nonneg _))
        · exact (Law.pr_mono _ fun _ => And.right).trans_eq (pr_eq_of_unif (law_vecMul zero) _)
    _ = _ := by simp [pow_succ, div_eq_mul_inv]

/-- If the rows are independent modulo `a`, they take any given values on some vector that `a` annihilates. -/
theorem exists_mulVec_eq_of_not_reaches (independent : ¬Reaches R a 0) (y : Fin ρ → F) : ∃ s, R *ᵥ s = y ∧ a ⬝ᵥ s = 0 := by
  obtain ⟨R, rfl⟩ := of.surjective R
  obtain ⟨s, solves⟩ := (exists_mulVec_eq_iff (of (vecCons a R)) (vecCons 0 y)).2 fun c relation => by
    rw [vecMul_cons, add_comm] at relation
    have trivial : vecTail c = 0 := not_not.1 fun ne => independent ⟨_, ne, _, relation⟩
    simp [trivial]
  rw [cons_mulVec, vecCons_inj] at solves
  exact ⟨s, solves.symm⟩

/-- The same for several columns at once. -/
theorem exists_mul_eq_of_not_reaches {ι : Type} (independent : ¬Reaches R a 0) (W : Matrix (Fin ρ) ι F) :
    ∃ D : Matrix (Fin m) ι F, R * D = W ∧ a ᵥ* D = 0 := by
  choose s solves orthogonal using fun j => exists_mulVec_eq_of_not_reaches independent fun i => W i j
  exact ⟨of fun i j => s j i, Matrix.ext fun i j => congrFun (solves j) i, funext orthogonal⟩

/-- A vector that is not in the span of `a` and the rows is nonzero somewhere on their common kernel. -/
theorem exists_dotProduct_ne_zero_of_not_reaches (far : ¬Reaches R a v) (new : ∀ t : F, t • a ≠ v) :
    ∃ s, R *ᵥ s = 0 ∧ a ⬝ᵥ s = 0 ∧ v ⬝ᵥ s ≠ 0 := by
  obtain ⟨R, rfl⟩ := of.surjective R
  by_contra! vanishes
  obtain ⟨c, combination⟩ := (exists_mulVec_eq_iff (of (vecCons a R))ᵀ v).2 fun s kernel => by
    rw [vecMul_transpose, cons_mulVec, cons_eq_zero_iff] at kernel
    exact (dotProduct_comm s v).trans (vanishes s kernel.2 kernel.1)
  rw [mulVec_transpose, vecMul_cons, add_comm] at combination
  exact far ⟨_, fun zero => new (vecHead c) (by simpa [zero] using combination), _, combination⟩

end OneWayActions
