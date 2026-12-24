import FourierGrowth.Modules.Euler
import FourierGrowth.Modules.Halves
/-!
# The function that an object represents (Definition 4.1, Lemma 4.2 (e))

The value of r_E at a point is the alternating sum of the dimensions of the fibres of the cohomology.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory GradedModule Module

variable {K : Type} [Field K] {n : ℕ}

/-- **Definition 4.1**: the function r_E. -/
def r (E : 𝒟 K n) (x : Fin n → Bool) : ℝ := euler (fibre x) E

theorem r_additive : IsAdditive (r (K := K) (n := n)) := fun _ _ _ t => funext fun x => by
  simp only [r, Pi.add_apply, euler_additive (fibre x) (fun _ h => h.finiteDimensional_fibre x) t, Int.cast_add]

theorem r_of {M : GradedModule K n} (finite : M.IsFinite) (x) : r (.of finite) x = finrank K ((fibre x).obj M) := by
  rw [r, euler_of, Int.cast_natCast]

/-- **Lemma 4.2 (e).** Forgetting a variable adds the two halves of the function. -/
theorem r_Res (E : 𝒟 K (n + 1)) (y) : r (𝒟.Res.obj E) y = r E (Fin.cons false y) + r E (Fin.cons true y) := by
  rw [r, r, r, euler_lift, ← Int.cast_add, Int.cast_inj]
  exact alternating_add (finite_support_finrank (resFunctor K n ⋙ fibre y) E)
    fun i => (E.isFinite_H i).finrank_fibre_res y

/-- **Lemma 4.2 (e).** A free variable makes the two halves equal. -/
theorem r_Ind (X : 𝒟 K n) (y) : r (𝒟.Ind.obj X) (Fin.cons false y) = r (𝒟.Ind.obj X) (Fin.cons true y) := by
  rw [r, r, euler_lift, euler_lift]
  exact congrArg _ (congrArg alternating (funext fun i => finrank_fibre_ind y (X.H i)))

end FourierGrowth
