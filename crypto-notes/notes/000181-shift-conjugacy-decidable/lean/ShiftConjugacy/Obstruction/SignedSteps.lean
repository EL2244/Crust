import ShiftConjugacy.Obstruction.Periodicity
import ShiftConjugacy.Equivalences
/-!
# The sign-gyration number of a step with entries of either sign

Such a step is not a conjugacy, and there are no orbits to count. But the number modulo k is periodic in the entries, so
we reduce them modulo k^k and count the orbits of the result. The triangle identity survives the reduction.
-/
namespace ShiftConjugacy.SignGyration
open Finset
variable {ι κ μ : Type} {k : ℕ}

def reduce (k : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ ℕ := R.map fun x => (x % (k ^ k : ℕ)).toNat

theorem cast_reduce (R : Matrix ι κ ℤ) (i : ι) (j : κ) : (reduce k R i j : ZMod (k ^ k)) = R i j := by
  rw [reduce, Matrix.map_apply, ← Int.cast_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 Nat.pow_self_pos.ne')), ZMod.intCast_mod]

variable [Fintype ι] [Fintype κ] [Fintype μ]

/-- **The sign-gyration invariants of the step RS → SR**, when `a` and `b` number the vertices of the two graphs. Kim,
Roush and Wagoner write them as polynomials in the entries of R and S. Periodicity extends them to negative entries in
the same way, with no need for the formulas. -/
noncomputable def stepClass (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) : ∀ k, ZMod k :=
  fun k => natClass k a b (reduce k R) (reduce k S)

theorem natClass_congr_left {a : ι ↪ ℕ} {b : κ ↪ ℕ} {R R' : Matrix ι κ ℕ} (S : Matrix κ ι ℕ)
    (h : ∀ i j, (R i j : ZMod (k ^ k)) = R' i j) : natClass k a b R S = natClass k a b R' S := by
  classical
  rw [← natClass_mod_left a b R, ← natClass_mod_left a b R']
  exact congrArg (natClass k a b · S) (Matrix.ext fun i j => (ZMod.natCast_eq_natCast_iff' ..).1 (h i j))

/-- The triangle identity carries periodicity from the first matrix to the second. -/
theorem natClass_congr {a : ι ↪ ℕ} {b : κ ↪ ℕ} {R R' : Matrix ι κ ℕ} {S S' : Matrix κ ι ℕ}
    (hR : ∀ i j, (R i j : ZMod (k ^ k)) = R' i j) (hS : ∀ i j, (S i j : ZMod (k ^ k)) = S' i j) :
    natClass k a b R S = natClass k a b R' S' := by
  classical
  have (S : Matrix κ ι ℕ) : natClass k a b R' S = natClass k a a (R' * S) 1 - natClass k b a S R' := by
    rw [natClass_triangle a b a, Matrix.mul_one, Matrix.one_mul, add_sub_cancel_right]
  rw [natClass_congr_left S hR, this, this, natClass_congr_left R' hS,
    natClass_congr_left (R := R' * S) (R' := R' * S') 1 (by simp [Matrix.mul_apply, hS])]

/-- **The triangle identity.** -/
theorem stepClass_triangle (a : ι ↪ ℕ) (b : κ ↪ ℕ) (c : μ ↪ ℕ) (R : Matrix ι κ ℤ) (R' : Matrix κ μ ℤ)
    (S : Matrix μ ι ℤ) :
    stepClass a c (R * R') S = stepClass a b R (R' * S) + stepClass b c R' (S * R) := funext fun k => by
  refine Eq.trans ?_ ((natClass_triangle a b c (reduce k R) (reduce k R') (reduce k S)).trans (congrArg₂ _ ?_ ?_)) <;>
    apply natClass_congr <;> simp [Matrix.mul_apply, cast_reduce]

theorem stepClass_one [DecidableEq ι] (a : ι ↪ ℕ) (A : Matrix ι ι ℤ) : stepClass a a 1 A = 0 := by
  simpa using stepClass_triangle a a a 1 1 A

/-- On a non-negative step, they are the numbers of its conjugacy. -/
theorem stepClass_toInt (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) :
    stepClass a b (toInt R) (toInt S) = fun k => natClass k a b R S :=
  funext fun k => by apply natClass_congr <;> simp [cast_reduce]

end ShiftConjugacy.SignGyration
