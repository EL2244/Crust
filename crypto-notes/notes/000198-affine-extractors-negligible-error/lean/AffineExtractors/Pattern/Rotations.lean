import AffineExtractors.Pattern.Conjugates
import AffineExtractors.Pattern.Shape
import AffineExtractors.Pattern.Slices

/-!
# Step 1: the leading form is the sum of the rotations of the pattern

The trace of `α P(x)` adds all `n` rotations of the pattern around the circle of conjugates. So on any slice its leading
form is the sum of these rotations, and that of its derivative is the sum of their derivatives.
-/

noncomputable section

namespace AffineExtractors

open Finset MvPolynomial

variable {n T R : ℕ} {U : Submodule 𝔽₂ (BitString n)} {τ : Type}

namespace Slice

variable {𝕃 : Type} [Field 𝕃] [Algebra 𝔽₂ 𝕃] (E : Slice U 𝕃 τ) (d : BitString n)

/-- The first two coefficients of `Q` are the leading forms of `f` and of its derivative in the direction `d`. -/
def LeadsWithDerivative : ℕ → (BitString n → 𝕃) → Polynomial (MvPolynomial τ 𝕃) → Prop
  | 0, _, _ => False
  | D + 1, f, Q => E.Leads (D + 1) f (Q.coeff 0) ∧ E.Leads D (fun x => f (x + d) - f x) (Q.coeff 1)

/-- On leading forms, the discrete derivative obeys the product rule. -/
theorem graded_leadsWithDerivative : Graded (E.LeadsWithDerivative d) where
  zero {D} pos := match D with
    | _ + 1 => ⟨.zero, Leads.zero.congr fun _ => (sub_self 0).symm⟩
  add {D _ _ _ _} h h' := match D with
    | _ + 1 => by
      simp only [LeadsWithDerivative, Polynomial.coeff_add]
      exact ⟨h.1.add h'.1, (h.2.add h'.2).congr fun _ => (add_sub_add_comm ..).symm⟩
  mul {D D' _ _ _ _} h h' := match D, D' with
    | D + 1, D' + 1 => by
      refine ⟨Polynomial.mul_coeff_zero (R := MvPolynomial τ 𝕃) .. ▸ h.1.mul h'.1, ?_⟩
      have rule := (h.1.mul h'.2).add (Nat.add_right_comm D D' 1 ▸ (h.2.mul h'.1).add (h.2.mul h'.2).lower)
      rw [add_zero, ← Polynomial.mul_coeff_one] at rule
      exact rule.congr fun x => by simp only [Pi.add_apply, Pi.mul_apply]; ring

end Slice

namespace BinaryField

variable (𝕃 : BinaryField n) (E : Slice U 𝕃 τ)

/-- What conjugate number `j` becomes on the slice. -/
def sliced (j : ℕ) : MvPolynomial τ 𝕃 := E.restrict (𝕃.conjugateOn U j)

theorem traceP_eq_sum_rotations (α : 𝕃) (x : BitString n) : algebraMap 𝔽₂ 𝕃 (𝕃.traceP T R α x) =
    ∑ j ∈ range n, α ^ 2 ^ j * Φ T R (n / (R + 12)) fun i => 𝕃.conjugate (j + i) x := by
  rw [traceP, FiniteField.algebraMap_trace_eq_sum_pow, 𝕃.finrank_eq, Nat.card_zmod]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, P, ← iterateFrobenius_def 2 j (Φ ..), map_Φ]
  simp only [iterateFrobenius_def, conjugate_apply, ← pow_mul, ← pow_add, add_comm j]

theorem leads_rotation (pos : 0 < R) (d : BitString n) (g j : ℕ) :
    E.LeadsWithDerivative d (2 * R + 3) (fun x => Φ T R g fun i => 𝕃.conjugate (j + i) x)
      (Φ T R g fun i => .C (𝕃.sliced E (j + i)) + .X * .C (C (𝕃.conjugate (j + i) d))) :=
  (E.graded_leadsWithDerivative d).pattern (y := fun i => 𝕃.conjugate (j + i)) pos fun i =>
    ⟨by simpa [sliced, conjugateOn] using Slice.Leads.linear (E := E) (𝕃.conjugate (j + i)),
      by simpa using Slice.Leads.const _⟩

/-- The leading form in case (i). -/
theorem leads_traceP (pos : 0 < R) (α : 𝕃) :
    E.Leads (2 * R + 3) (fun x => algebraMap 𝔽₂ 𝕃 (𝕃.traceP T R α x))
      (∑ j ∈ range n, C (α ^ 2 ^ j) * Φ T R (n / (R + 12)) fun i => 𝕃.sliced E (j + i)) := by
  refine (Slice.Leads.combination (fun j => ?_) _ n).congr fun x => (𝕃.traceP_eq_sum_rotations α x).symm
  have := (𝕃.leads_rotation (T := T) E pos 0 (n / (R + 12)) j).1
  rw [← Polynomial.constantCoeff_apply, map_Φ] at this
  simpa using this

/-- The leading form in case (ii). -/
theorem leads_derivative (pos : 0 < R) (α : 𝕃) (d : BitString n) :
    E.Leads (2 * R + 2) (fun x => algebraMap 𝔽₂ 𝕃 (𝕃.traceP T R α x + 𝕃.traceP T R α (x + d)))
      (∑ j ∈ range n, C (α ^ 2 ^ j) *
        Φ' T R (n / (R + 12)) (fun i => 𝕃.sliced E (j + i)) fun i => C (𝕃.conjugate (j + i) d)) :=
  (Slice.Leads.combination (fun j => (𝕃.leads_rotation E pos d _ j).2) _ n).congr fun x => by
    simp only [mul_sub, sum_sub_distrib, ← traceP_eq_sum_rotations]
    rw [CharTwo.sub_eq_add, add_comm, map_add]

end BinaryField

end AffineExtractors
