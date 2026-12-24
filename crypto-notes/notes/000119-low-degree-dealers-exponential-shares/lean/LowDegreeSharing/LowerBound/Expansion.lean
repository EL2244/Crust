import LowDegreeSharing.Degree
import LowDegreeSharing.LowerBound.Sampling

/-!
# An affine substitution does not raise the degree (Lemma 4.6)
-/

namespace LowDegreeSharing

open Finset

variable {ι G H : Type} [Fintype ι] [AddCommGroup G] [AddCommGroup H] {g : G → H} {d : ℕ}

/-- **Lemma 4.6.** The copy of a map of degree `d` is a polynomial of degree `d` in the bits of the seed. -/
theorem DegreeLE.comp_affine (h : DegreeLE g d) (ρ : Affine ι G) : IsCubePolynomial (fun u => g (affine ρ u)) d := by
  classical
  unfold affine
  induction (univ : Finset ι) using Finset.induction_on generalizing g d with
  | empty => simpa using .const (g ρ.1)
  | insert i s hi ih =>
    cases d with
    | zero => exact (IsCubePolynomial.const (g 0)).congr fun u => (degreeLE_zero_iff.1 h _).symm
    | succ d =>
      -- Translation by `uᵢ aᵢ` adds `uᵢ` times the derivative in the direction `aᵢ`.
      refine ((ih h).add ((ih (degreeLE_succ_iff.1 h (ρ.2 i))).bit_smul i)).congr fun u => ?_
      rw [sum_insert hi, add_comm (_ • ρ.2 i), ← add_assoc]
      cases u i <;> simp [fwdDiff]

end LowDegreeSharing
