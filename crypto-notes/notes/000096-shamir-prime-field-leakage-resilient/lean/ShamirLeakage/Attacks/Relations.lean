import Shared.Algebra.Polynomial.Lagrange
import Shared.Probability.Basic
import ShamirLeakage.Statements

/-!
# The relations that an adversary can use (Sections 2.1 and 3.1)

The `j`-th powers of the shares are values of the `j`-th power of the dealer's polynomial, so Lagrange interpolation
writes the `j`-th power of the secret as a weighted sum of them.
-/

namespace ShamirLeakage

open Finset Polynomial

namespace Attacks

variable {F : Type} [Field F] {n t : ℕ} {z : Fin n → F}

/-- The weight of party `i` when the parties in `T` interpolate at `0`. -/
noncomputable def weight (z : Fin n → F) (T : Finset (Fin n)) (i : Fin n) : F := (Lagrange.basis T z i).eval 0

theorem weight_ne_zero (hz : ValidPoints z) (T : Finset (Fin n)) (i : Fin n) : weight z T i ≠ 0 := by
  rw [weight, Lagrange.eval_basis]
  exact prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (sub_ne_zero.2 (hz.2 j).symm) (sub_ne_zero.2 (hz.1.ne (ne_of_mem_erase hj).symm))

theorem exists_parties (h : t ≤ n) : ∃ T : Finset (Fin n), #T = t :=
  (exists_subset_card_eq (s := univ) (by simpa)).imp fun _ => And.right

variable [Finite F]

/-- Every sharing satisfies the relation among the `j`-th powers. -/
theorem sum_weight_mul_pow (hz : ValidPoints z) {T : Finset (Fin n)} {j : ℕ} (hT : j * (t - 1) < #T) {s : F}
    {x : Fin n → F} (hx : x ∈ (shamir t z s).support) : ∑ i ∈ T, weight z T i * x i ^ j = s ^ j := by
  obtain ⟨a, rfl⟩ := mem_support_law.1 hx
  let P : F[X] := C s + ∑ l, monomial (l.val + 1) (a l)
  have low : P.natDegree ≤ t - 1 := natDegree_add_le_of_degree_le (by simp) <|
    natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_monomial_le _).trans l.2
  have interpolate := Lagrange.eval_eq_sum (s := T) hz.1.injOn
    (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt ((natDegree_pow_le_of_le j low).trans_lt hT))) 0
  simpa [P, eval_finsetSum, weight, Lagrange.eval_basis, mul_comm] using interpolate.symm

/-- Any `t` shares satisfy a linear relation. -/
theorem sum_weight_mul (hz : ValidPoints z) {T : Finset (Fin n)} (hT : 1 ≤ #T) {s : F} {x : Fin n → F}
    (hx : x ∈ (shamir #T z s).support) : ∑ i ∈ T, weight z T i * x i = s := by
  simpa using sum_weight_mul_pow hz (T := T) (j := 1) (by omega) hx

end Attacks

theorem power_relations : PowerRelations :=
  fun _ _ _ _ _ _ z hz T hT => ⟨Attacks.weight z T, fun _ _ => Attacks.sum_weight_mul_pow hz hT⟩

end ShamirLeakage
