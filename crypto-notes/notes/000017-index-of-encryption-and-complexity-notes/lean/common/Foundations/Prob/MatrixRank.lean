import Foundations.Math.MatrixRank
import Foundations.Prob.Triangular

/-! Full rank of a uniform matrix that has more columns than rows. -/

noncomputable section

namespace Pke

open Finset

/-- Independent uniform vectors indexed by `Q` are all orthogonal to a fixed nonzero vector with probability
`1 / 2 ^ |Q|`. -/
theorem pr_orthogonal {Sl Q : Type} [Fintype Sl] [Fintype Q] {v : Sl → F2} (hv : v ≠ 0) :
    ((unif (Q → Sl → F2)).pr fun H => ∀ y, v ⬝ᵥ H y = 0) = 1 / 2 ^ Fintype.card Q := by
  classical
  simpa [← law_pi_unif fun _ : Q => law_dotProduct hv, funext_iff] using pr_unif_eq (0 : Q → F2)

open Classical in
/-- If a uniform matrix has at least `n` more columns than rows, its columns fail to contain a basis with
probability at most `1 / 2 ^ n`. -/
theorem pr_no_basis {Sl Q : Type} [Fintype Sl] [Fintype Q] {n : ℕ} (h : Fintype.card Sl + n ≤ Fintype.card Q) :
    ((unif (Q → Sl → F2)).pr fun H => ¬∃ β : Sl ↪ Q, IsUnit (Matrix.of fun u v => H (β v) u)) ≤ 1 / 2 ^ n :=
  calc _ ≤ (unif (Q → Sl → F2)).pr fun H => ∃ v : {v : Sl → F2 // v ≠ 0}, ∀ y, v.1 ⬝ᵥ H y = 0 :=
        Law.pr_mono _ fun H hH => by
          by_contra none
          exact hH (exists_isUnit_of_forall_dotProduct fun v hv => by_contra fun ne => none ⟨⟨v, ne⟩, hv⟩)
    _ ≤ (Fintype.card {v : Sl → F2 // v ≠ 0} : ℝ) * (1 / 2 ^ Fintype.card Q) :=
        Law.pr_exists_le_card_mul_const _ fun v => (pr_orthogonal v.2).le
    _ ≤ 2 ^ Fintype.card Sl * (1 / 2 ^ (Fintype.card Sl + n)) := by
        gcongr
        · exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp)
        · norm_num
    _ = 1 / 2 ^ n := by
        rw [pow_add]
        field_simp

end Pke
