import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.MvPolynomial.FiniteField
import Shared.Algebra.MvPolynomial.Lines
import ThreeQueryLCC.Constructions.Checks
import ThreeQueryLCC.Statements

/-!
# Reed–Muller codes are locally correctable

To find the value of a polynomial of degree `d` at a point, choose a random line through the point and interpolate from
`d + 1` other points of the line. We allow the direction of the line to be zero, so that each query is exactly uniform.
-/

namespace ThreeQueryLCC

open Fintype (card)
open LinearCode (reedMuller)

namespace Constructions

variable {F : Type} [Field F] [Fintype F] {r d : ℕ}

/-- Polynomials of degree less than `|F|` have distinct tables. -/
theorem dim_reedMuller (hd : d < card F) : (reedMuller (Fin r) F d).dim = (r + d).choose d := by
  have count := MvPolynomial.card_monomialsUpToDegree (Fin r) d
  rw [Fintype.card_fin] at count
  rw [← count]
  refine finrank_lowDegree.trans (Finset.card_bij (fun s _ => Finsupp.equivFunOnFinite.symm fun i => (s i : ℕ))
    (fun s hs => MvPolynomial.mem_monomialsUpToDegree.2 (Finset.mem_filter.1 hs).2)
    (fun s _ s' _ eq => funext fun i => Fin.ext (DFunLike.congr_fun eq i)) fun s hs => ?_)
  rw [MvPolynomial.mem_monomialsUpToDegree] at hs
  have small (i) : s i < card F :=
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs).trans_lt hd
  exact ⟨fun i => ⟨s i, small i⟩, by simpa using hs, Finsupp.ext fun _ => rfl⟩

theorem hasChecks_reedMuller (hd : d + 2 ≤ card F) :
    HasChecks (d + 1) (card (Fin r → F)) (reedMuller (Fin r) F d : Set ((Fin r → F) → F)) := fun z => by
  classical
  obtain ⟨t⟩ : Nonempty (Fin (d + 1) ↪ {t : F // t ≠ 0}) :=
    Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_subtype_compl]; omega)
  refine ⟨Fin r → F, inferInstance, fun h direction => z + (t h).1 • direction, le_rfl,
    fun h _ _ eq => smul_right_injective _ (t h).2 (add_left_cancel eq), fun direction f hf f' hf' agree => ?_⟩
  obtain ⟨g, degree, onLine⟩ := HasDegreeLE.exists_polynomial_on_line hf z direction
  obtain ⟨g', degree', onLine'⟩ := HasDegreeLE.exists_polynomial_on_line hf' z direction
  obtain rfl : g = g' := g.eq_of_natDegree_lt_card_of_eval_eq g' (Subtype.val_injective.comp t.injective)
    (fun h => by rw [← onLine, ← onLine']; exact agree h) (by rw [Fintype.card_fin]; omega)
  simpa using (onLine 0).trans (onLine' 0).symm

end Constructions

open Constructions in
/-- The standard example of Section 1, for every degree. -/
theorem reedMullerIsCorrectable : ReedMullerIsCorrectable := fun F _ _ _ r d hd =>
  ⟨dim_reedMuller (by omega), fun ρ => (hasChecks_reedMuller hd).isLCC Fintype.card_pos fun _ => by
    rw [Nat.cast_succ, mul_assoc]⟩

end ThreeQueryLCC
