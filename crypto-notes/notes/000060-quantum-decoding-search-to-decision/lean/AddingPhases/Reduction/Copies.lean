import AddingPhases.Reduction.Decoders
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.Triangular

/-!
# One error vector stands for all

A copy permutes the columns at random, so the distribution of its advantage `δ` does not depend on the error vector. The mean of
`δ` is the advantage of the distinguisher, up to its sign, and the mean of `δ²` is `spread`.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix

variable {n r c t : ℕ} {e : Str n}

/-! ## Gaps and advantages are differences of probabilities -/

theorem abs_ex_accepts_sub_le_one {α β : Type} (D : Test n r) (μ : Law α) (ν : Law β) (I : α → Instance n r)
    (J : β → Instance n r) : |(μ.ex fun a => accepts D (I a)) - ν.ex fun b => accepts D (J b)| ≤ 1 := by
  change |(μ.bind (D ∘ I)).mass 1 - (ν.bind (D ∘ J)).mass 1| ≤ 1
  exact abs_sub_le_of_nonneg_of_le (Law.mass_nonneg ..) (Law.mass_le_one ..) (Law.mass_nonneg ..) (Law.mass_le_one ..)

theorem abs_edge_le_one (D : Test n r) (e : Str n) : |edge D e| ≤ 1 := abs_ex_accepts_sub_le_one D _ _ _ id

theorem abs_gap_le_one [NeZero c] (D : Test n r) (I : Instance n (r + c)) (x : Str n) : |gap D I x| ≤ 1 :=
  abs_ex_accepts_sub_le_one D _ _ _ _

/-! ## The advantage of a copy -/

theorem edge_permuted (D : Test n r) (π : Equiv.Perm (Fin n)) (e : Str n) : edge (permuted D π) e = edge D (e ∘ π) := by
  have uniform : (law fun A : Matrix (Fin r) (Fin n) F2 => A.submatrix id π) = unif _ :=
    law_submatrix Function.injective_id π.injective
  have same_syndrome (A : Matrix (Fin r) (Fin n) F2) : A.submatrix id π *ᵥ (e ∘ π) = A *ᵥ e :=
    funext fun i => Equiv.sum_comp π fun j => A i j * e j
  simp only [edge, ex_unif_pair, ← Law.ex_sub]
  refine Eq.trans ?_ (ex_unif_comp uniform _)
  simp only [same_syndrome]
  rfl

/-- For every error vector of weight `t`, the advantage of a copy is distributed as for a uniform one. -/
theorem ex_copy_edge (he : hammingNorm e = t) (𝒟 : Law (Test n r)) (φ : ℝ → ℝ) :
    ((copy 𝒟).ex fun D => φ (edge D e)) = 𝒟.ex fun D => (fixedWeight n t).ex fun e => φ (edge D e) := by
  simp only [← he, ← law_perm_eq_fixedWeight, copy, Law.ex_bind, ex_law, edge_permuted]

/-- The mean `a` of `δ`. -/
def signedAdvantage (t : ℕ) (𝒟 : Law (Test n r)) : ℝ := 𝒟.ex fun D => (fixedWeight n t).ex fun e => edge D e

theorem abs_signedAdvantage (t : ℕ) (𝒟 : Law (Test n r)) :
    |signedAdvantage t 𝒟| = advantage t fun I => 𝒟.ex (accepts · I) := by
  simp only [advantage, signedAdvantage, syndromeDecoding, edge, Law.ex_sub, Law.ex_const, Law.ex_bind, Law.ex_map]
  simp only [Law.ex_comm 𝒟, Law.ex_comm (fixedWeight n t) (unif _)]

theorem signedAdvantage_sq_le (t : ℕ) (𝒟 : Law (Test n r)) : signedAdvantage t 𝒟 ^ 2 ≤ spread t 𝒟 :=
  (𝒟.ex_sq_le _).trans (𝒟.ex_mono fun _ => Law.ex_sq_le _ _)

/-- To bound the success of a decoder, fix the error vector and average over the matrix. -/
theorem le_success (ht : 1 ≤ t) (htn : t ≤ n) {returns : Instance n r → Str n → ℝ} {p : ℝ}
    (h : ∀ e : Str n, hammingNorm e = t → e ≠ 0 → p ≤ (unif (Matrix (Fin r) (Fin n) F2)).ex fun H => returns (H, H *ᵥ e) e) :
    p ≤ success t returns := by
  simp only [success, syndromeDecoding, Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm]
  refine Law.const_le_ex_support _ fun e he => ?_
  rw [mem_support_fixedWeight htn] at he
  exact h e he (by rintro rfl; simp [← he] at ht)

end AddingPhases
