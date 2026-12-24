import Toolkit.VisibleStructure.SymmetricBlocks.IdealExperiment
import Toolkit.VisibleStructure.SymmetricBlocks.Relations
/-!
# Step 3: the equations are rarely dependent

We pass to the residue field. There `δ` is at most twice the expected number of nonzero relations among the equations of a
uniform `A`, and the relations are counted by their rank. In place of the subspaces of each dimension we count their bases,
and divide by the number of bases that a subspace has.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
open Fintype (card)
variable {R K α : Type} [CommRing R] [Finite R] [Field K] [Fintype K] [Fintype α] {n d g j : ℕ}

/-- The event that defines `δ` depends only on images in the residue field. -/
theorem dependence_residue {φ : R →+* K} (onto : Function.Surjective φ) (units : ∀ x, φ x ≠ 0 → IsUnit x) :
    dependence R n d = dependence K n d := by
  have map_system (A : Blocks R n d) : system (A.map φ) = (system A).map φ := by ext; simp [system, apply_ite φ]
  have map_mirror (U : Blocks R n n) : mirror (U.map φ) = (mirror U).map φ := by ext; simp [mirror, apply_ite φ]
  simp only [dependence, ideal, symmetricPair, ex_map]
  rw [← ex_residue onto]
  refine ex_congr _ fun X => ?_
  rw [← ex_residue onto]
  simp only [Independent, map_mirror, ← Matrix.map_mul, map_system, leftInvertible_map units]

/-! ## From dependent equations to relations -/

theorem sum_ind (E : α → Prop) : ∑ x, ind (E x) = Nat.card {x // E x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [ind]

theorem card_mul_pr [Nonempty α] (E : α → Prop) : Nat.card α * (unif α).pr E = ∑ x, ind (E x) := by
  rw [← ex_ind, ex_unif, Nat.card_eq_fintype_card, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- A uniform vector lies in the kernel of a matrix of rank `r` with probability `ρ ^ (-r)`. -/
theorem pr_kernel {k w : Type} [Fintype w] (M : Matrix k w K) :
    (unif (w → K)).pr (M *ᵥ · = 0) = ((card K : ℝ) ^ M.rank)⁻¹ := by
  have pos : (0 : ℝ) < card K := Nat.cast_pos.2 Fintype.card_pos
  have kernel : Nat.card {v // M *ᵥ v = 0} = _ := Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker M.mulVecLin)
  rw [pr_unif', kernel, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, ← M.rank_add_finrank_ker]
  push_cast [pow_add]
  field_simp

/-- Row rank is column rank. -/
theorem pr_kernel_transpose {k w : Type} [Fintype k] [Fintype w] (M : Matrix k w K) :
    (unif (w → K)).pr (M *ᵥ · = 0) = (unif (k → K)).pr (· ᵥ* M = 0) := by
  simp only [← mulVec_transpose, pr_kernel, rank_transpose]

/-- The number of nonzero relations among the equations: the paper's `c(A) - 1`. -/
def relations (A : Blocks K n d) : ℝ := ∑ z : Equation d → K, ind (z ≠ 0 ∧ system A *ᵥ z = 0)

/-- `ω(A) ≤ c(A)`: the equations have `c(A)` times as many solutions as independent ones would. -/
theorem weight_le_relations (A : Blocks K n d) : weight A ≤ 1 + relations A := by
  have asVector : (unif (Mat K n d)).pr (equations A · = 0) = (unif _).pr (· ᵥ* system A = 0) := by
    simp only [← equations_eq_system]
    exact (pr_unif_equiv ((Equiv.curry (Fin n) (Fin d) K).trans of) _).symm
  refine (weight_le_count A).trans_eq ?_
  rw [asVector, ← pr_kernel_transpose, card_mul_pr, relations,
    show (1 : ℝ) = ∑ z : Equation d → K, if z = 0 then 1 else 0 by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by by_cases zero : z = 0 <;> simp [ind, zero]

/-- Dependent equations have `c(A) ≥ 2`, and then `c(A) ≤ 2 (c(A) - 1)`. -/
theorem dependence_le_relations : dependence K n d ≤ 2 * (unif (Blocks K n d)).ex relations := by
  rw [dependence, ideal_eq_weight, ← ex_const_mul]
  refine ex_mono _ fun A => ?_
  rw [mul_comm]
  refine ind_mul_le (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => ind_nonneg _)) fun dependent => ?_
  simp only [Independent, leftInvertible_iff, not_forall] at dependent
  obtain ⟨z, relation, nonzero⟩ := dependent
  have one : 1 ≤ relations A := (ind_pos ⟨nonzero, relation⟩).ge.trans <|
    Finset.single_le_sum (f := fun z => ind (z ≠ 0 ∧ system A *ᵥ z = 0)) (fun _ _ => ind_nonneg _) (Finset.mem_univ z)
  linarith [weight_le_relations A]

/-! ## Counting the relations by their rank -/

/-- The number of ways to write the pair `z` as `Vᵀ Zᵢ' V`, with `Zᵢ'` of side `j`. -/
def descriptions (j : ℕ) (z : Equation d → K) : ℝ :=
  ∑ x : Mat K j d × (Equation j → K), ind (spread x.1 x.2 = z)

theorem sum_descriptions : ∑ z : Equation d → K, descriptions j z = (card K : ℝ) ^ (j * d + card (Equation j)) := by
  have once (z : Equation d → K) : ∑ z', ind (z = z') = 1 :=
    (Finset.sum_eq_single z (fun _ _ other => ind_neg other.symm) (by simp)).trans (ind_pos rfl)
  simp only [descriptions]
  rw [Finset.sum_comm]
  simp only [once, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card, card_matrix, Fintype.card_fun, pow_add]
  simp only [Fintype.card_fin, Nat.cast_pow]

/-- A pair of rank `j` has one description for each invertible `j × j` matrix. These are at least `2 / 7` of all. -/
theorem many_descriptions {V : Mat K j d} {N : Mat K d j} (inverse : V * N = 1)
    (z : Equation j → K) : 2 / 7 * (card K : ℝ) ^ (j * j) ≤ descriptions j (spread V z) := by
  have invertible := mul_le_mul_of_nonneg_left (two_sevenths_le_invertibleFraction (n := Fin j) (residue_field K))
    (Nat.cast_nonneg (Nat.card (Mat K j j)))
  rw [invertibleFraction, card_mul_pr, sum_ind, card_matrix, Fintype.card_fin, mul_comm] at invertible
  rw [descriptions, sum_ind]
  refine invertible.trans (Nat.cast_le.2 (Nat.card_le_card_of_injective (fun T => ⟨(T.1 * V, spread T.1⁻¹ z), ?_⟩) ?_))
  · rw [spread_spread, nonsing_inv_mul_cancel_left _ _ T.2]
  · refine fun T T' same => Subtype.ext ?_
    simpa only [Matrix.mul_assoc, inverse, Matrix.mul_one] using congrArg (·.1.1 * N) same

/-- So each description of side `j` need only pay for a small part of the probability that the pair is a relation. -/
theorem pr_relation_le (z : Equation d → K) :
    ind (z ≠ 0) * (unif (Blocks K n d)).pr (system · *ᵥ z = 0)
      ≤ ∑ j ∈ Finset.Ico 2 (2 * d + 1), 7 / 2 / (card K : ℝ) ^ (j * j + n * j) * descriptions j z := by
  have pos : (0 : ℝ) < card K := Nat.cast_pos.2 Fintype.card_pos
  have nonneg (j : ℕ) : 0 ≤ 7 / 2 / (card K : ℝ) ^ (j * j + n * j) * descriptions j z :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ind_nonneg _)
  refine ind_mul_le (Finset.sum_nonneg fun j _ => nonneg j) fun nonzero => ?_
  obtain ⟨j, rank_le, V, N, inverse, described, unlikely⟩ := exists_rank n z
  have two_le : 2 ≤ j := not_lt.1 fun small => nonzero (described.symm.trans (spread_eq_zero small _ _))
  calc _ ≤ ((card K : ℝ) ^ (n * j))⁻¹ := unlikely
    _ = 7 / 2 / (card K : ℝ) ^ (j * j + n * j) * (2 / 7 * (card K : ℝ) ^ (j * j)) := by rw [pow_add]; field_simp
    _ ≤ 7 / 2 / (card K : ℝ) ^ (j * j + n * j) * descriptions j z :=
      mul_le_mul_of_nonneg_left (described ▸ many_descriptions inverse _) (by positivity)
    _ ≤ _ := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_Ico.2 ⟨two_le, by omega⟩)

/-- The expected number of relations of rank `j` is at most `7 / 2 * ρ ^ (-j (g + 1))`. -/
theorem ex_relations_le (hn : n = d + g) :
    (unif (Blocks K n d)).ex relations ≤ 7 / 2 * ∑ j ∈ Finset.Ico 2 (2 * d + 1), ((card K : ℝ)⁻¹ ^ (g + 1)) ^ j := by
  have one_le : (1 : ℝ) ≤ card K := by exact_mod_cast Fintype.card_pos
  unfold relations
  simp only [ex_sum, ind_and, ex_const_mul, ex_ind]
  refine (Finset.sum_le_sum fun z _ => pr_relation_le z).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have exponents : j * d + card (Equation j) + (g + 1) * j ≤ j * j + n * j := by subst hn; linarith [card_equation j]
  rw [← Finset.mul_sum, sum_descriptions, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← pow_mul, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le exponents

end
end Toolkit.SymmetricBlocks
