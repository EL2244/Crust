import SearchToDecision.Counting.Families

/-!
# The terms of the count

The term of an index is the value of an invariant `u` on a neighbor of the code, where the chosen columns decide which neighbor.
We take the alternating sum of these terms over rescalings of the chosen columns by `α`. Then a product of terms has mean zero
as soon as some column occurs in only one of them. These are the functions `γ`, `γ^ν` and `ũ_ν` in the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix MonomialMap
open Fintype (card)

variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype E] [Fintype ρ]

/-- The sign `(-1)^|S|`. -/
def subsetSign (S : E → Bool) : ℝ := ∏ i, if S i then -1 else 1

theorem abs_subsetSign (S : E → Bool) : |subsetSign S| = 1 := by
  rw [subsetSign, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by split <;> simp

/-- An alternating sum vanishes if its terms do not depend on one of the components. -/
theorem mean_subsetSign_mul [DecidableEq E] {f : (E → Bool) → ℝ} (i : E) (ignores : ∀ S b, f (Function.update S i b) = f S) :
    𝔼 S, subsetSign S * f S = 0 := by
  have sign (S : E → Bool) (b : Bool) :
      subsetSign (Function.update S i b) = (if b then -1 else 1) * ∏ j ∈ Finset.univ.erase i, if S j then -1 else 1 := by
    rw [subsetSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [unif_pi, Law.ex_pi_update _ i]
  refine (Law.ex_congr _ fun S => ?_).trans (Law.ex_const _ 0)
  rw [ex_unif_bool, ignores, ignores, sign, sign, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  ring

/-- The mean of `u` over the neighbors `Y + D V'` of `Y` for which `V'` is congruent to `V` modulo the rows of `Y`. -/
def neighborMean (u : Matrix ρ ι F → ℝ) : AuxFn F E ρ ι := fun Y D V => 𝔼 Ξ : Matrix E ρ F, u (Y + D * (V + Ξ * Y))

variable {u : Matrix ρ ι F → ℝ} (Y : Matrix ρ ι F) (D : Matrix ρ E F) (V : Matrix E ι F)

theorem abs_neighborMean_le (bound : ∀ Y, |u Y| ≤ 1) : |neighborMean u Y D V| ≤ 1 := Law.abs_ex_le_const _ fun _ => bound _

theorem neighborMean_shift (Ξ : Matrix E ρ F) : neighborMean u Y D (V + Ξ * Y) = neighborMean u Y D V := by
  simp only [neighborMean, add_assoc, ← Matrix.add_mul]
  exact mean_add_left Ξ fun Ξ => u (Y + D * (V + Ξ * Y))

theorem neighborMean_unit_mul [DecidableEq ρ] (hu : RowInvariant u) {S : Matrix ρ ρ F} (hS : IsUnit S) :
    neighborMean u (S * Y) (S * D) V = neighborMean u Y D V := by
  refine (Law.ex_congr _ fun Ξ => ?_).trans (mean_mul_unit hS fun Ξ => u (Y + D * (V + Ξ * Y)))
  rw [Matrix.mul_assoc, ← Matrix.mul_add, hu S _ hS, Matrix.mul_assoc]

variable [Fintype ι] [DecidableEq ι]

/-- The term of the index `ν`, which shifts the auxiliary variables by the chosen columns. -/
def indexTerm (u : Matrix ρ ι F → ℝ) (ν : Index F E ι) : AuxFn F E ρ ι := fun Y D V =>
  neighborMean u Y (D - Y * ν.select) (V - ν.place)

/-- The alternating mean of the terms of `ν` and its rescalings by `α`. -/
def signedTerm (α : Fˣ) (u : Matrix ρ ι F → ℝ) (ν : Index F E ι) : AuxFn F E ρ ι := fun Y D V =>
  𝔼 S : E → Bool, subsetSign S * indexTerm u (ν.rescale α S) Y D V

variable {B : Finset ι} {g : MonomialMap F ι} (α : Fˣ) (ν : Index F E ι)

theorem indexTerm_monomial (hu : Marked u B) (hg : g ∈ fixing F B) :
    indexTerm u ν (Y * g.matrix) D (V * g.matrix) = indexTerm u (g • ν) Y D V := by
  refine Law.ex_congr _ fun Ξ => Eq.trans (congrArg u ?_) (hu g hg _)
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, Index.matrix_mul_select, Index.place_mul_matrix]

theorem signedTerm_monomial (hu : Marked u B) (hg : g ∈ fixing F B) :
    signedTerm α u ν (Y * g.matrix) D (V * g.matrix) = signedTerm α u (g • ν) Y D V := by
  simp only [signedTerm, indexTerm_monomial Y D V _ hu hg, Index.smul_rescale]

theorem sq_signedTerm_le :
    signedTerm α u ν Y D V ^ 2 ≤ 𝔼 S : E → Bool, indexTerm (fun Z => u Z ^ 2) (ν.rescale α S) Y D V := by
  refine (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun S => ?_)
  rw [mul_pow, ← sq_abs, abs_subsetSign, one_pow, one_mul]
  exact Law.ex_sq_le _ _

/-- Over uniform auxiliary variables, every term is the mean of `u` after `e` steps. -/
theorem mean_indexTerm (u : Matrix ρ ι F → ℝ) : 𝔼 D, 𝔼 V, indexTerm u ν Y D V = T (card E) u Y := by
  rw [T_card, ← mean_sub_right (Y * ν.select) fun D => 𝔼 V : Matrix E ι F, u (Y + D * V)]
  refine Law.ex_congr _ fun D => (mean_sub_right ν.place (neighborMean u Y _)).trans ((Law.ex_comm ..).trans ?_)
  simp only [mean_add_right _ fun V => u (Y + (D - Y * ν.select) * V), Law.ex_const]

/-- The first moments vanish. -/
theorem jointMoment_signedTerm_one [Nonempty E] (u : Matrix ρ ι F → ℝ) (π : Fin 1 → Index F E ι) :
    jointMoment (signedTerm α u) π Y = 0 := by
  classical
  simp only [jointMoment, Fin.prod_univ_one, signedTerm, Law.ex_comm _ (unif (E → Bool)), Law.ex_const_mul, mean_indexTerm]
  exact mean_subsetSign_mul (Classical.arbitrary E) fun _ _ => rfl

theorem jointMoment_signedTerm_two_le (u : Matrix ρ ι F → ℝ) :
    jointMoment (signedTerm α u) (fun _ : Fin 2 => ν) Y ≤ T (card E) (fun Z => u Z ^ 2) Y := by
  simp only [jointMoment, Fin.prod_univ_two, ← sq]
  refine (Law.ex_mono _ fun D => Law.ex_mono _ fun V => sq_signedTerm_le Y D V α ν).trans_eq ?_
  simp only [Law.ex_comm _ (unif (E → Bool)), mean_indexTerm, Law.ex_const]

/-- The signed terms of an invariant form a family. -/
theorem Machine.Invariant.family [Bits F] [DecidableEq ρ] {M : Machine F} [M.Fits ρ] [M.Fits ι] [M.Fits E] {s : ℝ}
    (hu : M.Invariant u B s) (α : Fˣ) : M.Family (signedTerm α u : Index F E ι → AuxFn F E ρ ι) B (s + 8) where
  estimates ν := by
    have x : M.Computes (fun x : Matrix ρ ι F × Matrix ρ E F × Matrix E ι F => x) 0 := .id
    have neighbor (ν : Index F E ι) (Ξ : Matrix E ρ F) := x.fst.add
      ((x.snd.fst.sub (x.fst.mul (.const ν.select))).mul ((x.snd.snd.sub (.const ν.place)).add ((Computes.const Ξ).mul x.fst)))
    refine .ex _ fun S => ?_
    exact ((Estimates.ex (unif _) fun Ξ => hu.estimates.comp (neighbor (ν.rescale α S) Ξ)).const_mul (abs_subsetSign S).le).mono
      (by linarith)
  admissible ν := by
    refine ⟨fun S Y D V hS => ?_, fun Ξ Y D V _ => ?_⟩
    · simp only [signedTerm, indexTerm, Matrix.mul_assoc, ← Matrix.mul_sub, neighborMean_unit_mul Y _ _ hu.rows hS]
    · simp only [signedTerm, indexTerm, add_sub_right_comm, neighborMean_shift]
  permuted g hg ν Y D V := signedTerm_monomial Y D V α ν hu.marked hg

end SearchToDecision
