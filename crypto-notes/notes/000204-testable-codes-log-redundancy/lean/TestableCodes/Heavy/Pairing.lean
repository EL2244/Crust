import Shared.LinearAlgebra.RankBlocks
import TestableCodes.Construction.ReedMuller

/-!
# The bilinear form of a word

A word `w` pairs two polynomials by the value `w (p p')` of their product. Each error contributes a matrix of rank one,
so a large rank is evidence of many errors. The rank does not change when we extend the field or change the coordinates,
and a minor is a sum of products of coordinates.
-/

noncomputable section

namespace TestableCodes
open Finset Matrix

variable {k k' X σ σ' ι ι' κ κ' : Type} [Field k] [Field k'] [Fintype X] [Fintype σ] [Fintype σ'] [Fintype ι']
  [Fintype κ] [Fintype κ'] {w : X → k} {v : X → σ → k} {v' : X → σ' → k} {a b : ℕ}

/-- The matrix of the values `w (P i * Q j)`. -/
def pairing (w : X → k) (P : ι → X → k) (Q : κ → X → k) : Matrix ι κ k := .of fun i j => ∑ z, P i z * Q j z * w z

theorem pairing_eq_mul [DecidableEq X] (P : ι → X → k) (Q : κ → X → k) :
    pairing w P Q = of P * diagonal w * (of Q)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp [pairing, mul_right_comm]

/-- Taking linear combinations of the rows and of the columns does not increase the rank. -/
theorem rank_pairing_mono {P : ι → X → k} {Q : κ → X → k} {P' : ι' → X → k} {Q' : κ' → X → k}
    (hP : ∀ i, P i ∈ Submodule.span k (.range P')) (hQ : ∀ j, Q j ∈ Submodule.span k (.range Q')) :
    (pairing w P Q).rank ≤ (pairing w P' Q').rank := by
  classical
  simp only [Submodule.mem_span_range_iff_exists_fun] at hP hQ
  choose A hA using hP
  choose B hB using hQ
  have rows : of P = of A * of P' := by ext i z; simp [Matrix.mul_apply, ← hA]
  have columns : of Q = of B * of Q' := by ext j z; simp [Matrix.mul_apply, ← hB]
  refine le_of_eq_of_le (congrArg rank ?_) (rank_mul_mul_le (of A) _ (of B)ᵀ)
  simp only [pairing_eq_mul, rows, columns, transpose_mul, Matrix.mul_assoc]

/-- The rank of the pairing between the polynomials of degree at most `a` and those of degree at most `b` in the
coordinates `v`. -/
def pairingRank (w : X → k) (v : X → σ → k) (a b : ℕ) : ℕ :=
  (pairing w (monomial v (K := a)) (monomial v (K := b))).rank

theorem rank_le_pairingRank {P : ι → X → k} {Q : κ → X → k} (hP : ∀ i, HasDegreeLEIn v (P i) a)
    (hQ : ∀ j, HasDegreeLEIn v (Q j) b) : (pairing w P Q).rank ≤ pairingRank w v a b :=
  rank_pairing_mono (fun i => lowDegreeIn_le_span v (hP i)) fun j => lowDegreeIn_le_span v (hQ j)

/-- Each error contributes a matrix of rank one. -/
theorem pairingRank_le_hammingNorm [DecidableEq k] : pairingRank w v a b ≤ hammingNorm w :=
  rank_le_card_of_eq_sum {z | w z ≠ 0} (fun z i => monomial v i z) (fun z j => monomial v j z * w z) fun i j => by
    rw [sum_filter_of_ne fun z _ h => right_ne_zero_of_mul (right_ne_zero_of_mul h)]
    simp only [pairing, of_apply, mul_assoc]

/-- An affine change of coordinates does not increase the rank. -/
theorem pairingRank_mono (affine : ∀ i, HasDegreeLEIn v' (v · i) 1) : pairingRank w v a b ≤ pairingRank w v' a b :=
  rank_le_pairingRank (fun i => .comp_affine (g := id) (monomial_mem v i) affine)
    fun j => .comp_affine (g := id) (monomial_mem v j) affine

/-- Extending the field does not change the rank. -/
theorem pairingRank_map (f : k →+* k') :
    pairingRank (fun z => f (w z)) (fun z i => f (v z i)) a b = pairingRank w v a b := by
  have factor (z) (i : Option σ) : f (i.elim 1 (v z)) = i.elim 1 fun i => f (v z i) := by cases i <;> simp
  refine Eq.trans (congrArg rank ?_) (rank_map f _)
  ext i j
  simp only [pairing, monomial, of_apply, map_apply, map_sum, map_mul, map_prod, factor]

/-- An affine function `x` with the values `0` and `1` splits the errors in two, and gives a block triangular matrix. -/
theorem pairingRank_split {x : X → k} (affine : HasDegreeLEIn v x 1) (bit : ∀ z, x z * (1 - x z) = 0) :
    pairingRank (fun z => x z * w z) v a (b + 1) + pairingRank (fun z => (1 - x z) * w z) v (a + 1) b ≤
      pairingRank w v (a + 1) (b + 1) := by
  let P := Sum.elim (fun (i : Fin a → _) z => monomial v i z * x z) (monomial v (K := a + 1))
  let Q := Sum.elim (monomial v (K := b + 1)) fun (j : Fin b → _) z => monomial v j z * (1 - x z)
  calc _ ≤ (pairing w P Q).rank := by
        refine (rank_add_rank_le_rank_fromBlocks_zero₁₂ _ (pairing w (monomial v) (monomial v)) _).trans_eq
          (congrArg rank ?_)
        ext (i | i) (j | j)
        · exact sum_congr rfl fun z _ => by simp only [P, Q, Sum.elim_inl]; ring
        · refine (sum_eq_zero fun z _ => ?_).symm
          simp only [P, Q, Sum.elim_inl, Sum.elim_inr]
          linear_combination monomial v i z * monomial v j z * w z * bit z
        · rfl
        · exact sum_congr rfl fun z _ => by simp only [P, Q, Sum.elim_inr]; ring
    _ ≤ _ := rank_le_pairingRank (Sum.rec (fun i => .mul (monomial_mem v i) affine) (monomial_mem v))
        (Sum.rec (monomial_mem v) fun j => .mul (monomial_mem v j) ((HasDegreeLEIn.const 1).sub affine))

/-- **A minor is a long sum of products of the same shape.** Let each row be a product of `a` functions and each column
a product of `b` functions. Then every term of the minor has one value of each of these functions `ℓ p`. Only the
positions `z m p` at which they are read change from term to term. -/
theorem exists_minor_eq_sum (w : X → k) (d a b : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (c : M → k) (z : M → Fin d × (Fin a ⊕ Fin b) → X),
      ∀ ℓ : Fin d × (Fin a ⊕ Fin b) → X → k,
        (pairing w (fun i x => ∏ j, ℓ (i, .inl j) x) fun i x => ∏ j, ℓ (i, .inr j) x).det =
          ∑ m, c m * ∏ p, ℓ p (z m p) := by
  -- There is a term for each permutation and each choice of one position per column.
  refine ⟨Equiv.Perm (Fin d) × (Fin d → X), inferInstance, fun m => (Equiv.Perm.sign m.1 : ℤ) * ∏ i, w (m.2 i),
    fun m p => p.2.elim (fun _ => m.2 (m.1.symm p.1)) fun _ => m.2 p.1, fun ℓ => ?_⟩
  rw [det_apply', Fintype.sum_prod_type]
  refine sum_congr rfl fun π _ => ?_
  simp only [pairing, of_apply]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  rw [← Equiv.prod_comp π fun i => ∏ j, ℓ (i, .inl j) (z (π.symm i))]
  simp only [Equiv.symm_apply_apply]
  ring

end TestableCodes
