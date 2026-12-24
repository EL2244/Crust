import SearchToDecision.Statements
import SearchToDecision.Short.Subcodes

/-!
# Averaging over all subspaces (Lemma 5.1)

The reductions select subcodes by the subspaces `x₂ = x₁ Δ` of the guessed entries, while Lemma 5.1 uses all subspaces of
dimension `t`. A uniform one of these is the image of one of the first kind under a uniform invertible matrix. So the average in
Lemma 5.1 is a mean of averages of the first kind, and its variance is no larger.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

/-- A matrix with independent rows, times a uniform invertible matrix, is uniform among the matrices with independent rows. -/
theorem mean_mul_uniform_unit {F τ κ : Type} [Field F] [Fintype F] [Fintype τ] [Fintype κ] [DecidableEq κ] {Q₀ : Matrix τ κ F}
    (full : Q₀.rank = card τ) (f : Matrix τ κ F → ℝ) :
    𝔼 S : GL κ F, f (Q₀ * S.val) = ((unif (Matrix τ κ F)).cond fun Q => Q.rank = card τ).ex f := by
  have pos : 0 < ℙ[Q : Matrix τ κ F, Q.rank = card τ] := pr_unif_pos ⟨Q₀, full⟩
  have anyStart {Q : Matrix τ κ F} (also : Q.rank = card τ) :
      𝔼 S : GL κ F, f (Q * S.val) = 𝔼 S : GL κ F, f (Q₀ * S.val) := by
    obtain ⟨S, hS, moves⟩ := exists_unit_mul_eq (Q₀.rank_transpose.trans full) (Q.rank_transpose.trans also)
    obtain ⟨S', same⟩ : IsUnit Sᵀ := (isUnit_transpose S).2 hS
    rw [← mean_mul_left S' fun S => f (Q₀ * S.val), ← transpose_transpose Q, ← moves, transpose_mul, transpose_transpose]
    simp only [Units.val_mul, same, Matrix.mul_assoc]
  have preserved (S : GL κ F) : (((unif (Matrix τ κ F)).cond fun Q => Q.rank = card τ).ex fun Q => f (Q * S.val)) =
      ((unif (Matrix τ κ F)).cond fun Q => Q.rank = card τ).ex f := by
    rw [Law.ex_cond pos, Law.ex_cond pos]
    refine congrArg (· / _) (Eq.trans ?_ (mean_mul_unit S.isUnit _))
    simp only [rank_mul_unit]
  rw [← Law.ex_const (unif (GL κ F)) (Law.ex (Law.cond _ _) f), ← Law.ex_congr _ preserved, Law.ex_comm]
  exact ((Law.ex_congr_support _ fun Q drawn => anyStart ((Law.mem_support_cond pos).1 drawn).2).trans (Law.ex_const _ _)).symm

/-- **Lemma 5.1.** -/
theorem averaging_over_subcodes : AveragingOverSubcodes := by
  intro F _ _ t a m φ invariant Φ
  let halves : Fin t ⊕ Fin t ≃ Fin (2 * t) := Fintype.equivOfCardEq (by simp [two_mul])
  let graph (Δ : Matrix (Fin t) (Fin t) F) : Matrix (Fin t) (Fin (2 * t)) F := (fromCols 1 Δ).submatrix id halves.symm
  have graph_rank (Δ) : (graph Δ).rank = card (Fin t) := (rank_submatrix _ (.refl _) halves.symm).trans
    (rank_eq_card_height_iff_exists_right_inverse.2 ⟨fromRows 1 0, by simp [fromCols_mul_fromRows]⟩)
  -- The change of variables to the standard form of the subcodes.
  let split (S : GL (Fin (2 * t)) F) (x : Matrix (Fin a) (Fin m) F × Matrix (Fin (2 * t)) (Fin m) F) :=
    ((S.val * x.2).submatrix (halves ∘ .inr) id, fromRows ((S.val * x.2).submatrix (halves ∘ .inl) id) x.1)
  have uniform (S) (f : Matrix (Fin t) (Fin m) F × Matrix (Fin t ⊕ Fin a) (Fin m) F → ℝ) : 𝔼 x, f (split S x) = 𝔼 x, f x := by
    refine mean_surjective (split S) (fun x y => ?_)
      (fun x => ⟨(x.2.toRows₂, S.inv * (fromRows x.2.toRows₁ x.1).submatrix halves.symm id), ?_⟩) f
    · simp only [split, Prod.snd_add, Matrix.mul_add, Prod.mk_add_mk, fromRows_add]
      rfl
    · simp only [split, ← Matrix.mul_assoc, S.val_inv, Matrix.one_mul]
      refine Prod.ext (Matrix.ext fun i j => by simp) (Matrix.ext ?_)
      rintro (i | i) j <;> simp
  let Ψ (x : Matrix (Fin t) (Fin m) F × Matrix (Fin t ⊕ Fin a) (Fin m) F) : ℝ :=
    𝔼 Δ : Matrix (Fin t) (Fin t) F, φ (x.2 + fromRows (1 : Matrix (Fin t) (Fin t) F) 0 * (Δ * x.1))
  have mixture : Φ = fun x => 𝔼 S, Ψ (split S x) := funext fun (A, B) => by
    rw [Law.ex_comm]
    refine Eq.symm ((Law.ex_congr _ fun Δ => ?_).trans (Law.ex_const _ _))
    have conditioned := mean_mul_uniform_unit (graph_rank Δ) fun Q => φ (fromRows (Q * B) A)
    rw [Fintype.card_fin] at conditioned
    refine Eq.trans (Law.ex_congr _ fun S => congrArg φ ?_) conditioned
    have product (W : Matrix (Fin (2 * t)) (Fin m) F) :
        graph Δ * W = W.submatrix (halves ∘ .inl) id + Δ * W.submatrix (halves ∘ .inr) id := by
      ext i j
      simp [graph, Matrix.mul_apply, ← halves.sum_comp, Matrix.one_apply]
    simp only [Matrix.mul_assoc, product, split, fromRows_mul, fromRows_add, Matrix.one_mul, Matrix.zero_mul, add_zero]
  rw [mixture]
  constructor
  · rw [Law.ex_comm]
    exact (Law.ex_congr _ fun S => (uniform S Ψ).trans (mean_standard_subcodes φ _)).trans (Law.ex_const _ _)
  · refine (variance_ex_le _ _ _).trans (Law.ex_le_const _ fun S => ?_)
    rw [Law.variance, uniform S Ψ, uniform S fun x => (Ψ x - 𝔼 x, Ψ x) ^ 2]
    exact (variance_standard_subcodes (V := Fin t) invariant (rank_fromRows_one 0)).trans_eq (by rw [Fintype.card_fin]; ring)

end SearchToDecision
