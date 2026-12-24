import Lueck.Graphs.Periodic
import Lueck.Nullity.Basic
import Shared.LinearAlgebra.RankBlocks

/-!
# The graphs of a matrix over a group algebra, for Corollary 6.2

Each equation is joined to the unknowns that occur in it. The rank of the adjacency matrix is twice the rank of the
system.
-/

noncomputable section

open Filter Topology Fintype

namespace Lueck

variable {Γ I J : Type} [Group Γ]

section

variable {k : Type} [Field k] (M : Matrix I J (MonoidAlgebra k Γ))

open Classical in
/-- The bipartite graph of equations and unknowns. -/
def incidence : LabelledGraph (I ⊕ J) Γ where
  labels
    | .inl i, .inr j => (M i j).coeff.support
    | .inr j, .inl i => (M i j).coeff.support.image (·⁻¹)
    | _, _ => ∅
  symm := by rintro (i | j) (i' | j') γ <;> simp [inv_eq_iff_eq_inv]
  loopless := by rintro (i | j) <;> rfl

variable [Fintype I] [Fintype J]

/-- A symmetric matrix that joins equations to unknowns as `M` does at `N` has twice its rank. -/
theorem rank_div_card (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] [Fintype ((I ⊕ J) × Γ ⧸ N)]
    (B : Matrix ((I ⊕ J) × Γ ⧸ N) ((I ⊕ J) × Γ ⧸ N) k) (symm : ∀ v w, B v w = B w v)
    (equations : ∀ i i' g g', B (.inl i, g) (.inl i', g') = 0) (unknowns : ∀ j j' g g', B (.inr j, g) (.inr j', g') = 0)
    (entry : ∀ i j g g', B (.inl i, g) (.inr j, g') = matrixAt M N (i, g) (j, g')) :
    (B.rank : ℝ) / Nat.card ((I ⊕ J) × Γ ⧸ N) = 2 * (card J - normalizedNullity M N) / (card I + card J) := by
  classical
  let _ := Fintype.ofFinite (Γ ⧸ N)
  let sides := (Equiv.sumProdDistrib I J (Γ ⧸ N)).symm
  have blocks : B.submatrix sides ((Equiv.sumComm _ _).trans sides) =
      .fromBlocks (matrixAt M N) 0 0 (matrixAt M N).transpose := by
    ext (⟨i, g⟩ | ⟨j, g'⟩) (⟨j, g'⟩ | ⟨i, g⟩)
    exacts [entry i j g g', equations .., unknowns .., (symm _ _).trans (entry i j g g')]
  have rank : B.rank = 2 * (matrixAt M N).rank := by
    have := congrArg Matrix.rank blocks
    rwa [Matrix.rank_submatrix, Matrix.rank_fromBlocks_zero_zero, Matrix.rank_transpose, ← two_mul] at this
  have vertices : Nat.card ((I ⊕ J) × Γ ⧸ N) = (card I + card J) * N.index :=
    (Nat.card_prod _ _).trans (by rw [Nat.card_eq_fintype_card, card_sum]; rfl)
  have count : ((matrixAt M N).rank : ℝ) = (card J - normalizedNullity M N) * N.index := by
    rw [sub_mul, normalizedNullity, div_mul_cancel₀ _ (index_cast_pos N).ne', eq_sub_iff_add_eq]
    exact_mod_cast rank_add_nullity M N
  rw [rank, vertices]
  push_cast
  rw [count, ← mul_assoc, mul_div_mul_right _ _ (index_cast_pos N).ne']

end

variable [Fintype I] [Fintype J] (M : Matrix I J (MonoidAlgebra (ZMod 2) Γ)) (c : ResidualChain Γ)

open Classical in
/-- Far enough along a chain, no two terms of an entry cancel. -/
theorem eventually_matrixAt_eq : ∀ᶠ n in atTop, ∀ i j g g',
    matrixAt M (c.term n) (i, g) (j, g') = if ∃ γ ∈ (M i j).coeff.support, g * (γ : Γ) = g' then 1 else 0 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  filter_upwards [(M i j).coeff.support.eventually_all.2 fun γ _ => (M i j).coeff.support.eventually_all.2 fun γ' _ =>
    c.eventually_eq_one (γ⁻¹ * γ')] with n apart g g'
  simp only [matrixAt, Matrix.of_apply, pair, Finsupp.sum]
  split_ifs with h
  · obtain ⟨γ, hγ, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem γ hγ, ite_eq_left rfl, mul_one]
    · exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (Finsupp.mem_support_iff.1 hγ)
    · exact fun γ' hγ' ne => mul_eq_zero_of_right _ (ite_eq_right fun e =>
        ne (inv_mul_eq_one.1 (apart γ' hγ' γ hγ (QuotientGroup.eq.1 (mul_left_cancel e)))))
  · exact Finset.sum_eq_zero fun γ hγ => mul_eq_zero_of_right _ (ite_eq_right fun e => h ⟨γ, hγ, e⟩)

variable {M c} [Nonempty J]

/-- If an `a × b` matrix has normalized nullity `κ`, its graph has normalized rank `2 (b - κ) / (a + b)`. -/
theorem HasLimit.tendsto_normalizedRank {κ : ℝ} (h : HasLimit M c κ) :
    Tendsto (fun n => ((incidence M).finiteCover (c.term n)).normalizedRank) atTop
      (𝓝 (2 * (card J - κ) / (card I + card J))) := by
  classical
  refine (((tendsto_const_nhds.sub h).const_mul 2).div_const _).congr' ?_
  filter_upwards [eventually_matrixAt_eq M c] with n entries
  let _ : Fintype ((I ⊕ J) × Γ ⧸ c.term n) := ((incidence M).finiteCover (c.term n)).fintype
  let G := (incidence M).cover (QuotientGroup.mk' (c.term n))
  refine (rank_div_card M (c.term n) (G.adjMatrix (ZMod 2)) (fun _ _ => if_congr (G.adj_comm _ _) rfl rfl)
    (fun _ _ _ _ => ite_eq_right fun ⟨_, h, _⟩ => Finset.notMem_empty _ h)
    (fun _ _ _ _ => ite_eq_right fun ⟨_, h, _⟩ => Finset.notMem_empty _ h) fun i j g g' => ?_).symm
  rw [entries]
  split_ifs with h
  exacts [ite_eq_left h, ite_eq_right h]

end Lueck
