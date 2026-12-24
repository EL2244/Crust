import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank
import Shared.Probability.Triangular

/-!
# Random linear forms on a hidden subspace

A few uniform linear forms very likely take all tuples of values on a subspace of large dimension. This takes the place of the random
change of basis in Lemma 9.4.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Module

variable {k I J Ω : Type} [Field k] [Fintype I] [Fintype J]

/-- On the subspace `W`, the linear forms `t j` take every tuple of values. -/
def TakeAllValues (t : J → I → k) (W : Submodule k (I → k)) : Prop := ∀ b : J → k, ∃ y ∈ W, ∀ j, t j ⬝ᵥ y = b j

theorem exists_dotProduct_eq {A : J → I → k} (h : LinearIndependent k A) (b : J → k) : ∃ y, ∀ j, A j ⬝ᵥ y = b j :=
  (Matrix.rank_eq_card_height_iff_surjective.1 (LinearIndependent.rank_matrix (M := .of A) h) b).imp fun _ => congrFun

/-- Extending the field does not lower the dimension of a subspace. -/
theorem finrank_le_finrank_extension (K : Type) [Field K] [Algebra k K] (V : Submodule k (I → k)) :
    finrank k V ≤ finrank K (Submodule.span K ((fun y i => algebraMap k K (y i)) '' (V : Set (I → k)))) := by
  obtain ⟨b, independent, spans⟩ := V.exists_linearIndependent_span_eq rfl
  have still : LinearIndependent K fun j i => algebraMap k K (b j i) := linearIndependent_algebraMap_comp_iff.2 independent
  rw [← Fintype.card_fin (finrank k V), ← finrank_span_eq_card still]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨b j, spans.le (Submodule.subset_span ⟨j, rfl⟩), rfl⟩

variable [Fintype k] {n : ℕ}

/-- With `n` dimensions to spare, uniform forms fail with probability at most `2⁻ⁿ`. -/
theorem pr_not_takeAllValues (W : Submodule k (I → k)) (large : Fintype.card J + n ≤ finrank k W) :
    ((unif (J → I → k)).pr fun t => ¬TakeAllValues t W) ≤ 1 / 2 ^ n := by
  obtain ⟨U, le, dim⟩ := W.exists_le_finrank_eq large
  obtain ⟨b, independent, spans⟩ := U.exists_linearIndependent_span_eq dim
  have one : (law fun (t : I → k) i => b i ⬝ᵥ t) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun (t : I → k) i => b i ⬝ᵥ t) fun _ _ => funext fun _ => dotProduct_add ..)
      fun c => (exists_dotProduct_eq independent c).imp fun _ h => funext h
  have two : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.one_lt_card (α := k)
  calc _ ≤ (unif (J → I → k)).pr fun t => ¬LinearIndependent k fun j i => b i ⬝ᵥ t j := by
        refine Law.pr_mono _ fun t => mt fun h c => ?_
        obtain ⟨z, hz⟩ := exists_dotProduct_eq h c
        refine ⟨∑ i, z i • b i, W.sum_mem fun i _ => W.smul_mem _ (le (spans.le (Submodule.subset_span ⟨i, rfl⟩))), fun j => ?_⟩
        simp only [← hz, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    _ = (unif (J → Fin (Fintype.card J + n) → k)).pr fun A => ¬LinearIndependent k A :=
        pr_unif_comp (law_pi_unif fun _ : J => one) fun A => ¬LinearIndependent k A
    _ ≤ _ := pr_not_linearIndependent_le
    _ = 1 / (Fintype.card k : ℝ) ^ n := by
        rw [show finrank k (Fin (Fintype.card J + n) → k) = Fintype.card J + n by simp, pow_add, ← div_div,
          div_self (pow_ne_zero _ (by linarith))]
    _ ≤ _ := by gcongr

/-- So some fixed forms serve for almost all values of a random subspace. -/
theorem exists_takeAllValues (J : Type) [Fintype J] (μ : Law Ω) (W : Ω → Submodule k (I → k))
    (large : ∀ ω ∈ μ.support, Fintype.card J + n ≤ finrank k (W ω)) :
    ∃ t : J → I → k, (μ.pr fun ω => ¬TakeAllValues t (W ω)) ≤ 1 / 2 ^ n := by
  obtain ⟨t, ht⟩ := (unif (J → I → k)).exists_le_ex fun t => μ.pr fun ω => ¬TakeAllValues t (W ω)
  exact ⟨t, ht.trans ((Law.ex_comm _ _ _).trans_le (μ.ex_le_const_support fun ω h => pr_not_takeAllValues _ (large ω h)))⟩

end MinRankToLPN.Pads
