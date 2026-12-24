import PartitionRank.Main
import Shared.Probability.Fourier.CharacterSums

/-! # Partition rank is nearly additive (Corollary 8.1) -/

namespace PartitionRank

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : Type} [Field K] {m : ℕ}
  {V : Fin m → ι → Type} [∀ j i, AddCommGroup (V j i)] [∀ j i, Module K (V j i)]

/-- The summands are independent, so biases multiply and analytic ranks add. -/
theorem arank_directSum [Nontrivial ι] [Fintype K] [∀ j i, Fintype (V j i)] (T : ∀ j, MultilinearMap K (V j) K) :
    arank (directSum T) = ∑ j, arank (T j) := by
  obtain ⟨χ, hχ⟩ := exists_character K
  have product : (bias (directSum T) : ℂ) = ∏ j, (bias (T j) : ℂ) := by
    simp only [bias_eq_expect _ hχ]
    rw [Fintype.expect_equiv (Equiv.piComm fun i j => V j i) _ (fun y => ∏ j, χ (T j (y j)))
      fun x => by simp [directSum, Equiv.piComm, χ.map_sum_eq_prod]]
    simp [Fintype.expect_eq_sum_div_card, Fintype.prod_sum]
  rw [arank, show bias (directSum T) = ∏ j, bias (T j) from mod_cast product,
    Real.logb_prod _ _ fun j _ => (bias_pos (T j)).ne', ← Finset.sum_neg_distrib]
  rfl

theorem direct_sums : DirectSums := by
  intro k hk K _ _ m V _ _ _ T
  have := Fin.nontrivial_iff_two_le.2 hk
  refine le_trans ?_ (analytic_rank_le_partition_rank k hk K _ (directSum T))
  rw [div_le_iff₀' (constant_pos hk), arank_directSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => main k hk K _ (T j)

end PartitionRank
