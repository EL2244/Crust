import PartitionRank.Examples.Peeling
import Shared.Probability.Part

/-! # Forms whose two ranks can be computed: bilinear forms, and the product of `k` bits -/

namespace PartitionRank

open Function Finset Matrix

theorem bilinear_ranks : BilinearRanks := by
  intro K _ _ n M T hT
  have argument (i) := IsMultilinearIn.argument (K := K) (V := fun i => Fin (n i) → K) i
  have sum : IsSumOfProducts T M.rank := funext hT ▸ isSumOfProducts_pairing M (argument 0) (argument 1) (by decide)
  have kernel : bias T = (unif _).pr (· ∈ LinearMap.ker M.mulVecLin) := by
    rw [bias_eq_pr T 0, ← pr_unif_comp (law_apply (K := fun i => Fin (n i) → K) 1)]
    exact Law.pr_congr _ fun x => ⟨fun h => funext fun a => by simpa [hT] using h (Pi.single a 1),
      fun (h : M *ᵥ x 1 = 0) v => by simp [hT, h]⟩
  have analytic : arank T = M.rank := by
    rw [arank, kernel, pr_unif', Real.logb_div (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne'), logb_card K,
      logb_card K, Module.finrank_pi, ← rank_add_finrank_ker M]
    simp
  exact ⟨sum.prank_le.antisymm (Nat.cast_le.1 (analytic ▸ sum.shortest.arank_le)), analytic⟩

theorem constant_is_exponential : ConstantIsExponential := by
  intro k hk
  let T := MultilinearMap.mkPiAlgebra (ZMod 2) (Fin k) (ZMod 2)
  have := Fin.nontrivial_iff_two_le.2 hk
  have partition : prank T = 1 := by
    obtain ⟨i, j, ne⟩ := exists_pair_ne (Fin k)
    have product : IsProduct T := by
      refine ⟨{j}, .mkPiAlgebra .., .mkPiAlgebra .., singleton_nonempty j, ⟨i, by simpa⟩, fun x => ?_⟩
      simp only [T, MultilinearMap.mkPiAlgebra_apply, Finset.restrict, prod_coe_sort _ x, prod_mul_prod_compl]
    have sum : IsSumOfProducts T 1 := ⟨fun _ => T, fun _ => product, by simp⟩
    refine sum.prank_le.antisymm (Nat.pos_of_ne_zero fun zero => ?_)
    obtain ⟨P, -, eq⟩ := zero ▸ sum.shortest
    simpa [T] using eq 1
  have rare : (unif _).pr (T · = 1) = 1 / 2 ^ k := by
    have bit : ∀ b : ZMod 2, b = 1 ↔ b ≠ 0 := by decide
    rw [Law.pr_congr _ (F := (· = 1)) fun x => by simp [T, funext_iff, bit, prod_eq_zero_iff], pr_unif_eq]
    simp
  have biased : bias T = 1 - 2 / 2 ^ k := by
    have bit : ∀ b : ZMod 2, b = 0 ↔ ¬b = 1 := by decide
    rw [bias, dens_eq_pr_unif, dens_eq_pr_unif]
    simp only [bit, Law.pr_not, rare]
    ring
  have analytic : arank T ≤ 4 / 2 ^ k := by
    have weight : (4 / 2 ^ k : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (le_of_eq_of_le (by norm_num) (pow_le_pow_right₀ one_le_two hk))
    have chord := strictConcaveOn_log_Ioi.concaveOn.2 (x := 2⁻¹) (y := 1) (by simp) (by simp) (by positivity)
      (sub_nonneg.2 weight) (add_sub_cancel ..)
    have mixture : (4 / 2 ^ k : ℝ) • (2⁻¹ : ℝ) + (1 - 4 / 2 ^ k : ℝ) • 1 = bias T := by
      simp only [biased, smul_eq_mul]; ring
    rw [mixture] at chord
    rw [arank, ZMod.card, Real.logb, ← neg_div, Nat.cast_ofNat, div_le_iff₀ (Real.log_pos one_lt_two)]
    simp only [Real.log_inv, Real.log_one, smul_eq_mul] at chord
    linarith
  refine ⟨T, fun _ => rfl, partition, biased, analytic, fun C hC => ?_⟩
  rw [partition, Nat.cast_one] at hC
  have nonneg : 0 ≤ arank T := neg_nonneg.2 <|
    Real.logb_nonpos (one_lt_card _) (bias_pos T).le (biased ▸ sub_le_self _ (by positivity))
  have := hC.trans (mul_le_mul_of_nonneg_left analytic (pos_of_mul_pos_left (one_pos.trans_le hC) nonneg).le)
  rw [← mul_div_assoc, one_le_div (by positivity)] at this
  linarith

end PartitionRank
