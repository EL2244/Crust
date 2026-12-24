import RowLevels.LevelRowChecks
/-! Lemma L2 of notes/short-proofs/proof-codecs-split-merge.md: uniform points drawn group by group. -/
open Finset
open scoped Classical
namespace FoldedRowStep
open FoldTowerTests ClaimLayer ClaimLayer.LayerProofs

/-- Point i is uniform in group grp i, independently; group g gets q g points. -/
theorem grouped_points_bound {Gr Pt : Type} [Fintype Gr] [Fintype Pt] {t : ℕ} (grp : Fin t → Gr) (q : Gr → ℕ)
    (hq : ∀ g, q g = #{i | grp i = g}) (S : Finset (Gr × Pt)) :
    ClaimLayer.Pr (fun p : Fin t → Pt => ∀ i, (grp i, p i) ∈ S) ≤
      (#S / Fintype.card (Gr × Pt) : ℝ) ^ t * ∏ g, (Fintype.card Gr * q g / t : ℝ) ^ q g := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa [hq] using ClaimLayer.Pr_le_one _
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨a, ha⟩ : ∃ a : Gr → ℝ, ∀ g, ClaimLayer.Pr (fun x => (g, x) ∈ S) = a g := ⟨_, fun _ => rfl⟩
  have a0 : ∀ g, 0 ≤ a g := fun g => ha g ▸ ClaimLayer.Pr_nonneg _
  have q0 : ∀ i, (0 : ℝ) < q (grp i) := fun i => by
    rw [hq]; exact_mod_cast card_pos.2 ⟨i, by simp⟩
  have hG : (0 : ℝ) < Fintype.card Gr := by exact_mod_cast Fintype.card_pos_iff.2 ⟨grp ⟨0, ht⟩⟩
  have s1 : ∑ i, a (grp i) / q (grp i) ≤ #S / Fintype.card Pt := by
    rw [← sum_fiberwise' univ grp fun g => a g / q g]
    have e : (#S / Fintype.card Pt : ℝ) = ∑ g, a g := by
      simp only [← ha, ClaimLayer.Pr_eq_sum, ← sum_div]
      rw [← Fintype.sum_prod_type']
      simp
    rw [e]
    refine sum_le_sum fun g _ => ?_
    rw [sum_const, nsmul_eq_mul, ← hq, mul_div_left_comm]
    exact mul_le_of_le_one_right (a0 g) (div_self_le_one _)
  have n0 : ∀ i, 0 ≤ a (grp i) / q (grp i) := fun i => div_nonneg (a0 _) (q0 i).le
  have am := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin t => (t : ℝ)⁻¹) (fun i => a (grp i) / q (grp i))
    (fun _ _ => by positivity) (by simp [ht.ne']) fun i _ => n0 i
  rw [← mul_sum] at am
  have am2 := pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (n0 i) _)
    (am.trans (mul_le_mul_of_nonneg_left s1 (inv_nonneg.2 ht'.le))) t
  rw [← prod_pow, prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (n0 i) ht.ne'] at am2
  have e1 := ClaimLayer.Pr_pi (A := fun _ : Fin t => Pt) fun i x => (grp i, x) ∈ S
  simp only [ha] at e1
  have e2 : ∏ g, (Fintype.card Gr * q g / t : ℝ) ^ q g = ∏ i, (Fintype.card Gr * q (grp i) / t : ℝ) := by
    rw [← prod_fiberwise' univ grp fun g => (Fintype.card Gr * q g / t : ℝ)]
    exact prod_congr rfl fun g _ => by rw [prod_const, ← hq]
  have e3 : ∏ i, a (grp i) = (∏ i, a (grp i) / q (grp i)) * (t / Fintype.card Gr) ^ t *
      ∏ i, (Fintype.card Gr * q (grp i) / t : ℝ) := by
    rw [← Fin.prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by have := q0 i; field_simp
  refine le_trans (b := ∏ i, a (grp i)) (le_of_eq (by convert e1)) ?_
  rw [e2, e3]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right am2 (by positivity)).trans_eq ?_)
    (prod_nonneg fun i _ => by positivity)
  rw [← mul_pow, Fintype.card_prod, Nat.cast_mul, ← div_div, div_right_comm]
  exact congrArg (· ^ t) (by field_simp)

end FoldedRowStep
#print axioms FoldedRowStep.grouped_points_bound
