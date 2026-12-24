import Vrf.Vole.Count.Proof.Twig
import Vrf.Qrom.Proof.Counted.Closed
/-! # The figure 2^-134 -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom Real

theorem exp_small : exp (3 * (1 / 256)) ≤ 1 + 1 / 64 - 1 / 512 := by
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 3 * (1 / 256)) (by rw [abs_of_pos] <;> norm_num))).2
  norm_num at this ⊢; linarith
theorem uneven_small : uneven (2 ^ 128) (1 / 256) (64 : ℕ) (1 / 64) ≤ 1 / 2 ^ 250 := by
  have a : chernoff (1 / 256) (64 : ℕ) ≤ (1 / 2 ^ 128) ^ 3 := by
    rw [chernoff, rpow_natCast]
    calc _ ≤ 1 * (1 / 2 ^ 6 : ℝ) ^ 64 := by
          refine mul_le_mul (exp_le_one_iff.2 (by norm_num)) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) zero_le_one
          have := exp_one_lt_d9; push_cast; linarith
      _ = _ := by rw [one_mul, one_div, one_div, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  have b : exp (-(2 * (1 + 1 / 64 - exp (3 * (1 / 256))) ^ 2 * 2 ^ 128 / (9 * ((64 : ℕ) : ℝ) ^ 4))) ≤ (1 / 2) ^ 255 := by
    have e : exp (-1) ≤ 1 / 2 := by have := exp_neg_one_lt_d9; linarith
    refine le_trans (exp_le_exp.2 ?_) ((exp_nat_mul (-1) 255).le.trans (pow_le_pow_left₀ (exp_pos _).le e _))
    have : (1 / 512 : ℝ) ^ 2 ≤ (1 + 1 / 64 - exp (3 * (1 / 256))) ^ 2 := by gcongr; linarith [exp_small]
    push_cast
    rw [mul_neg_one, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
    linarith
  unfold uneven
  have : (2 : ℝ) ^ 128 * chernoff (1 / 256) (64 : ℕ) ≤ 2 ^ 128 * (1 / 2 ^ 128) ^ 3 := by gcongr
  refine (add_le_add this b).trans (by norm_num)

theorem lemma1 (hT : Twigs) : Lemma1 := by
  intro Ω α G Head Tail Pad Com _ _ _ _ _ dm ln z R τ tab put o see x f lo hH hC hτ hx win
  have M : (2 : ℝ) ^ 136 ≤ Fintype.card Com := by exact_mod_cast hC
  have t6 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  have e : ∀ i, (2 : ℝ) ^ G.n i * 2 ^ 128 = 2 ^ (G.n i + 1) * 2 ^ 127 := fun i => by ring
  have big : ∀ i, (2 : ℝ) ^ (G.n i + 1) ≤ 2 ^ 64 := fun i => pow_le_pow_right₀ (by norm_num) (hx i).1
  have τ32 : (G.τ : ℝ) ≤ 32 := by exact_mod_cast hτ
  have s := hT Ω α G Head Tail Pad Com dm ln z R τ tab put o see (fun i => 2 ^ (G.n i + 1) * 2 ^ 127 / Fintype.card Com) x 64
    (1 / 256) (2 ^ (-6 : ℤ)) f lo (by rw [hH, div_le_iff₀ (by linarith)]; linarith) (by norm_num)
    (by rw [t6]; linarith [exp_small]) fun i => ⟨by rw [hH, e], (hx i).2.1⟩
  have sh : saltShare G (2 ^ 128) (1 / 256) (fun i => 2 ^ (G.n i + 1) * 2 ^ 127 / Fintype.card Com) x (64 : ℕ) (1 / 64) ≤
      32 * (1 / 2 ^ 140 + 1 / 2 ^ 186) := by
    refine (Finset.sum_le_card_nsmul _ _ (1 / 2 ^ 140 + 1 / 2 ^ 186) fun i _ => ?_).trans (by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
    rw [mul_add]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left uneven_small (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (big i) (by positivity)).trans (by norm_num)))
    have := (le_div_iff₀ (by positivity)).1 (hx i).2.2
    rw [show (-268 : ℤ) = -128 + -140 by norm_num, zpow_add₀ two_ne_zero] at this
    calc _ = 2 ^ 128 * (_ * (2 * 2 ^ (G.n i + 1))) := by ring
      _ ≤ 2 ^ 128 * _ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by norm_num
  have tw : (∑ i, (2 : ℝ) ^ G.n i) ≤ 32 * 2 ^ 64 :=
    (Finset.sum_le_card_nsmul _ _ (2 ^ 64) fun i _ => pow_le_pow_right₀ (by norm_num) (hx i).1.le).trans (by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have s' : Serves (leanPlanting tab put x 64 (2 ^ (-6 : ℤ)) see) τ tab win (fun u => isLeaf u || isNode u)
      (2 ^ (-134 : ℤ)) (2 ^ (-134 : ℤ)) := by
    refine s.mono (max_le ?_ ?_) ?_ <;> rw [hH, t6]
    · exact sh.trans (by norm_num)
    · norm_num
    · refine (add_le_add sh (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right tw (by positivity)) (by positivity))).trans ?_
      norm_num
  have q : ∀ p j q d h, Counted Qrom.all o j q d h p → wins τ tab p win ≤ Core.work (j * q) d (h + (1 : ℕ)) * 2 ^ (-134 : ℤ) :=
    fun p j q d h c => s'.wins (by positivity) (by positivity) (fun u m => lo u (by simpa using m)) (by simp) c
  refine ⟨s', q, fun p h c => (q p 0 0 0 h ((closed _ _ _ p _ o).1 h c)).trans (le_of_eq ?_)⟩
  simp only [Core.work, Nat.cast_zero, mul_zero, sqrt_zero, add_zero, Nat.cast_one]
  rw [sq_sqrt (by positivity)]; norm_num [div_eq_mul_inv]
end Vrf.Vole.Count
