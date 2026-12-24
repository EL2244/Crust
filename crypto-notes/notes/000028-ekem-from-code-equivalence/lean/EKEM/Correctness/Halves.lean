import EKEM.Scheme.Laws
import Shared.Probability.Concentration.WithoutReplacement

/-! # Two random halves have no small quarter -/

noncomputable section
namespace EKEM
open Finset

theorem halves_nonempty : (powersetCard half (univ : Finset (Fin n))).Nonempty := powersetCard_nonempty.2 (by simp [n])

theorem uniformHalf_eq : uniformHalf = unifOn _ halves_nonempty := by
  have same : univ.filter (#· = half) = powersetCard half (univ : Finset (Fin n)) := by ext; simp [mem_powersetCard]
  rw [uniformHalf, unif_cond _ (same ▸ halves_nonempty)]
  simp only [same]

theorem mem_support_uniformHalf {A : Finset (Fin n)} : A ∈ uniformHalf.support ↔ #A = half := by
  simp [uniformHalf_eq, support_unifOn, mem_powersetCard]

/-- Each of the four quarters has at least 500 positions, against an average of 3157. -/
structure Balanced (J I : Finset (Fin n)) : Prop where
  card_left : #J = half
  card_right : #I = half
  inside : 500 ≤ #(I ∩ J)
  outside : 500 ≤ #(I ∩ Jᶜ)

theorem pr_small_overlap {A : Finset (Fin n)} (hA : #A = half) :
    (uniformHalf.pr fun I => #(I ∩ A) < 500) ≤ 1 / 2 ^ 1100 := by
  have : Nonempty (Fin n) := ⟨⟨0, by simp [n_eq]⟩⟩
  have tail := hoeffding_subset_lower halves_nonempty (· ∈ A) (ε := 2 / 5) (by norm_num)
  rw [← uniformHalf_eq, pr_unif_mem, hA, Fintype.card_fin] at tail
  have cast : (half : ℝ) = 6314 ∧ (n : ℝ) = 12628 := by rw [n_eq, half_eq]; norm_num
  rw [cast.1, cast.2] at tail
  refine (Law.pr_mono _ fun I small => ?_).trans (tail.trans ?_)
  · have : (#(I ∩ A) : ℝ) < 500 := by exact_mod_cast small
    rw [filter_mem_eq_inter]
    linarith
  · have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc _ ≤ Real.exp (-((1100 : ℕ) * 1)) := Real.exp_le_exp.2 (by norm_num)
      _ = 1 / Real.exp 1 ^ 1100 := by rw [Real.exp_neg, Real.exp_nat_mul, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (pow_pos two_pos _) (pow_le_pow_left₀ zero_le_two two _)

theorem pr_not_balanced {J : Finset (Fin n)} (hJ : #J = half) :
    (uniformHalf.pr fun I => ¬ Balanced J I) ≤ 2 * (1 / 2 ^ 1100) := by
  rw [two_mul]
  refine le_trans ?_ ((Law.pr_or_le _ _ _).trans
    (add_le_add (pr_small_overlap hJ) (pr_small_overlap (A := Jᶜ) (by simp [card_compl, hJ, n]))))
  refine Law.pr_mono_support _ fun I hI h => by_contra fun large => h ?_
  exact ⟨hJ, mem_support_uniformHalf.1 hI, not_lt.1 fun h => large (.inl h), not_lt.1 fun h => large (.inr h)⟩

end EKEM
