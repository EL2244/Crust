import Vrf.Vole.Count.Proof.Chernoff
import Vrf.Math.Info.Tails
/-! # Nearly all positions are even -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Finset Function Math.Info
open scoped ENNReal
variable {S C : Type} [Fintype S] [Fintype C] [Nonempty S] [Nonempty C]

omit [Fintype C] [Nonempty S] [Nonempty C] in
theorem mult_eq (h : S → C) (s) : mult h s = #{s' | h s' = h s} := by
  rw [mult, Nat.card_eq_fintype_card, Fintype.card_subtype]
/-- The sum of min(m, k)². -/
def cut (k : ℕ) (h : S → C) : ℝ := ∑ s, ((min (mult h s) k : ℕ) : ℝ) ^ 2
omit [Fintype C] [Nonempty S] [Nonempty C] in
/-- A new commitment at one seed raises the sum by 3k² at most. -/
theorem cut_update (k : ℕ) (h : S → C) (a : S) (c : C) : cut k (update h a c) - cut k h ≤ 3 * k ^ 2 := by
  let n := #{s | h s = c}
  have step (s) : min (mult (update h a c) s) k ^ 2 ≤ min (mult h s) k ^ 2 + (if s = a then k ^ 2 else 0) +
      if h s = c ∧ n < k then 2 * k else 0 := by
    by_cases e : s = a
    · rw [if_pos e]; have := Nat.pow_le_pow_left (min_le_right (mult (update h a c) s) k) 2; omega
    rw [if_neg e, add_zero, mult_eq, mult_eq, update_of_ne e]
    have sub : ({s' | update h a c s' = h s} : Finset S) ⊆ univ.filter (h · = h s) ∪ if h s = c then {a} else ∅ := fun s' m => by
      by_cases e' : s' = a
      · subst e'; simp_all
      · simp_all
    have le := (card_le_card sub).trans (card_union_le ..)
    by_cases hc : h s = c
    · rw [if_pos hc, card_singleton] at le
      have hn : #{s' | h s' = h s} = n := by rw [hc]
      rw [hn] at le ⊢
      by_cases hk : n < k
      · rw [if_pos ⟨hc, hk⟩, min_eq_left hk.le]
        have := Nat.pow_le_pow_left ((min_le_left _ k).trans le) 2
        nlinarith
      · rw [min_eq_right (not_lt.1 hk)]
        exact (Nat.pow_le_pow_left (min_le_right ..) 2).trans (Nat.le_add_right ..)
    · rw [if_neg hc, card_empty, add_zero] at le
      exact (Nat.pow_le_pow_left (min_le_min_right k le) 2).trans (Nat.le_add_right ..)
  have last : ∑ s, (if h s = c ∧ n < k then 2 * k else 0) ≤ 2 * k ^ 2 := by
    by_cases hk : n < k
    · simp only [hk, and_true, ← sum_filter, sum_const, smul_eq_mul]; nlinarith
    · simp [hk]
  have := (sum_le_sum fun s (_ : s ∈ univ) => step s).trans_eq (by rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)])
  rw [sub_le_iff_le_add, cut, cut]
  exact_mod_cast (by omega : ∑ s, min (mult (update h a c) s) k ^ 2 ≤ 3 * k ^ 2 + ∑ s, min (mult h s) k ^ 2)
theorem succ_sq_le (n : ℕ) : (n + 1) ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ 4]; nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]
omit [Nonempty S] in
theorem piW_unif (h : S → C) : piW (fun _ _ => (Fintype.card C : ℝ)⁻¹) h = (unif (S → C) h).toReal := by
  simp [piW, PMF.uniformOfFintype_apply]
theorem mean_cut (k : ℕ) {ρ : ℝ} (hρ : Fintype.card S / Fintype.card C ≤ ρ) :
    ex (fun _ _ => (Fintype.card C : ℝ)⁻¹) (cut (S := S) (C := C) k) ≤ Real.exp (3 * ρ) * Fintype.card S := by
  unfold cut
  rw [ex_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp (3 * ρ)) fun s _ => ?_).trans_eq (by simp [mul_comm])
  have := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (mgf_mult (y := 4) s (by norm_num) hρ)
  rw [mean, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by simp)] at this
  refine le_trans (sum_le_sum fun h _ => ?_) (this.trans_eq (by norm_num))
  rw [piW_unif, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have : min (mult h s) k ^ 2 ≤ 4 ^ (mult h s - 1) := (Nat.pow_le_pow_left (by omega) 2).trans (succ_sq_le _)
  beta_reduce; exact_mod_cast this
theorem evenMostly : EvenMostly := by
  intro S C _ _ _ _ k ρ t hρ hk ht
  have N : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have M : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hk0 : (0 : ℝ) < k := h0.trans hk
  have hy : 1 ≤ k / ρ := (one_le_div h0).2 hk.le
  let w : S → C → ℝ := fun _ _ => (Fintype.card C : ℝ)⁻¹
  let u := (1 + t - Real.exp (3 * ρ)) * Fintype.card S
  have split (h : S → C) (e : ¬ Even k t h) : (∃ s ∈ univ, ¬ ((mult h s - 1 : ℕ) : ℝ) < k) ∨ ex w (cut k) + u ≤ cut k h := by
    refine or_iff_not_imp_left.2 fun l => ?_
    have l : ∀ s, mult h s ≤ k := fun s => by
      have : mult h s - 1 < k := by exact_mod_cast not_not.1 fun n => l ⟨s, mem_univ _, n⟩
      omega
    have := not_le.1 fun n => e ⟨l, n⟩
    simp only [cut, min_eq_left (l _)]
    have := mean_cut (S := S) (C := C) k hρ
    simp only [u]; linarith
  refine (mean_ind_mono _ fun h _ => split h).trans ((mean_ind_or_le ..).trans ?_)
  rw [uneven, ENNReal.ofReal_add (mul_nonneg N.le (chernoff_eq h0 hk ▸ by positivity)) (Real.exp_pos _).le]
  refine add_le_add ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun s _ =>
    tail_le _ _ hy (mgf_mult s hy hρ)).trans_eq ?_)) ?_
  · rw [chernoff_eq h0 hk, ENNReal.ofReal_mul N.le]; simp
  · have := mcdiarmid (w := w) (f := cut k) (fun _ => isProb_unif) (cut_update k) (u := u) (v := 9 * k ^ 4 * Fintype.card S)
      (mul_nonneg (by linarith) N.le) (by positivity) (by simp; ring_nf; rfl)
    rw [mean_ind, ← ENNReal.ofReal_toReal (a := PMF.toOuterMeasure _ _) (mean_ind _ _ ▸ mean_ind_ne_top _ _), toOuterMeasure_toReal]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by congr 1; funext h; exact (piW_unif h).symm) (this.trans_eq ?_))
    congr 2; simp only [u]; field_simp
end Vrf.Vole.Count
