import Vrf.Math.Streams.Swap
/-! # Few successes among many independent tries -/
noncomputable section
namespace Vrf.Streams
open Classical Common Finset Function
open scoped ENNReal
variable {α : Type}

theorem mean_each_prod {N : ℕ} (p : PMF α) (f : α → ℝ≥0∞) : mean (each N fun _ => p) (fun y => ∏ j, f (y j)) = mean p f ^ N := by
  unfold mean
  simp only [each_apply, ← prod_mul_distrib]
  rw [Subgaussian.tsum_pi fun (_ : Fin N) a => p a * f a, prod_const, card_univ, Fintype.card_fin]
theorem one_add_pow_le {r : ℝ} (h0 : 0 ≤ r) {N m : ℕ} (h : 3 / 2 * r * N ≤ m) : (1 + r) ^ N ≤ 2 ^ m := by
  have l := Real.log_two_gt_d9
  have hN : 0 ≤ r * N := by positivity
  calc (1 + r) ^ N ≤ Real.exp r ^ N := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) _
    _ = Real.exp (N * r) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (m * Real.log 2) := Real.exp_le_exp.2 (by nlinarith)
    _ = 2 ^ m := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
/-- If each of `N` tries fails with chance at most `r`, fewer than `n` succeed with chance at most 2^-(N + 1 - n - 3rN/2). -/
theorem fewer (p : PMF α) (ok : α → Prop) {r : ℝ} (h0 : 0 ≤ r) (hr : p.toOuterMeasure {a | ¬ ok a} ≤ .ofReal r) {N n t : ℕ}
    (h : t + n + 3 / 2 * r * N ≤ N + 1) : (each N fun _ => p).toOuterMeasure {y | #{j | ok (y j)} < n} ≤ 2⁻¹ ^ t := by
  have hN : 0 ≤ 3 / 2 * r * N := by positivity
  obtain ⟨m, hm⟩ : ∃ m, t + n + m = N + 1 := ⟨N + 1 - (t + n), by
    have : t + n ≤ N + 1 := by exact_mod_cast (show (t + n : ℝ) ≤ N + 1 by linarith)
    omega⟩
  have hm' : 3 / 2 * r * N ≤ m := by
    have : (t + n + m : ℝ) = N + 1 := by exact_mod_cast hm
    linarith
  let f : α → ℝ≥0∞ := fun a => ind (¬ ok a) + 1
  have k := markov (each N fun _ => p) (fun y => ∏ j, f (y j)) (2 ^ (t + m))
  have b : mean p f ^ N ≤ 2 ^ m := by
    rw [mean_add_const, mean_ind]
    calc _ ≤ (ENNReal.ofReal (1 + r)) ^ N := by
          gcongr; rw [ENNReal.ofReal_add one_pos.le h0, ENNReal.ofReal_one, add_comm]; gcongr
      _ ≤ .ofReal (2 ^ m) := by rw [← ENNReal.ofReal_pow (by positivity)]; exact ENNReal.ofReal_le_ofReal (one_add_pow_le h0 hm')
      _ = 2 ^ m := by rw [ENNReal.ofReal_pow two_pos.le]; norm_num
  rw [mean_each_prod, mean_ind] at k
  have s : {y : Fin N → α | #{j | ok (y j)} < n} ⊆ {y | 2 ^ (t + m) ≤ ∏ j, f (y j)} := fun y hy => by
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun j => ok (y j)
    rw [card_univ, Fintype.card_fin] at c
    have e : ∏ j, f (y j) = 2 ^ #{j | ¬ ok (y j)} := by
      rw [← prod_const, prod_filter]
      refine prod_congr rfl fun j _ => ?_
      by_cases o : ok (y j) <;> simp [f, ind, o, one_add_one_eq_two]
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [e]; exact pow_le_pow_right₀ one_le_two (by omega)
  refine (MeasureTheory.measure_mono s).trans ((ENNReal.mul_le_mul_iff_right (a := 2 ^ (t + m)) (by simp) (by simp)).1 ?_)
  refine (k.trans b).trans_eq ?_
  rw [pow_add, mul_right_comm, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
theorem few (p : PMF α) (ok : α → Prop) {r : ℝ} (h0 : 0 ≤ r) (hr : p.toOuterMeasure {a | ¬ ok a} ≤ .ofReal r) {N n t : ℕ}
    (h : t + n + 2 * r * N ≤ N + 1) : (each N fun _ => p).toOuterMeasure {y | #{j | ok (y j)} < n} ≤ 2⁻¹ ^ t :=
  fewer p ok h0 hr (by linarith [show 0 ≤ r * N by positivity])
/-- The remainder of a uniform number modulo a divisor of its range is uniform. -/
theorem unif_mod {N c K : ℕ} [NeZero N] [NeZero K] (h : N = c * K) :
    (unif (Fin N)).map (fun u => u.val % K) = (unif (Fin K)).map Fin.val := by
  subst h
  haveI : NeZero c := ⟨left_ne_zero_of_mul (NeZero.ne (c * K))⟩
  rw [← both_snd (unif (Fin c)) (unif (Fin K)), both_unif, ← unif_map_equiv (finProdFinEquiv (m := c) (n := K)).symm,
    PMF.map_comp, PMF.map_comp]
  rfl
theorem unif_ge (K M : ℕ) [NeZero K] : ((unif (Fin K)).map Fin.val).toOuterMeasure {u | ¬ u < M} ≤ .ofReal ((K - M : ℕ) / K) := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast NeZero.pos K), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  gcongr
  rw [Fintype.card_subtype, ← Nat.card_Ico]
  exact card_le_card_of_injOn Fin.val (fun u hu => by simpa using hu) Fin.val_injective.injOn
end Vrf.Streams
