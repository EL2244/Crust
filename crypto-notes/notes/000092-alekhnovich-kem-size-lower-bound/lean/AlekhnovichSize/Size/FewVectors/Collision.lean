import AlekhnovichSize.Size.Noise
import AlekhnovichSize.Size.FewVectors.Bias
import AlekhnovichSize.Size.FewVectors.Overlap
import Shared.Probability.Concentration.Jensen
import Shared.LinearAlgebra.Logb

/-!
# Short vectors make the table useless

This is the first half of Lemma A.9. If two error vectors meet in `θ` positions on average, then the noise is so close to uniform
that each shared bit carries only `O(e^(-θ/16))` bits of the key.

The paper bounds the entropy of a column by its collision probability. Here the collision probability is used directly.
-/

noncomputable section
namespace AlekhnovichSize.FewVectors
open Complexity Cryptography Finset Real Cube Matrix

/-- The sum of two independent vectors of weight `t ≤ n/4` is seldom lighter than either. -/
theorem pr_light_sum_le {n t : ℕ} (pos : 0 < n) (ht : 4 * t ≤ n) {f : Str n} (hf : hammingNorm f = t) :
    ((fixedWeight n t).pr fun f' => hammingNorm (f' + f) < t) ≤ exp (-(t / 4 / 3)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast pos
  have rate : (t / n : ℝ) ≤ 1 / 4 := (div_le_iff₀ n0).2 (by linarith [show (4 * t : ℝ) ≤ n by exact_mod_cast ht])
  refine le_trans (Law.pr_mono_support _ fun f' hf' light => ?_)
    ((subPoisson_hits pos (by omega) (ones f)).twice ?_ (by positivity))
  · have count : hammingNorm (f' + f) + 2 * hits (ones f) f' = hammingNorm f' + hammingNorm f := by
      simp only [hits, ones, filter_filter, hammingNorm_eq_sum, card_filter, mul_sum, ← sum_add_distrib, Pi.add_apply]
      refine sum_congr rfl fun ν _ => ?_
      exact (by decide : ∀ a b : F2, ((if b + a = 0 then 0 else 1) + 2 * if a = 1 ∧ b = 1 then 1 else 0) =
        (if b = 0 then 0 else 1) + if a = 0 then 0 else 1) (f ν) (f' ν)
    have := (mem_support_fixedWeight (by omega)).1 hf'
    linarith [show (t : ℝ) ≤ 2 * hits (ones f) f' by exact_mod_cast show t ≤ 2 * hits (ones f) f' by omega]
  · rw [card_ones, hf]
    linarith [mul_le_mul_of_nonneg_left rate t.cast_nonneg]

variable {P : Exchange}

/-- The collision probability of a column of the noise, relative to that of a uniform column. -/
def excess (P : Exchange) (e : Fin P.ℓA → Str P.n) : ℝ := 2 ^ P.ℓA * (P.column e).collision

theorem one_le_excess (e : Fin P.ℓA → Str P.n) : 1 ≤ excess P e := by
  have := single_le_sum (f := fun y => (P.column e).bias y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  simpa [Law.sum_bias_sq, excess] using this

/-- The columns of `f` and `f'` collide if every vector of the recipient's is orthogonal to `f + f'`. -/
theorem ex_excess (P : Exchange) : P.recipientErrors.ex (excess P) =
    (fixedWeight P.n P.tB).ex fun f => (fixedWeight P.n P.tB).ex fun f' => (1 + (fixedWeight P.n P.tA).bias (f' + f)) ^ P.ℓA := by
  have collide (e) : excess P e = (fixedWeight P.n P.tB).ex fun f => (fixedWeight P.n P.tB).ex fun f' =>
      ∏ i, (1 + bitSign ((f' + f) ⬝ᵥ e i)) := by
    have factor (a b : F2) : 1 + bitSign (a + b) = 2 * if a = b then 1 else 0 := by
      rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> rw [bitSign_add] <;> norm_num
    simp only [excess, Law.collision, Exchange.column, Law.ex_map, Law.mass_map, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun f => Law.ex_congr _ fun f' => ?_
    simp only [dotProduct_comm _ (e _), dotProduct_add, factor, prod_mul_distrib, prod_boole]
    simp [funext_iff]
  rw [funext collide, Law.ex_comm]
  refine Law.ex_congr _ fun f => (Law.ex_comm ..).trans (Law.ex_congr _ fun f' => ?_)
  refine (Law.ex_pi_prod _ fun _ x => 1 + bitSign ((f' + f) ⬝ᵥ x)).trans ?_
  simp only [Law.ex_add, Law.ex_const, prod_const, card_univ, Fintype.card_fin, Law.bias]

theorem ex_excess_le (h : P.Admissible) (few : 48 * P.ℓA ≤ P.tB) :
    P.recipientErrors.ex (excess P) ≤ exp (2 * P.ℓA * exp (-(P.overlap / 16))) := by
  obtain ⟨⟨ℓ0, -, t0, -⟩, ⟨hA, hB⟩, -⟩ := h
  have n0 : (0 : ℝ) < P.n := by exact_mod_cast show 0 < P.n by omega
  have x0 := exp_pos (-(P.overlap / 16))
  have rare : exp P.ℓA * exp (-(P.tB / 4 / 3)) ≤ exp (-(P.overlap / 16)) := by
    have : P.overlap ≤ P.tB := (div_le_iff₀ n0).2 (by rw [mul_comm]; gcongr; omega)
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith [show (48 * P.ℓA : ℝ) ≤ P.tB by exact_mod_cast few])
  have term (q : Str P.n) (hq : 2 * hammingNorm q ≤ P.n) : (1 + (fixedWeight P.n P.tA).bias q) ^ P.ℓA ≤
      exp (P.ℓA * exp (-(P.overlap / 16))) + exp P.ℓA * if hammingNorm q < P.tB then 1 else 0 := by
    have bounded := abs_le.1 ((fixedWeight P.n P.tA).abs_bias_le_one q)
    refine (one_add_pow_le_exp_mul bounded.1 _).trans ?_
    split_ifs with light
    · exact le_add_of_nonneg_of_le (exp_pos _).le
        (by simpa using mul_le_of_le_one_right P.ℓA.cast_nonneg bounded.2)
    · rw [mul_zero, add_zero]
      gcongr
      refine (le_abs_self _).trans ((abs_bias_fixedWeight_le (by omega) hq).trans ?_)
      rw [Exchange.overlap, div_div, mul_comm (16 : ℝ)]
      gcongr
      omega
  rw [ex_excess]
  refine Law.ex_le_const_support _ fun f hf => ?_
  rw [mem_support_fixedWeight (by omega)] at hf
  refine (Law.ex_mono_support _ fun f' hf' => term _ ?_).trans ?_
  · have := (mem_support_fixedWeight (by omega)).1 hf'
    have := hammingNorm_add_le f' f
    omega
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, mul_assoc 2, two_mul, exp_add]
  have light := (mul_le_mul_of_nonneg_left (pr_light_sum_le (by omega) hB hf) (exp_pos P.ℓA).le).trans rare
  generalize exp (-(P.overlap / 16)) = x at *
  have : x ≤ P.ℓA * x := le_mul_of_one_le_left x0.le (by exact_mod_cast ℓ0)
  nlinarith [add_one_le_exp (P.ℓA * x), sq_nonneg (exp (P.ℓA * x) - 1)]

/-- A small set of tables is unlikely unless the columns collide much more often than uniform ones. -/
theorem pr_mem_le_excess (e : Fin P.ℓA → Str P.n) {s : ℝ} (hs : 12 ≤ s) {S : Finset P.Table}
    (small : (#S : ℝ) ≤ 2 ^ (P.ℓA * P.ℓB - s)) :
    ((P.column e).iid (Fin P.ℓB)).pr (· ∈ S) ≤ 1 / 8 + 4 * P.ℓB / s * log (excess P e) := by
  have one := one_le_excess e
  have log0 := log_nonneg one
  have s0 : 0 < s := by linarith
  have collision : ∑ Z, ((P.column e).iid (Fin P.ℓB)).mass Z ^ 2 = (P.column e).collision ^ P.ℓB := by
    simp only [sq, ← Law.ex_eq_sum_mass]
    rw [funext (Law.mass_pi _), Law.ex_pi_prod]
    simp [Law.collision]
  generalize (P.column e).iid (Fin P.ℓB) = μ at *
  have cauchy : μ.pr (· ∈ S) ^ 2 ≤ excess P e ^ P.ℓB / 2 ^ s := calc
    _ ≤ #S * ∑ Z ∈ S, μ.mass Z ^ 2 := μ.pr_mem S ▸ sq_sum_le_card_mul_sum_sq
    _ ≤ 2 ^ (P.ℓA * P.ℓB - s) * ∑ Z, μ.mass Z ^ 2 := mul_le_mul small
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by rw [collision, rpow_sub two_pos, ← Nat.cast_mul, rpow_natCast, excess]; ring
  rcases le_total (μ.pr (· ∈ S)) (1 / 8) with unlikely | likely
  · exact le_add_of_le_of_nonneg unlikely (by positivity)
  have logs := log_le_log (x := (2 ^ 6)⁻¹) (by norm_num) (le_trans (by nlinarith) cauchy)
  rw [log_div (by positivity) (by positivity), log_inv, log_pow, log_pow, log_rpow two_pos] at logs
  refine le_add_of_nonneg_of_le (by norm_num) ((μ.pr_le_one _).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  push_cast at logs
  nlinarith [half_lt_log_two]

/-- It is rare for some column of the noise to have a tiny probability. -/
theorem pr_unlikely_column_le (e : Fin P.ℓA → Str P.n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((P.column e).iid (Fin P.ℓB)).pr fun Z => ∃ j, (P.column e).mass (Z j) < ρ) ≤ P.ℓB * (2 ^ P.ℓA * ρ) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 2 ^ P.ℓA * ρ) fun j => ?_).trans_eq (by simp)
  rw [Law.pr_pi_apply (fun _ => P.column e) j fun ξ => (P.column e).mass ξ < ρ, Law.pr_eq_sum, sum_filter]
  exact (sum_le_sum (g := fun _ => ρ) fun ξ _ => by split_ifs <;> linarith).trans_eq (by simp)

/-- If the noise can be corrected with constant probability, the table carries at most `O(e^(-θ/16))` bits in each entry. -/
theorem bits_le_of_correctable {s ρ δ : ℝ} (h : P.Admissible) (correct : P.Correctable s ρ δ) (few : 48 * P.ℓA ≤ P.tB)
    (hs : 12 ≤ s) (hδ : δ ≤ 2 / 3) (hρ : 0 ≤ ρ) (rare : P.ℓB * (2 ^ P.ℓA * ρ) ≤ 1 / 12) :
    s ≤ 64 * (P.ℓA * P.ℓB) * exp (-(P.overlap / 16)) := by
  obtain ⟨S, small, fails⟩ := correct
  have s0 : 0 < s := by linarith
  have jensen : (P.recipientErrors.ex fun e => log (excess P e)) ≤ 2 * P.ℓA * exp (-(P.overlap / 16)) :=
    have pos (e) : 0 < excess P e := one_pos.trans_le (one_le_excess e)
    (Law.jensen_log _ fun e _ => pos e).trans ((log_le_iff_le_exp (Law.ex_pos _ pos)).2 (ex_excess_le h few))
  have each (e) : 19 / 24 - 4 * P.ℓB / s * log (excess P e) ≤
      ((P.column e).iid (Fin P.ℓB)).pr fun Z => Z ∉ S e ∧ ∀ j, ρ ≤ (P.column e).mass (Z j) := by
    have := ((P.column e).iid (Fin P.ℓB)).le_pr_and (¬· ∈ S e) fun Z => ¬∃ j, (P.column e).mass (Z j) < ρ
    rw [Law.pr_not, Law.pr_not] at this
    simp only [not_exists, not_lt] at this
    linarith [pr_mem_le_excess e hs (small e), pr_unlikely_column_le e hρ]
  have mean := (Law.ex_mono _ each).trans fails
  rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul] at mean
  have : 1 / 8 ≤ 4 * P.ℓB / s * (2 * P.ℓA * exp (-(P.overlap / 16))) := by
    linarith [mul_le_mul_of_nonneg_left jensen (show 0 ≤ 4 * P.ℓB / s by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ s0] at this
  linarith

end AlekhnovichSize.FewVectors
